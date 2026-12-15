-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_inv
import files.fscontext_umask
import model.Trie
import model.DRF
import model.Lag

/-!
# files/fscontext_tso.lean

The filesystem contexts' program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean), as files/fdg_foot.lean and fdg_tso.lean are for the
descriptor tables. files/fscontext_inv.lean proves its theorems under
the sequentially consistent semantics; this module applies the
data-race-freedom theorem's footprint form to the concrete program
`progC` (the adaptive lock's real bodies inlined), so that what is
proved under SC holds of every state the program reaches under TSO, up
to the store buffers.

The words stored plainly are a context's two vnode words (`slot`), its
umask and, in the allocator's contract, a new context's count. The
footprint of a CPU (`Pend`) has two kinds of member:

* by where it stands (`own`): in a section of a context's lock
  (`inL`), the vnode words of the context `l`; in the last put's
  teardown (`inF`), those of the context `fc`. Each window is left
  only through a draining instruction, and the SC invariant's `excl`
  keeps two of them apart.
* by what it holds (`Sole`): every plainly stored word of a context
  whose count is one and of which the CPU holds a share. That is the
  new context of `fscontext_new` and of `fscontext_copy`, from the
  allocator's count store on: new's stores of the root, the current
  directory and the umask are not followed by a draining instruction
  inside the function, so they stay pending while the caller goes on,
  until its next read-modify-write. What keeps them apart is the
  count theorem: every other access to a context's words is by a CPU
  that holds a share of it (under its lock, at get or put, or at
  the umask exchange) or is the allocator's or the closer's, of a context whose
  count is zero.

What is proved, for every TSO-reachable state `T` of any number of
CPUs: `fscontext_tso` (the drained view is SC-reachable, so every
theorem of fscontext_inv.lean transfers); `pending_tso` (a pending
store is to a context its CPU has a stake in or alone shares) with
`sole_alone_tso` (no other CPU holds a share of such a context and it
is not in the box); `unprot_tso` (a word of any other name is in
memory as the view has it); and the theorems themselves with the
vnodes' counts and the box read from memory (`vnode_count_tso`,
`freed_unnamed_tso`, `named_live_tso`, `get_live_tso`,
`never_null_tso`, `context_count_tso`, `teardown_alone_tso`).

What it rests on beyond fscontext_inv.lean: the allocator's free
drains the caller's buffer (`kfree` takes the slab's lock first),
which is why the model's free is an exchange. One thread per CPU, no
preemption inside a window, and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fsc
open Model

variable {n : Nat}

/-! ## The windows, by abstract pc -/

/-- A section of a context's lock, from the acquire's return to the
release's exchange: the copy's, the two reads', the set's. -/
def inL (p : Nat) : Bool :=
  decide ((49 ≤ p ∧ p ≤ 57) ∨ (109 ≤ p ∧ p ≤ 111) ∨ (127 ≤ p ∧ p ≤ 129) ∨ (146 ≤ p ∧ p ≤ 148))
/-- The teardown, to the free. -/
def inF (p : Nat) : Bool := decide (173 ≤ p ∧ p ≤ 189)

theorem slotOf_eval (c : Cpu) (T : String) (j : Nat) :
    (slotOf (.var T) j).eval c = c.l T * 2 + j := rfl

/-- Where a vnode word is accessed, by the local that names its
context: the copy's source, a new context, a context under its lock,
a context being closed. -/
def sSrc (p : Nat) : Bool := decide (p = 49 ∨ p = 52)
def sNt (p : Nat) : Bool := decide (p = 19 ∨ p = 21 ∨ p = 51 ∨ p = 54)
def sFcL (p : Nat) : Bool := decide (p = 109 ∨ p = 127 ∨ p = 146 ∨ p = 147)
def sFcT (p : Nat) : Bool := decide (173 ≤ p ∧ p ≤ 182)

/-! ## The per-instruction check -/

def Instr.isStore : Instr → Bool
  | .store .. => true
  | _ => false

/-- A plain store of the literal 1. -/
def Instr.isStoreOne : Instr → Bool
  | .store _ e => e == .lit 1
  | _ => false

/-- Every plain store is to a vnode word, a umask or a count. -/
def chkStore (ins : Instr) : Bool :=
  match ins with
  | .store r _ => r.name == "slot" || r.name == "umask" || r.name == "refs"
  | _ => true

/-- No context operation. -/
def chkCtx (ins : Instr) : Bool :=
  match ins with
  | .switch .. => false
  | .ctxinit .. => false
  | _ => true

/-- A window is left only by a draining instruction, and the local
that names its context is not assigned inside it. -/
def chkWin (W : Nat → Bool) (y : String) (pc : Nat) (ins : Instr) : Bool :=
  !W (rmap.φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => W (rmap.φ p)) && ins.def? != some y)

/-- An access to a vnode word names its context by one of three
locals, at that local's pcs. -/
def chkSlot (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "slot") ||
      (((r == slotOf (.var "src") 0 || r == slotOf (.var "src") 1) && sSrc (rmap.φ pc)) ||
       ((r == slotOf (.var "nt") 0 || r == slotOf (.var "nt") 1) && sNt (rmap.φ pc)) ||
       ((r == slotOf (.var "fc") 0 || r == slotOf (.var "fc") 1) && sFcL (rmap.φ pc) ||
        (r == selected && decide (146 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 147))) ||
       ((r == slotOf (.var "fc") 0 || r == slotOf (.var "fc") 1) && sFcT (rmap.φ pc)))

/-- An access to a umask is a store to a new context's, the copy's
load of its source's, or the exchange on the caller's context. -/
def chkUm (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "umask") ||
      ((r == umaskOf (.var "nt") && (rmap.φ pc == 22 || rmap.φ pc == 56)) ||
       (((r == umaskOf (.var "src") && rmap.φ pc == 55) ||
         (r == umaskOf (.var "fc") && rmap.φ pc == 205)) && !Instr.isStore ins))

/-- An access to a count is the allocator's store of 1 to `nt`'s, or
is to `fc`'s at the get or in the put's decrement, and is no store. -/
def chkRefs (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "refs") ||
      ((r == refsOf (.var "nt") && (rmap.φ pc == 11 || rmap.φ pc == 33) &&
          rmap.φ (pc + 1) == rmap.φ pc + 1 && Instr.isStoreOne ins) ||
       (r == refsOf (.var "fc") &&
          (rmap.φ pc == 69 || rmap.φ pc == 164 || rmap.φ pc == 165 || rmap.φ pc == 168) &&
          !Instr.isStore ins))

def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkStore ins && chkCtx ins && chkWin inL "l" pc ins && chkWin inF "fc" pc ins &&
  chkSlot pc ins && chkUm pc ins && chkRefs pc ins

/-! The check, run by the kernel down `progC`, an instruction a step
(model/Trie.lean, `seqAll`): the listing is compiled once and no pc
or length of it is written here, so the check is run again as it
stands when the lock's bodies change (PLAN.md, "x-seal-lock-2").
Until then the listing stood in fscontext_inv.lean as a literal
(`progCL`) and the check went over it in chunks of a hundred pcs. -/

set_option maxRecDepth 100000 in
theorem chk_all : seqAll (fun p ins => insCheck p ins) 0 progC = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) : insCheck pc ins = true := by
  have := seqAll_get chk_all hins
  rwa [Nat.zero_add] at this

theorem key' {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) :
    chkStore ins = true ∧ chkCtx ins = true ∧ chkWin inL "l" pc ins = true ∧
    chkWin inF "fc" pc ins = true ∧ chkSlot pc ins = true ∧ chkUm pc ins = true ∧
    chkRefs pc ins = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## What the check says -/

theorem store_name {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    r.name = "slot" ∨ r.name = "umask" ∨ r.name = "refs" := by
  have h := (key' hins).1
  simpa [chkStore, or_assoc] using h

theorem no_ctx {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have h := (key' hins).2.1
  constructor
  · intro a b he; subst he; simp [chkCtx] at h
  · intro t p he; subst he; simp [chkCtx] at h

theorem win_keep {W : Nat → Bool} {y : String} {pc : Nat} {ins : Instr}
    (h : chkWin W y pc ins = true) (hin : W (rmap.φ pc) = true) (hd : ins.drains = false) :
    (∀ p ∈ ins.nextPcs pc, W (rmap.φ p) = true) ∧ ins.def? ≠ some y := by
  simp only [chkWin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · rw [hin] at h; exact absurd h (by decide)
  · rw [hd] at h; exact absurd h (by decide)
  · exact ⟨fun p hp => List.all_eq_true.1 h.1 p hp, h.2⟩

/-- An access to a vnode word: the local that names its context, the
word's index and the pcs. -/
theorem slot_site {pc : Nat} (c : Cpu) (hbnd : 146 ≤ rmap.φ pc → rmap.φ pc ≤ 147 → c.l "op" < 10) {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "slot") :
    ∃ j, j < 2 ∧
      ((r = slotOf (.var "src") j ∧ sSrc (rmap.φ pc) = true) ∨
       (r = slotOf (.var "nt") j ∧ sNt (rmap.φ pc) = true) ∨
       (r.eval c = c.l "fc" * 2 + j ∧ sFcL (rmap.φ pc) = true) ∨
       (r = slotOf (.var "fc") j ∧ sFcT (rmap.φ pc) = true)) := by
  have h := (key' hins).2.2.2.2.1
  have hb : (r.name == "slot") = true := by simp [hn]
  simp only [chkSlot, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ((⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩) | (⟨h1 | h1, h2⟩ | ⟨h1, h2⟩)) | ⟨h1 | h1, h2⟩
  · exact ⟨0, by omega, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨1, by omega, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨0, by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · exact ⟨1, by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · exact ⟨0, by omega, Or.inr (Or.inr (Or.inl ⟨by rw [h1]; rfl, h2⟩))⟩
  · exact ⟨1, by omega, Or.inr (Or.inr (Or.inl ⟨by rw [h1]; rfl, h2⟩))⟩
  · simp only [decide_eq_true_eq] at h2
    have := hbnd h2.1 h2.2
    exact ⟨c.l "op" - 8, by omega, Or.inr (Or.inr (Or.inl
      ⟨by rw [h1]; rfl, by simp only [sFcL, decide_eq_true_eq]; omega⟩))⟩
  · exact ⟨0, by omega, Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩
  · exact ⟨1, by omega, Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩

theorem isStoreOne_eq {ins : Instr} (h : Instr.isStoreOne ins = true) :
    ∃ r, ins = Instr.store r (.lit 1) := by
  cases ins with
  | store r e => exact ⟨r, by simp only [Instr.isStoreOne, beq_iff_eq] at h; rw [h]⟩
  | _ => simp [Instr.isStoreOne] at h

theorem isStore_ne {ins : Instr} (h : Instr.isStore ins = false) : ∀ r e, ins ≠ Instr.store r e := by
  intro r e he; subst he; simp [Instr.isStore] at h

/-- An access to a umask: initialization, copy or exchange. -/
theorem um_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "umask") :
    (r = umaskOf (.var "nt") ∧ (rmap.φ pc = 22 ∨ rmap.φ pc = 56)) ∨
    (((r = umaskOf (.var "src") ∧ rmap.φ pc = 55) ∨
      (r = umaskOf (.var "fc") ∧ rmap.φ pc = 205)) ∧ ∀ r' e, ins ≠ Instr.store r' e) := by
  have h := (key' hins).2.2.2.2.2.1
  have hb : (r.name == "umask") = true := by simp [hn]
  simp only [chkUm, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  exact h.imp_right fun ⟨hs, hn⟩ => ⟨hs, isStore_ne hn⟩

/-- An access to a count: the allocator's store, or the get's and the
put's on `fc`. -/
theorem refs_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    (r = refsOf (.var "nt") ∧ (rmap.φ pc = 11 ∨ rmap.φ pc = 33) ∧ rmap.φ (pc + 1) = rmap.φ pc + 1 ∧
      ∃ r', ins = Instr.store r' (.lit 1)) ∨
    (r = refsOf (.var "fc") ∧
      (rmap.φ pc = 69 ∨ rmap.φ pc = 164 ∨ rmap.φ pc = 165 ∨ rmap.φ pc = 168) ∧
      ∀ r' e, ins ≠ Instr.store r' e) := by
  have h := (key' hins).2.2.2.2.2.2
  have hb : (r.name == "refs") = true := by simp [hn]
  simp only [chkRefs, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2, h3, isStoreOne_eq h4⟩
  · refine Or.inr ⟨h1, ?_, isStore_ne h3⟩
    rcases h2 with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## The footprint -/

/-- The contexts whose vnode words a CPU may have a store pending to
by where it stands, by abstract pc and locals. -/
def ownA (c : Cpu) (t : Nat) : Prop :=
  (inL c.pc = true ∧ c.l "l" = t) ∨ (inF c.pc = true ∧ c.l "fc" = t)

/-- The same of a concrete CPU, through the pc map. -/
def own (c : Cpu) (t : Nat) : Prop :=
  (inL (rmap.φ c.pc) = true ∧ c.l "l" = t) ∨ (inF (rmap.φ c.pc) = true ∧ c.l "fc" = t)

/-- The context `x` has one share, and CPU `j` holds one. -/
def Sole (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  1 ≤ x ∧ s.g "refs" x = 1 ∧ 1 ≤ (heldC (rmap.abs (s.cpu j))).count x

/-- The words the module stores plainly. -/
def protW (w : String) : Prop := w = "slot" ∨ w = "umask" ∨ w = "refs"

/-- The words CPU `j`'s buffer may hold in state `s`: the vnode words
of a context it owns or alone shares, and the umask and the count of
a context it alone shares. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (w = "slot" ∧ ∃ t, (own (s.cpu j) t ∨ Sole s j t) ∧ t * 2 ≤ x ∧ x < t * 2 + 2) ∨
  ((w = "umask" ∨ w = "refs") ∧ Sole s j x)

/-! ## Facts of the concrete program, through the refinement -/

theorem abs_pc {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n) :
    (a.cpu c).pc = rmap.φ (s.cpu c).pc := by
  have := congrArg (fun q => q.pc) (hc c)
  simpa [RMap.abs, RMap.proj] using this.symm

theorem heldC_abs {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n) :
    heldC (rmap.abs (s.cpu c)) = heldC (a.cpu c) := by
  rw [hc c]; exact heldC_proj _

theorem own_iff {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n)
    (t : Nat) : own (s.cpu c) t ↔ ownA (a.cpu c) t := by
  unfold own ownA
  rw [abs_pc hc c, refines_local' hc c "l" rfl, refines_local' hc c "fc" rfl]

/-- A CPU that owns a context holds its lock or is closing it. -/
theorem ownA_cases {c : Cpu} {t : Nat} (h : ownA c t) :
    (holdsL c ∧ c.l "l" = t) ∨ (tearing c ∧ c.l "fc" = t) := by
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩
  · refine Or.inl ⟨?_, e⟩
    simp only [inL, decide_eq_true_eq] at hp
    rcases hp with h | h | h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · simp only [inF, decide_eq_true_eq] at hp
    exact Or.inr ⟨Or.inr (Or.inr hp), e⟩

theorem ownA_stake {c : Cpu} {t : Nat} (h : ownA c t) : stake c t := by
  rcases ownA_cases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))

/-- No two CPUs own one context: `Inv.excl`, through the refinement. -/
theorem own_excl {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : own (s.cpu i) t) (hj : own (s.cpu j) t) : False := by
  obtain ⟨a, hI, -, hc⟩ := refines hr
  exact hI.excl i j t hij (ownA_stake ((own_iff hc i t).1 hi)) (ownA_stake ((own_iff hc j t).1 hj))

/-- Two CPUs cannot each hold a share of a context whose count is one. -/
theorem two_holders {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {x : Nat}
    (h1 : 1 ≤ x) (hrefs : s.g "refs" x = 1) (hi : 1 ≤ (heldC (rmap.abs (s.cpu i))).count x)
    (hj : 1 ≤ (heldC (rmap.abs (s.cpu j))).count x) : False := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  rw [heldC_abs hc] at hi hj
  have := hI.refs_ge2 h1 hij
  rw [← hw "refs" x rfl, hrefs] at this
  omega

/-- A context one CPU owns is not another's alone: its lock holder
has a share of it, and its closer has taken its count to zero. -/
theorem own_sole {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : own (s.cpu i) t) (hj : Sole s j t) : False := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  obtain ⟨h1, hrefs, hcnt⟩ := hj
  rcases ownA_cases ((own_iff hc i t).1 hi) with ⟨hh, e⟩ | ⟨ht, e⟩
  · have hs := (hI.hold_share i hh).2
    rw [e, ← heldC_abs hc i] at hs
    exact two_holders hr hij h1 hrefs hs hcnt
  · have h0 := ((hI.glob i).tdTop ht).1
    rw [e, ← hw "refs" t rfl, hrefs] at h0
    omega

/-- Two CPUs' claims on one context's words contradict. -/
theorem clash {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : own (s.cpu i) t ∨ Sole s i t) (hj : own (s.cpu j) t ∨ Sole s j t) : False := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact own_excl hr hij hi hj
  · exact own_sole hr hij hi hj
  · exact own_sole hr (Ne.symm hij) hj hi
  · exact two_holders hr hij hi.1 hi.2.1 hi.2.2 hj.2.2

/-- A CPU filling a new context shares it alone. -/
theorem nt_sole {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n)
    (hp : (18 ≤ rmap.φ (s.cpu k).pc ∧ rmap.φ (s.cpu k).pc ≤ 22) ∨
      (40 ≤ rmap.φ (s.cpu k).pc ∧ rmap.φ (s.cpu k).pc ≤ 57)) :
    Sole s k ((s.cpu k).l "nt") := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rw [← hpc] at hp
  have hnz := hl.ntNZ (by omega)
  have hf : fillLive (a.cpu k) := ⟨by omega, hnz⟩
  rw [refines_local' hc k "nt" rfl]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hw "refs" _ rfl]; exact (hI.glob k).flRefs hf
  · rw [heldC_abs hc k]; exact count_fill hf

/-- An access to a vnode word is to a context its CPU owns or alone
shares, at one of its two words. -/
theorem acc_slot {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "slot") :
    ∃ t j, j < 2 ∧ r.eval (s.cpu k) = t * 2 + j ∧ (own (s.cpu k) t ∨ Sole s k t) := by
  obtain ⟨a, hI, -, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  obtain ⟨j, hj, hsite⟩ := slot_site (s.cpu k) (by
    intro lo hi
    rw [refines_local' hc k "op" rfl]
    exact hl.selectBound (by rw [hpc]; omega)) hins hrf hn
  rcases hsite with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · simp only [sSrc, decide_eq_true_eq] at hp
    refine ⟨(s.cpu k).l "src", j, hj, by rw [e]; exact slotOf_eval _ _ _, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
    · simp only [inL, decide_eq_true_eq]; omega
    · rw [refines_local' hc k "l" rfl, refines_local' hc k "src" rfl]
      exact hl.lSrc (by rw [hpc]; omega)
  · simp only [sNt, decide_eq_true_eq] at hp
    exact ⟨(s.cpu k).l "nt", j, hj, by rw [e]; exact slotOf_eval _ _ _,
      Or.inr (nt_sole hr k (by omega))⟩
  · simp only [sFcL, decide_eq_true_eq] at hp
    refine ⟨(s.cpu k).l "fc", j, hj, e, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
    · simp only [inL, decide_eq_true_eq]; omega
    · rw [refines_local' hc k "l" rfl, refines_local' hc k "fc" rfl]
      rcases hp with hp | hp | hp | hp
      · exact hl.lCw (by rw [hpc]; omega)
      · exact hl.lRt (by rw [hpc]; omega)
      · exact hl.lSc (by rw [hpc]; omega)
      · exact hl.lSc (by rw [hpc]; omega)
  · simp only [sFcT, decide_eq_true_eq] at hp
    refine ⟨(s.cpu k).l "fc", j, hj, by rw [e]; exact slotOf_eval _ _ _, Or.inl (Or.inr ⟨?_, rfl⟩)⟩
    simp only [inF, decide_eq_true_eq]; omega

/-- A window's owner still owns its context after an instruction that
does not drain. -/
theorem own_keep {s : Sys n} (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t : Nat}
    (h : own (s.cpu k) t) : own ((step progC s k v).cpu k) t := by
  have hs := (no_ctx hins).1
  have hpc := step_pc_mem (prog := progC) s k v hins hs
  obtain ⟨-, -, hL, hF, -, -, -⟩ := key' hins
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩
  · obtain ⟨h1, h2⟩ := win_keep hL hp hd
    exact Or.inl ⟨h1 _ hpc, by rw [step_keeps_local progC s k v hins hs h2]; exact e⟩
  · obtain ⟨h1, h2⟩ := win_keep hF hp hd
    exact Or.inr ⟨h1 _ hpc, by rw [step_keeps_local progC s k v hins hs h2]; exact e⟩

/-- An access to a context's count is the allocator's store to a
context whose count is zero, or is by a CPU that holds a share of it. -/
theorem refs_acc {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    s.g "refs" (r.eval (s.cpu k)) = 0 ∨
    1 ≤ (heldC (rmap.abs (s.cpu k))).count (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins hrf hn with ⟨e, hp, -, -⟩ | ⟨e, hp, -⟩
  · left
    have ev : r.eval (s.cpu k) = (a.cpu k).l "nt" := by
      rw [e]; exact refines_local' hc k "nt" rfl
    rw [ev, hw "refs" _ rfl]
    rw [← hpc] at hp
    exact ((hI.glob k).alT (by unfold allocWin; omega)).2.1
  · right
    have ev : r.eval (s.cpu k) = (a.cpu k).l "fc" := by
      rw [e]; exact refines_local' hc k "fc" rfl
    rw [ev, heldC_abs hc k]
    rw [← hpc] at hp
    rcases hp with hp | hp
    · rw [hl.fcSh (.inl hp)]; exact count_tab (by omega)
    · rw [hl.fcPt (by omega)]
      apply count_pos_of_mem
      have hnd : ¬ ptDropped (a.cpu k) := by unfold ptDropped; omega
      simp [heldC, hnd]

/-- An access to a context's umask is by a CPU that holds a share of
it, including the lock-free exchange on the caller's own context. -/
theorem um_acc {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "umask") :
    1 ≤ (heldC (rmap.abs (s.cpu k))).count (r.eval (s.cpu k)) := by
  rcases um_site hins hrf hn with ⟨e, hp⟩ | ⟨⟨e, hp⟩ | ⟨e, hp⟩, -⟩
  · have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [e]; rfl
    rw [ev]; exact (nt_sole hr k (by omega)).2.2
  · obtain ⟨a, hI, hw, hc⟩ := refines hr
    have hl := hI.loc k
    have hpc := abs_pc hc k
    rw [← hpc] at hp
    have ev : r.eval (s.cpu k) = (a.cpu k).l "src" := by
      rw [e]; exact refines_local' hc k "src" rfl
    have hh : holdsL (a.cpu k) := Or.inl (Or.inr (Or.inr (by omega)))
    have hs := (hI.hold_share k hh).2
    rw [hl.lSrc (by omega)] at hs
    rw [ev, heldC_abs hc k]; exact hs
  · obtain ⟨a, hI, -, hc⟩ := refines hr
    rw [← abs_pc hc k] at hp
    have ev : r.eval (s.cpu k) = (a.cpu k).l "fc" := by
      rw [e]; exact refines_local' hc k "fc" rfl
    rw [ev, heldC_abs hc k]
    exact (hI.umask_live k hp).2

/-- A context just made is its maker's: at the two pcs after the
allocator's count store. -/
theorem held_new {c : Cpu} (h : c.pc = 12 ∨ c.pc = 34) : c.l "nt" ∈ heldC c := by
  rcases h with h | h <;> simp [heldC, h]

/-- After the allocator's count store the context is its maker's alone. -/
theorem sole_stored {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) (v : Nat) {r : Ref}
    {e : Expr} (hins : progC[(s.cpu k).pc]? = some (Instr.store r e)) (hn : r.name = "refs") :
    Sole (step progC s k v) k (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins rfl hn with ⟨er, hp, hnext, r', hst⟩ | ⟨-, -, hns⟩
  · have ee : e = .lit 1 := by injection hst
    have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [ev, refines_local' hc k "nt" rfl]
      have := hl.ntNZ (by rw [hpc]; omega)
      omega
    · rw [step_store s k v hins, ee]
      simp [Store.set_def, hn, Expr.eval]
    · rw [step_store s k v hins, ev]
      simp only [upd_same]
      apply count_pos_of_mem
      exact held_new (c := rmap.abs { s.cpu k with pc := (s.cpu k).pc + 1 })
        (by show rmap.φ ((s.cpu k).pc + 1) = 12 ∨ rmap.φ ((s.cpu k).pc + 1) = 34; omega)
  · exact absurd rfl (hns r e)

/-- The sole holder stays the sole holder across its own instructions
that do not drain: its count is the context's whole count, which only a
read-modify-write moves. -/
theorem sole_own {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat}
    (h : Sole s k x) : Sole (step progC s k v) k x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  have hr' : Reach progC (init n) (step progC s k v) := Reach.next k v hr
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  obtain ⟨a', hI', hw', hc'⟩ := refines hr'
  have hrefs' : (step progC s k v).g "refs" x = 1 := by
    by_cases hx : ∃ r e, ins = Instr.store r e ∧ r.name = "refs" ∧ r.eval (s.cpu k) = x
    · obtain ⟨r, e, rfl, hn, ev⟩ := hx
      rcases refs_site hins rfl hn with ⟨-, -, -, r', hst⟩ | ⟨-, -, hns⟩
      · have ee : e = .lit 1 := by injection hst
        rw [step_store s k v hins, ee]
        simp [Store.set_def, hn, ev, Expr.eval]
      · exact absurd rfl (hns r e)
    · rw [step_g_frame progC s k v hins (fun r hwr hh => hx ?_), hrefs]
      obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
      exact ⟨r, e, rfl, hh.1.symm, hh.2.symm⟩
  have hbox' : (step progC s k v).g "box" 0 = s.g "box" 0 := by
    apply step_g_frame progC s k v hins
    intro r hwr hh
    obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
    rcases store_name hins with h | h | h <;> rw [h] at hh <;> exact absurd hh.1 (by decide)
  refine ⟨h1, hrefs', ?_⟩
  rw [heldC_abs hc k] at hcnt
  rw [heldC_abs hc' k]
  have e := hI.ccount x h1
  have e' := hI'.ccount x h1
  rw [← hw "refs" x rfl, hrefs] at e
  rw [← hw' "refs" x rfl, hrefs', ← hw' "box" 0 rfl, hbox', hw "box" 0 rfl] at e'
  have hge := cpuSum_ge a.cpu (fun c => (heldC c).count x) k
  have hbox : a.g "box" 0 ≠ x := by
    intro hb; simp only [hb, ite_true] at e; omega
  simp only [hbox, ite_false] at e e'
  apply Classical.byContradiction
  intro hz
  have hall : ∀ c, (heldC (a'.cpu c)).count x = 0 := by
    intro c
    by_cases hck : c = k
    · rw [hck]; omega
    · have hsame : heldC (a'.cpu c) = heldC (a.cpu c) := by
        rw [← heldC_abs hc' c, ← heldC_abs hc c, step_cpu_ne s k c v hck]
      rw [hsame]
      have := cpuSum_ge2 a.cpu (fun c => (heldC c).count x) hck
      omega
  have := cpuSum_eq_zero (cpu := a'.cpu) (h := fun c => (heldC c).count x) hall
  omega

/-- No other CPU's step moves a sole holder's count: one that wrote
it would hold a share too. -/
theorem sole_other {s : Sys n} (hr : Reach progC (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {x : Nat} (h : Sole s j x) : Sole (step progC s k v) j x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  refine ⟨h1, ?_, by rw [step_cpu_ne s k j v hjk]; exact hcnt⟩
  rcases hins : progC[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact hrefs
  · rw [step_g_frame progC s k v hins (fun r hwr hh => ?_), hrefs]
    rcases refs_acc hr k hins (Instr.wref_ref hwr) hh.1.symm with h0 | hc1
    · rw [← hh.2, hrefs] at h0; omega
    · rw [← hh.2] at hc1
      exact two_holders hr hjk h1 hrefs hcnt hc1

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint : Footprint (n := n) progC protW Pend where
  plain := fun _ _ _ h => store_name h
  pendProt := fun _ _ _ _ h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · refine Or.inl ⟨hw, t, ?_, h1, h2⟩
      rcases ho with ho | ho
      · exact Or.inl (own_keep k v hins hdr ho)
      · exact Or.inr (sole_own hr k v hins hdr ho)
    · exact Or.inr ⟨hw, sole_own hr k v hins hdr hsole⟩
  keepOther := fun s hr k j v hjk w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · refine Or.inl ⟨hw, t, ?_, h1, h2⟩
      rcases ho with ho | ho
      · left; rw [step_cpu_ne s k j v hjk]; exact ho
      · exact Or.inr (sole_other hr hjk v ho)
    · exact Or.inr ⟨hw, sole_other hr hjk v hsole⟩
  stored := fun s hr k v r e hins => by
    rcases store_name hins with hn | hn | hn
    · obtain ⟨t, j, hj, ev, ho⟩ := acc_slot hr k hins rfl hn
      refine Or.inl ⟨hn, t, ?_, by omega, by omega⟩
      rcases ho with ho | ho
      · exact Or.inl (own_keep k v hins rfl ho)
      · exact Or.inr (sole_own hr k v hins rfl ho)
    · refine Or.inr ⟨Or.inl hn, ?_⟩
      rcases um_site hins rfl hn with ⟨er, hp⟩ | ⟨-, hns⟩
      · have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
        rw [ev]
        exact sole_own hr k v hins rfl (nt_sole hr k (by omega))
      · exact absurd rfl (hns r e)
    · exact Or.inr ⟨Or.inr hn, sole_stored hr k v hins hn⟩
  apartPend := fun s hr i j hij w x hi hj => by
    rcases hi with ⟨hwi, t, hoi, a1, a2⟩ | ⟨hwi, hsi⟩ <;>
      rcases hj with ⟨hwj, t', hoj, b1, b2⟩ | ⟨hwj, hsj⟩
    · have : t = t' := by omega
      subst this; exact clash hr hij hoi hoj
    · subst hwi; rcases hwj with h | h <;> exact absurd h (by decide)
    · subst hwj; rcases hwi with h | h <;> exact absurd h (by decide)
    · exact two_holders hr hij hsi.1 hsi.2.1 hsi.2.2 hsj.2.2
  apartAcc := fun s hr i j hij ins r hins hrf _ hp => by
    rcases hp with ⟨hw, t', hoj, b1, b2⟩ | ⟨hw, hsj⟩
    · obtain ⟨t, idx, hidx, ev, hoi⟩ := acc_slot hr i hins hrf hw
      rw [ev] at b1 b2
      have : t = t' := by omega
      subst this; exact clash hr hij hoi hoj
    · rcases hw with hw | hw
      · exact two_holders hr hij hsj.1 hsj.2.1 (um_acc hr i hins hrf hw) hsj.2.2
      · rcases refs_acc hr i hins hrf hw with h0 | h1
        · rw [hsj.2.1] at h0; omega
        · exact two_holders hr hij hsj.1 hsj.2.1 h1 hsj.2.2

/-! ## The theorems -/

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem fscontext_tso {T : SysT n} (h : ReachT progC (initT n) T) : Reach progC (init n) T.view :=
  (drf_tso_foot footprint h).1

/-- At the emitted exchange no other CPU has a store buffered to
this umask. The exchange drains its CPU's buffer and takes exactly
one SC step in the drained view, returning the old word in `e`. -/
theorem umask_tso {T : SysT n} (h : ReachT progC (initT n) T) (k : Fin n) (v : Nat)
    (hi : progC[(T.cpu k).pc]? = (compile umaskS 0)[0]?) :
    (∀ j, j ≠ k → ∀ e ∈ T.buf j, ¬ (e.1 = "umask" ∧ e.2.1 = (T.cpu k).l "fc")) ∧
    (stepT progC T k v).buf k = [] ∧
    (stepT progC T k v).view =
      { T.view with
        g := T.view.g.set "umask" ((T.cpu k).l "fc") ((T.cpu k).l "mask")
        cpu := upd T.cpu k { T.cpu k with
          pc := (T.cpu k).pc + 1
          l := upd (T.cpu k).l "e" (T.view.g "umask" ((T.cpu k).l "fc")) } } := by
  change progC[(T.cpu k).pc]? = some (.xchg "e" (umaskOf (.var "fc")) (.var "mask")) at hi
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  refine ⟨foot_free footprint hr hb hi (r := umaskOf (.var "fc")) rfl, ?_, ?_⟩
  · simp only [stepT, hi, execT, upd_same]
  · rw [stepT_view_eq footprint hr hb, step_plain (s := T.view) (k := k) hi rfl]
    rfl

/-- info: 'Files.Fsc.umask_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms umask_tso

/-- A pending store is to a context its CPU has a stake in (its lock
or its teardown) or shares alone: a vnode word's to either kind, a
umask's or a count's to the second. -/
theorem pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) :
    (e.1 = "slot" ∧ ∃ t, (stake (rmap.abs (T.cpu j)) t ∨ Sole T.view j t) ∧
      t * 2 ≤ e.2.1 ∧ e.2.1 < t * 2 + 2) ∨
    ((e.1 = "umask" ∨ e.1 = "refs") ∧ Sole T.view j e.2.1) := by
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  obtain ⟨a, hI, -, hc⟩ := refines hr
  rcases hb j e he with ⟨hw, t, ho, h1, h2⟩ | hs
  · refine Or.inl ⟨hw, t, ?_, h1, h2⟩
    rcases ho with ho | ho
    · left
      have hc' : rmap.abs (T.cpu j) = rmap.proj (a.cpu j) := hc j
      rw [hc', stake_proj]
      exact ownA_stake ((own_iff hc j t).1 ho)
    · exact Or.inr ho
  · exact Or.inr hs

/-- A context one CPU shares alone: no other CPU holds a share of it
and it is not in the box. -/
theorem sole_alone_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n) (t : Nat)
    (hs : Sole T.view j t) :
    T.view.g "box" 0 ≠ t ∧ ∀ c, c ≠ j → (heldC (rmap.abs (T.cpu c))).count t = 0 := by
  obtain ⟨h1, hrefs, hcnt⟩ := hs
  have e' := context_count (drf_tso_foot footprint h).1 t h1
  rw [hrefs] at e'
  have hge := cpuSum_ge T.view.cpu (fun c => (heldC (rmap.abs c)).count t) j
  have hj : 1 ≤ (heldC (rmap.abs (T.view.cpu j))).count t := hcnt
  refine ⟨fun hbx => ?_, fun c hcj => ?_⟩
  · simp only [hbx, ite_true] at e'; omega
  · have := cpuSum_ge2 T.view.cpu (fun c => (heldC (rmap.abs c)).count t) hcj
    have hc0 : (heldC (rmap.abs (T.view.cpu c))).count t = 0 := by omega
    exact hc0

/-- A word the module does not store plainly is in memory as the view
has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progC (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ footprint.pendProt _ _ _ _ (hb j e he))

/-- The vnode count under TSO: the count in memory is the context
words naming the vnode, pending stores applied, plus the references
held. -/
theorem vnode_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x) :
    T.g "vcnt" x = countBelow T.view.g "slot" x SB +
      cpuSum T.cpu (fun c => (heldV (rmap.abs c)).count x) := by
  rw [← unprot_tso h (by unfold protW; decide) x]
  exact vnode_count (fscontext_tso h) x hx

/-- A vnode whose count in memory is zero is named by no context word,
pending stores applied, and held by no CPU. -/
theorem freed_unnamed_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "vcnt" x = 0) :
    (∀ j, j < SB → T.view.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldV (rmap.abs (T.cpu c)) :=
  freed_unnamed (fscontext_tso h) x hx (by rw [unprot_tso h (by unfold protW; decide) x]; exact hz)

/-- While a context word names a vnode, pending stores applied, the
vnode's count in memory is not zero. -/
theorem named_live_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x) (j : Nat)
    (hj : j < SB) (hs : T.view.g "slot" j = x) : 1 ≤ T.g "vcnt" x := by
  rw [← unprot_tso h (by unfold protW; decide) x]
  exact named_live (fscontext_tso h) x hx j hj hs

/-- Every vnode_get under TSO is of a vnode whose count in memory is
not zero. -/
theorem get_live_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n) :
    (((rmap.abs (T.cpu c)).pc = 18 ∨ (rmap.abs (T.cpu c)).pc = 20) →
      1 ≤ T.g "vcnt" ((T.cpu c).l "root")) ∧
    (((rmap.abs (T.cpu c)).pc = 50 ∨ (rmap.abs (T.cpu c)).pc = 53 ∨ (rmap.abs (T.cpu c)).pc = 110 ∨
        (rmap.abs (T.cpu c)).pc = 128) →
      (T.cpu c).l "f" ≠ 0 ∧ 1 ≤ T.g "vcnt" ((T.cpu c).l "f")) := by
  have hv : ¬ protW "vcnt" := by unfold protW; decide
  rw [← unprot_tso h hv, ← unprot_tso h hv]
  exact get_live (fscontext_tso h) c

/-- An allocated context's root and current directory, pending stores
applied, are never NULL but while a CPU is filling or closing it. -/
theorem never_null_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat) (h1 : 1 ≤ t)
    (hb : t ≤ NC) (hl : T.g "clive" t = 1) :
    (∃ c, fillStake (rmap.abs (T.cpu c)) t) ∨
    (T.view.g "slot" (t * 2) ≠ 0 ∧ T.view.g "slot" (t * 2 + 1) ≠ 0) :=
  never_null (fscontext_tso h) t h1 hb (by rw [unprot_tso h (by unfold protW; decide) t]; exact hl)

/-- The share count under TSO, of the view: a context's count is the
shares held and the one in the box (the box is in memory as it is). -/
theorem context_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat) (ht : 1 ≤ t) :
    T.view.g "refs" t = (if T.g "box" 0 = t then 1 else 0) +
      cpuSum T.cpu (fun c => (heldC (rmap.abs c)).count t) := by
  rw [← unprot_tso h (by unfold protW; decide) 0]
  exact context_count (fscontext_tso h) t ht

/-- The teardown under TSO is alone: no other CPU holds a share of
the context, has a stake in it, or can take it from the box. -/
theorem teardown_alone_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (T.cpu c))) (et : (T.cpu c).l "fc" = t) :
    T.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldC (rmap.abs (T.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (T.cpu c')) t := by
  rw [← unprot_tso h (by unfold protW; decide) 0]
  exact teardown_alone (fscontext_tso h) c t ht et

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Fsc.fscontext_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fscontext_tso
/-- info: 'Files.Fsc.pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_tso
/-- info: 'Files.Fsc.sole_alone_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sole_alone_tso
/-- info: 'Files.Fsc.vnode_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_tso
/-- info: 'Files.Fsc.get_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live_tso
/-- info: 'Files.Fsc.teardown_alone_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone_tso

end Files.Fsc
