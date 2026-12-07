-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# model/Refine.lean

Procedure specifications, as stutter refinement (PLAN.md, item 7d).

A client of a proved procedure (the frame allocator, of the adaptive
lock) should not re-prove forty pcs of lock protocol. It writes its
program twice from one statement: the *concrete* program `Pc` inlines
the procedure's real body, as the C does, and the *abstract* program
`Pa` inlines the procedure's specification, a short body over the
procedure's interface words only (for a lock: a CAS loop on the owner
word). The client proves its invariant over `Pa`. This module's
theorem `Reach_refines` carries it to `Pc`: every state `Pc` reaches
projects to a state `Pa` reaches, where the projection keeps the
client's words and locals and the interface words, drops the
procedure's private ones, and maps each concrete pc to an abstract one.

The link is syntactic and checked by `decide`: an `RMap` names the
kept words, the kept locals and the pc map, and `simOK` checks every
instruction of `Pc` against `Pa`: it is a *stutter* (it writes only
private state and its successors sit at the same abstract pc) or it
*matches* the abstract instruction at its pc (the same instruction,
reading kept state only, or a private-effect instruction standing for
an abstract jump). `respects` checks that `Pa` reads kept state only.
A procedure's specification is therefore its abstract body plus the
pc map of its real body, and the proof that the body refines the
specification is a finite check per client, not a theorem per
procedure: the procedure's own invariant proof is not needed for the
client's safety properties, which is the point. What it does not
transfer is liveness (a stuttering concrete body may stutter forever),
and that is where the procedure's own proofs (no lost wakeups) still
speak.
-/

namespace Model

/-- The refinement map: kept shared words, kept locals, and the pc map
from the concrete program to the abstract one. -/
structure RMap where
  keepW : String → Bool
  keepL : String → Bool
  φ : Nat → Nat

namespace RMap
variable (m : RMap) {n : Nat}

def store (g : Store) : Store := fun w i => if m.keepW w then g w i else 0
def locals (l : String → Nat) : String → Nat := fun x => if m.keepL x then l x else 0
/-- A concrete CPU seen abstractly: pc mapped, private locals dropped. -/
def abs (c : Cpu) : Cpu := { pc := m.φ c.pc, id := c.id, l := m.locals c.l }
/-- An abstract CPU with its private locals dropped. -/
def proj (c : Cpu) : Cpu := { c with l := m.locals c.l }
def absT (t : Ctxt) : Ctxt := { pc := m.φ t.pc, l := m.locals t.l }
def projT (t : Ctxt) : Ctxt := { t with l := m.locals t.l }
def absS (s : Sys n) : Sys n :=
  { g := m.store s.g, cpu := fun i => m.abs (s.cpu i), ctx := fun t => m.absT (s.ctx t) }
def projS (s : Sys n) : Sys n :=
  { g := m.store s.g, cpu := fun i => m.proj (s.cpu i), ctx := fun t => m.projT (s.ctx t) }

@[simp] theorem store_kept {w : String} (h : m.keepW w = true) (g : Store) (i : Nat) :
    m.store g w i = g w i := by simp [store, h]

theorem store_idem (g : Store) : m.store (m.store g) = m.store g := by
  funext w i; by_cases h : m.keepW w = true <;> simp [store, h]

theorem store_set_kept {w : String} (h : m.keepW w = true) (g : Store) (i v : Nat) :
    m.store (g.set w i v) = (m.store g).set w i v := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [store, h]
  · simp [store, Store.set_def, e]

theorem store_set_unkept {w : String} (h : m.keepW w = false) (g : Store) (i v : Nat) :
    m.store (g.set w i v) = m.store g := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [store, h]
  · simp [store, Store.set_def, e]

@[simp] theorem locals_kept {x : String} (h : m.keepL x = true) (l : String → Nat) :
    m.locals l x = l x := by simp [locals, h]

theorem locals_idem (l : String → Nat) : m.locals (m.locals l) = m.locals l := by
  funext x; by_cases h : m.keepL x = true <;> simp [locals, h]

theorem locals_upd_kept {x : String} (h : m.keepL x = true) (l : String → Nat) (v : Nat) :
    m.locals (upd l x v) = upd (m.locals l) x v := by
  funext y; by_cases e : y = x
  · subst e; simp [locals, h]
  · simp [locals, e]

theorem locals_upd_unkept {x : String} (h : m.keepL x = false) (l : String → Nat) (v : Nat) :
    m.locals (upd l x v) = m.locals l := by
  funext y; by_cases e : y = x
  · subst e; simp [locals, h]
  · simp [locals, e]

theorem proj_abs (c : Cpu) : m.proj (m.abs c) = m.abs c := by
  simp [proj, abs, locals_idem]
theorem proj_proj (c : Cpu) : m.proj (m.proj c) = m.proj c := by
  simp [proj, locals_idem]
theorem projT_absT (t : Ctxt) : m.projT (m.absT t) = m.absT t := by
  simp [projT, absT, locals_idem]
theorem projT_projT (t : Ctxt) : m.projT (m.projT t) = m.projT t := by
  simp [projT, locals_idem]
theorem projS_absS (s : Sys n) : m.projS (m.absS s) = m.absS s := by
  simp [projS, absS, store_idem, proj_abs, projT_absT]
theorem projS_projS (s : Sys n) : m.projS (m.projS s) = m.projS s := by
  simp [projS, store_idem, proj_proj, projT_projT]

end RMap

variable {n : Nat}

/-! ## What an instruction reads and writes, against a map -/

def Expr.kept (m : RMap) : Expr → Bool
  | .lit _ | .cpu | .sym _ _ => true
  | .var x => m.keepL x
  | .add a b | .mul a b | .mod a b | .sub a b => a.kept m && b.kept m

def Ref.idxKept (m : RMap) (r : Ref) : Bool :=
  match r.idx with
  | none => true
  | some i => i.kept m

def Cond.kept (m : RMap) : Cond → Bool
  | .tt => true
  | .eq a b | .ne a b | .lt a b => a.kept m && b.kept m
  | .and a b | .or a b => a.kept m && b.kept m

theorem Expr.eval_kept {m : RMap} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id) :
    ∀ {e : Expr}, e.kept m = true → e.eval c' = e.eval c := by
  intro e
  induction e with
  | lit _ => intro _; rfl
  | var x => intro h; simp [Expr.kept] at h; simp [Expr.eval, hl, h]
  | cpu => intro _; simp [Expr.eval, hid]
  | sym _ _ => intro _; rfl
  | add a b iha ihb => intro h; simp [Expr.kept] at h; simp [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb => intro h; simp [Expr.kept] at h; simp [Expr.eval, iha h.1, ihb h.2]
  | mod a b iha ihb => intro h; simp [Expr.kept] at h; simp [Expr.eval, iha h.1, ihb h.2]
  | sub a b iha ihb => intro h; simp [Expr.kept] at h; simp [Expr.eval, iha h.1, ihb h.2]

theorem Ref.eval_kept {m : RMap} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id)
    {r : Ref} (h : r.idxKept m = true) : r.eval c' = r.eval c := by
  cases r with
  | mk name idx =>
    cases idx with
    | none => rfl
    | some i => simp [Ref.idxKept] at h; simp [Ref.eval, Expr.eval_kept hl hid h]

theorem Cond.eval_kept {m : RMap} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id) :
    ∀ {cd : Cond}, cd.kept m = true → cd.eval c' = cd.eval c := by
  intro cd
  induction cd with
  | tt => intro _; rfl
  | eq a b => intro h; simp [Cond.kept] at h; simp [Cond.eval, Expr.eval_kept hl hid h.1, Expr.eval_kept hl hid h.2]
  | ne a b => intro h; simp [Cond.kept] at h; simp [Cond.eval, Expr.eval_kept hl hid h.1, Expr.eval_kept hl hid h.2]
  | lt a b => intro h; simp [Cond.kept] at h; simp [Cond.eval, Expr.eval_kept hl hid h.1, Expr.eval_kept hl hid h.2]
  | and a b iha ihb => intro h; simp [Cond.kept] at h; simp [Cond.eval, iha h.1, ihb h.2]
  | or a b iha ihb => intro h; simp [Cond.kept] at h; simp [Cond.eval, iha h.1, ihb h.2]

/-- The instructions `step` runs through `execInstr`. -/
def Instr.plain : Instr → Bool
  | .switch .. | .ctxinit .. => false
  | _ => true

/-- The instruction reads kept state only, so its effect on kept state
is the same from the projected state. A word read into a local must
be kept if the local is. -/
def Instr.readsKept (m : RMap) : Instr → Bool
  | .assign _ e => e.kept m
  | .load x r => r.idxKept m && (m.keepW r.name || !m.keepL x)
  | .store r e => r.idxKept m && e.kept m
  | .fetchAdd x r e => r.idxKept m && e.kept m && (m.keepW r.name || !m.keepL x)
  | .cas x r a b => r.idxKept m && a.kept m && b.kept m && (m.keepW r.name || !m.keepL x)
  | .xchg x r e => r.idxKept m && e.kept m && (m.keepW r.name || !m.keepL x)
  | .choose _ b => b.kept m
  | .br c _ => c.kept m
  | .jmp _ | .label _ | .prim _ | .fence => true
  | .switch .. | .ctxinit .. => false

/-- The instruction writes private state only. -/
def Instr.effectFree (m : RMap) : Instr → Bool
  | .assign x _ | .load x _ | .choose x _ => !m.keepL x
  | .store r _ => !m.keepW r.name
  | .fetchAdd x r _ | .xchg x r _ | .cas x r _ _ => !m.keepL x && !m.keepW r.name
  | .br .. | .jmp _ | .label _ | .prim _ | .fence => true
  | .switch .. | .ctxinit .. => false

/-- Where control may go from `ins` at `p`. -/
def Instr.succs (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

/-- An abstract instruction that only moves control, and where to. -/
def Instr.absSucc (pa : Nat) : Instr → Option Nat
  | .jmp t => some t
  | .br .tt _ | .label _ | .prim _ | .fence => some (pa + 1)
  | _ => none

/-- A concrete instruction at `p` with no abstract step: private
effect, successors at the same abstract pc. -/
def stutterOK (m : RMap) (p : Nat) (ins : Instr) : Bool :=
  ins.effectFree m && (ins.succs p).all (fun q => m.φ q == m.φ p)

/-- A concrete instruction at `p` standing for the abstract instruction
at `m.φ p`: the same instruction with successors shifted, or a private
effect standing for an abstract control move. -/
def matchOK (m : RMap) (Pa : List Instr) (p : Nat) (ins : Instr) : Bool :=
  match Pa[m.φ p]? with
  | none => false
  | some insA =>
    (match ins, insA with
     | .br c t, .br c' t' => c == c' && c.kept m && (m.φ (p + 1) == m.φ p + 1) && (m.φ t == t')
     | .jmp t, .jmp t' => m.φ t == t'
     | .br .., _ | .jmp _, _ | .switch .., _ | .ctxinit .., _ => false
     | _, _ => ins == insA && ins.readsKept m && (m.φ (p + 1) == m.φ p + 1))
    || (ins.effectFree m &&
        match insA.absSucc (m.φ p) with
        | some q => (ins.succs p).all (fun r => m.φ r == q)
        | none => false)

/-- Every instruction of `Pc` stutters or matches. -/
def simOK (m : RMap) (Pc Pa : List Instr) : Bool :=
  (List.range Pc.length).all fun p =>
    match Pc[p]? with
    | some ins => stutterOK m p ins || matchOK m Pa p ins
    | none => true

/-- `Pa` reads kept state only. -/
def respects (m : RMap) (Pa : List Instr) : Bool := Pa.all (·.readsKept m)

/-! ## Soundness -/

theorem Cpu.ext' {a b : Cpu} (hpc : a.pc = b.pc) (hid : a.id = b.id) (hl : a.l = b.l) : a = b := by
  cases a; cases b; simp_all

theorem Sys.ext' {a b : Sys n} (hg : a.g = b.g) (hc : a.cpu = b.cpu) (hx : a.ctx = b.ctx) : a = b := by
  cases a; cases b; simp_all

theorem step_plain {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) :
    step prog s k v =
      { s with g := (execInstr s.g (s.cpu k) v ins).1, cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } := by
  unfold step; rw [h]; cases ins <;> simp [Instr.plain] at hp ⊢

theorem step_none {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat}
    (h : prog[(s.cpu k).pc]? = none) : step prog s k v = s := by
  unfold step; rw [h]

theorem exec_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) : (execInstr g c v ins).2.id = c.id := by
  cases ins <;> rfl

/-- The pc after a plain instruction that is not a jump. -/
theorem exec_pc_data (g : Store) (c : Cpu) (v : Nat) {ins : Instr}
    (h : ∀ cd t, ins ≠ .br cd t) (h' : ∀ t, ins ≠ .jmp t) : (execInstr g c v ins).2.pc = c.pc + 1 := by
  cases ins <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _)

/-- The kept part of the store after an instruction that reads kept
state only is the same from the projected state. -/
theorem exec_store_kept (m : RMap) {g : Store} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id)
    {ins : Instr} (hk : ins.readsKept m = true) (v : Nat) :
    m.store (execInstr g c v ins).1 = m.store (execInstr (m.store g) c' v ins).1 := by
  cases ins with
  | store r e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1, Expr.eval_kept hl hid hk.2]
    by_cases hw : m.keepW r.name = true
    · rw [m.store_set_kept hw, m.store_set_kept hw, m.store_idem]
    · simp at hw; rw [m.store_set_unkept hw, m.store_set_unkept hw, m.store_idem]
  | fetchAdd x r e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1, Expr.eval_kept hl hid hk.1.2]
    by_cases hw : m.keepW r.name = true
    · rw [m.store_set_kept hw, m.store_set_kept hw, m.store_idem, m.store_kept hw]
    · simp at hw; rw [m.store_set_unkept hw, m.store_set_unkept hw, m.store_idem]
  | xchg x r e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1, Expr.eval_kept hl hid hk.1.2]
    by_cases hw : m.keepW r.name = true
    · rw [m.store_set_kept hw, m.store_set_kept hw, m.store_idem]
    · simp at hw; rw [m.store_set_unkept hw, m.store_set_unkept hw, m.store_idem]
  | cas x r a b =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1.1, Expr.eval_kept hl hid hk.1.1.2,
               Expr.eval_kept hl hid hk.1.2]
    by_cases hw : m.keepW r.name = true
    · rw [m.store_kept hw]
      by_cases hc : g r.name (r.eval c) = a.eval c
      · simp only [hc, ite_true]; rw [m.store_set_kept hw, m.store_set_kept hw, m.store_idem]
      · simp only [hc, ite_false, m.store_idem]
    · simp at hw
      by_cases hc : g r.name (r.eval c) = a.eval c <;>
        by_cases hc' : m.store g r.name (r.eval c) = a.eval c <;>
        simp only [hc, hc', ite_true, ite_false, m.store_set_unkept hw, m.store_idem]
  | switch _ _ => simp [Instr.readsKept] at hk
  | ctxinit _ _ => simp [Instr.readsKept] at hk
  | _ => simp only [execInstr, m.store_idem]

/-- The kept locals after an instruction that reads kept state only are
the same from the projected state. -/
theorem exec_locals_kept (m : RMap) {g : Store} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id)
    {ins : Instr} (hk : ins.readsKept m = true) (v : Nat) :
    m.locals (execInstr g c v ins).2.l = m.locals (execInstr (m.store g) c' v ins).2.l := by
  have hidem : m.locals c'.l = m.locals c.l := by rw [hl, m.locals_idem]
  cases ins with
  | assign x e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Expr.eval_kept hl hid hk]
    by_cases hx : m.keepL x = true
    · rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | load x r =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1]
    by_cases hx : m.keepL x = true
    · have hw : m.keepW r.name = true := by rcases hk.2 with h | h; exact h; simp_all
      rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem, m.store_kept hw]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | fetchAdd x r e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1]
    by_cases hx : m.keepL x = true
    · have hw : m.keepW r.name = true := by rcases hk.2 with h | h; exact h; simp_all
      rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem, m.store_kept hw]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | xchg x r e =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1]
    by_cases hx : m.keepL x = true
    · have hw : m.keepW r.name = true := by rcases hk.2 with h | h; exact h; simp_all
      rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem, m.store_kept hw]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | cas x r a b =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Ref.eval_kept hl hid hk.1.1.1]
    by_cases hx : m.keepL x = true
    · have hw : m.keepW r.name = true := by rcases hk.2 with h | h; exact h; simp_all
      rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem, m.store_kept hw]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | choose x b =>
    simp [Instr.readsKept] at hk
    simp only [execInstr, Expr.eval_kept hl hid hk]
    by_cases hx : m.keepL x = true
    · rw [m.locals_upd_kept hx, m.locals_upd_kept hx, hidem]
    · simp at hx; rw [m.locals_upd_unkept hx, m.locals_upd_unkept hx, hidem]
  | switch _ _ => simp [Instr.readsKept] at hk
  | ctxinit _ _ => simp [Instr.readsKept] at hk
  | _ => simp only [execInstr, hidem]

/-- The pc after an instruction that reads kept state only is the same
from the projected state, at the same pc. -/
theorem exec_pc_kept (m : RMap) {g : Store} {c c' : Cpu} (hl : c'.l = m.locals c.l) (hid : c'.id = c.id)
    (hpc : c'.pc = c.pc) {ins : Instr} (hk : ins.readsKept m = true) (v : Nat) :
    (execInstr (m.store g) c' v ins).2.pc = (execInstr g c v ins).2.pc := by
  cases ins with
  | br cd t => simp [Instr.readsKept] at hk; simp only [execInstr, Cond.eval_kept hl hid hk, hpc]
  | jmp t => rfl
  | switch _ _ => simp [Instr.readsKept] at hk
  | ctxinit _ _ => simp [Instr.readsKept] at hk
  | _ => simp only [execInstr, hpc]

theorem readsKept_plain {m : RMap} {ins : Instr} (h : ins.readsKept m = true) : ins.plain = true := by
  cases ins <;> simp_all [Instr.readsKept, Instr.plain]

/-- An abstract step's projection depends only on the projection. -/
theorem projS_step (m : RMap) {Pa : List Instr} (hr : respects m Pa = true) (s : Sys n) (k : Fin n) (v : Nat) :
    m.projS (step Pa s k v) = m.projS (step Pa (m.projS s) k v) := by
  have hpc : ((m.projS s).cpu k).pc = (s.cpu k).pc := rfl
  cases h : Pa[(s.cpu k).pc]? with
  | none =>
    rw [step_none h, step_none (by rw [hpc]; exact h), m.projS_projS]
  | some ins =>
    have hk : ins.readsKept m = true := List.all_eq_true.1 hr ins (List.mem_of_getElem? h)
    rw [step_plain h (readsKept_plain hk), step_plain (by rw [hpc]; exact h) (readsKept_plain hk)]
    refine Sys.ext' ?_ ?_ (by funext t; simp only [RMap.projS, m.projT_projT])
    · exact exec_store_kept m (c := s.cpu k) (c' := m.proj (s.cpu k)) rfl rfl hk v
    · funext i
      by_cases hik : i = k
      · subst hik
        simp only [RMap.projS, upd_same]
        refine Cpu.ext' ?_ ?_ ?_
        · exact (exec_pc_kept m (c := s.cpu i) (c' := m.proj (s.cpu i)) rfl rfl rfl hk v).symm
        · simp [RMap.proj, exec_id]
        · simp only [RMap.proj]; exact exec_locals_kept m (c := s.cpu i) (c' := m.proj (s.cpu i)) rfl rfl hk v
      · simp only [RMap.projS, upd_ne _ _ _ _ hik, m.proj_proj]

/-- The effect of an instruction that writes private state only. -/
theorem exec_effectFree_store (m : RMap) {g : Store} {c : Cpu} {ins : Instr} (h : ins.effectFree m = true) (v : Nat) :
    m.store (execInstr g c v ins).1 = m.store g := by
  cases ins with
  | store r e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.store_set_unkept h]
  | fetchAdd x r e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.store_set_unkept h.2]
  | xchg x r e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.store_set_unkept h.2]
  | cas x r a b =>
    simp [Instr.effectFree] at h; simp only [execInstr]
    by_cases hc : g r.name (r.eval c) = a.eval c <;> simp only [hc, ite_true, ite_false, m.store_set_unkept h.2]
  | switch _ _ => simp [Instr.effectFree] at h
  | ctxinit _ _ => simp [Instr.effectFree] at h
  | _ => rfl

theorem exec_effectFree_locals (m : RMap) {g : Store} {c : Cpu} {ins : Instr} (h : ins.effectFree m = true) (v : Nat) :
    m.locals (execInstr g c v ins).2.l = m.locals c.l := by
  cases ins with
  | assign x e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h]
  | load x r => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h]
  | choose x b => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h]
  | fetchAdd x r e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h.1]
  | xchg x r e => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h.1]
  | cas x r a b => simp [Instr.effectFree] at h; simp only [execInstr]; rw [m.locals_upd_unkept h.1]
  | switch _ _ => simp [Instr.effectFree] at h
  | ctxinit _ _ => simp [Instr.effectFree] at h
  | _ => rfl

theorem effectFree_plain {m : RMap} {ins : Instr} (h : ins.effectFree m = true) : ins.plain = true := by
  cases ins <;> simp_all [Instr.effectFree, Instr.plain]

/-- The pc after any plain instruction is one of its successors. -/
theorem exec_pc_succs (g : Store) (c : Cpu) (v : Nat) {ins : Instr} (hp : ins.plain = true) :
    (execInstr g c v ins).2.pc ∈ ins.succs c.pc := by
  cases ins with
  | br cd t => simp only [execInstr, Instr.succs]; by_cases h : cd.eval c = true <;> simp [h]
  | jmp t => simp [execInstr, Instr.succs]
  | switch _ _ => simp [Instr.plain] at hp
  | ctxinit _ _ => simp [Instr.plain] at hp
  | _ => simp [execInstr, Instr.succs]

theorem stutter_sound (m : RMap) {Pc : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : Pc[(s.cpu k).pc]? = some ins) (hs : stutterOK m (s.cpu k).pc ins = true) :
    m.absS (step Pc s k v) = m.absS s := by
  simp only [stutterOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs
  rw [step_plain h (effectFree_plain hs.1)]
  refine Sys.ext' ?_ ?_ rfl
  · exact exec_effectFree_store m hs.1 v
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · exact hs.2 _ (exec_pc_succs _ _ _ (effectFree_plain hs.1))
      · simp [RMap.abs, exec_id]
      · simp only [RMap.abs]; exact exec_effectFree_locals m hs.1 v
    · simp only [RMap.absS, upd_ne _ _ _ _ hik]

/-- An abstract control-only instruction moves to `absSucc` and nothing else. -/
theorem exec_absSucc {g : Store} {c : Cpu} {ins : Instr} {q : Nat} (h : ins.absSucc c.pc = some q) (v : Nat) :
    (execInstr g c v ins).1 = g ∧ (execInstr g c v ins).2.pc = q ∧ (execInstr g c v ins).2.l = c.l ∧
    ins.plain = true := by
  cases ins with
  | jmp t => simp [Instr.absSucc] at h; subst h; simp [execInstr, Instr.plain]
  | br cd t =>
    cases cd with
    | tt => simp [Instr.absSucc] at h; subst h; simp [execInstr, Cond.eval, Instr.plain]
    | _ => simp [Instr.absSucc] at h
  | label _ => simp [Instr.absSucc] at h; subst h; simp [execInstr, Instr.plain]
  | prim _ => simp [Instr.absSucc] at h; subst h; simp [execInstr, Instr.plain]
  | fence => simp [Instr.absSucc] at h; subst h; simp [execInstr, Instr.plain]
  | _ => simp [Instr.absSucc] at h

/-- The same data instruction in both programs, successors shifted. -/
theorem match_data_sound (m : RMap) {Pc Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins insA : Instr}
    (h : Pc[(s.cpu k).pc]? = some ins) (hA : Pa[((m.absS s).cpu k).pc]? = some insA)
    (hm : (ins == insA && ins.readsKept m && (m.φ ((s.cpu k).pc + 1) == m.φ (s.cpu k).pc + 1)) = true)
    (hbr : ∀ cd t, ins ≠ .br cd t) (hjmp : ∀ t, ins ≠ .jmp t) :
    m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨heq, hk⟩, hφ⟩ := hm
  subst heq
  rw [step_plain h (readsKept_plain hk), step_plain hA (readsKept_plain hk)]
  refine Sys.ext' ?_ ?_ ?_
  · exact exec_store_kept m (c := s.cpu k) (c' := m.abs (s.cpu k)) rfl rfl hk v
  · funext i
    by_cases hik : i = k
    · subst hik
      have hloc := exec_locals_kept m (g := s.g) (c := s.cpu i) (c' := m.abs (s.cpu i)) rfl rfl hk v
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]
        rw [exec_pc_data _ _ _ hbr hjmp, exec_pc_data _ _ _ hbr hjmp]; exact hφ
      · simp [RMap.abs, RMap.proj, exec_id]
      · simp only [RMap.abs, RMap.proj] at hloc ⊢; exact hloc
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik, m.proj_abs]
  · funext t; simp only [RMap.absS, RMap.projS, m.projT_absT]

/-- A branch in both programs, on a kept condition, targets shifted. -/
theorem match_br_sound (m : RMap) {Pc Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {cd cd' : Cond} {t t' : Nat}
    (h : Pc[(s.cpu k).pc]? = some (.br cd t)) (hA : Pa[((m.absS s).cpu k).pc]? = some (.br cd' t'))
    (hm : (cd == cd' && cd.kept m && (m.φ ((s.cpu k).pc + 1) == m.φ (s.cpu k).pc + 1) && (m.φ t == t')) = true) :
    m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hcd, hk⟩, h1⟩, ht⟩ := hm
  subst hcd
  rw [step_plain h rfl, step_plain hA rfl]
  refine Sys.ext' ?_ ?_ ?_
  · simp only [RMap.absS, RMap.projS, execInstr, m.store_idem]
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      have hce : cd.eval { pc := m.φ (s.cpu i).pc, id := (s.cpu i).id, l := m.locals (s.cpu i).l } = cd.eval (s.cpu i) :=
        Cond.eval_kept (m := m) (c := s.cpu i)
          (c' := { pc := m.φ (s.cpu i).pc, id := (s.cpu i).id, l := m.locals (s.cpu i).l }) rfl rfl hk
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj, execInstr, hce]
        by_cases hc : cd.eval (s.cpu i) = true <;> simp [hc, h1, ht]
      · simp [RMap.abs, RMap.proj, execInstr]
      · simp [RMap.abs, RMap.proj, execInstr, m.locals_idem]
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik, m.proj_abs]
  · funext t; simp only [RMap.absS, RMap.projS, m.projT_absT]

/-- A jump in both programs, target shifted. -/
theorem match_jmp_sound (m : RMap) {Pc Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {t t' : Nat}
    (h : Pc[(s.cpu k).pc]? = some (.jmp t)) (hA : Pa[((m.absS s).cpu k).pc]? = some (.jmp t'))
    (hm : (m.φ t == t') = true) :
    m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  simp only [beq_iff_eq] at hm
  rw [step_plain h rfl, step_plain hA rfl]
  refine Sys.ext' ?_ ?_ ?_
  · simp only [RMap.absS, RMap.projS, execInstr, m.store_idem]
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      exact Cpu.ext' (by simp [RMap.abs, RMap.proj, execInstr, hm]) (by simp [RMap.abs, RMap.proj, execInstr])
        (by simp [RMap.abs, RMap.proj, execInstr, m.locals_idem])
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik, m.proj_abs]
  · funext t; simp only [RMap.absS, RMap.projS, m.projT_absT]

/-- A private-effect instruction standing for an abstract control move. -/
theorem match_ctl_sound (m : RMap) {Pc Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins insA : Instr} {q : Nat}
    (h : Pc[(s.cpu k).pc]? = some ins) (hA : Pa[((m.absS s).cpu k).pc]? = some insA)
    (hef : ins.effectFree m = true) (hq : insA.absSucc (m.φ (s.cpu k).pc) = some q)
    (hs : ∀ r ∈ ins.succs (s.cpu k).pc, m.φ r = q) :
    m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  have hq' : insA.absSucc (m.abs (s.cpu k)).pc = some q := hq
  obtain ⟨hg, hpc, hl, hpl⟩ := exec_absSucc (g := m.store s.g) (c := m.abs (s.cpu k)) (v := v) hq'
  rw [step_plain h (effectFree_plain hef), step_plain hA hpl]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store _ = m.store _
    rw [exec_effectFree_store m hef v]; simp only [RMap.absS] at hg ⊢; rw [hg, m.store_idem]
  · funext i
    by_cases hik : i = k
    · subst hik
      have hpc' : (execInstr (m.store s.g) { pc := m.φ (s.cpu i).pc, id := (s.cpu i).id, l := m.locals (s.cpu i).l } v insA).2.pc = q := hpc
      have hl' : (execInstr (m.store s.g) { pc := m.φ (s.cpu i).pc, id := (s.cpu i).id, l := m.locals (s.cpu i).l } v insA).2.l = m.locals (s.cpu i).l := hl
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]; rw [hpc']; exact hs _ (exec_pc_succs _ _ _ (effectFree_plain hef))
      · simp [RMap.abs, RMap.proj, exec_id]
      · simp only [RMap.abs, RMap.proj]; rw [exec_effectFree_locals m hef v, hl', m.locals_idem]
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik, m.proj_abs]
  · funext t; simp only [RMap.absS, RMap.projS, m.projT_absT]

theorem match_sound (m : RMap) {Pc Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : Pc[(s.cpu k).pc]? = some ins) (hm : matchOK m Pa (s.cpu k).pc ins = true) :
    m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  have hpcA : ((m.absS s).cpu k).pc = m.φ (s.cpu k).pc := rfl
  unfold matchOK at hm
  cases hA : Pa[m.φ (s.cpu k).pc]? with
  | none => rw [hA] at hm; simp at hm
  | some insA =>
    rw [hA] at hm
    have hA' : Pa[((m.absS s).cpu k).pc]? = some insA := by rw [hpcA]; exact hA
    simp only [Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · cases ins <;> cases insA <;>
        first
        | (refine match_data_sound m h hA' hm ?_ ?_ <;> (simp; done))
        | exact match_br_sound m h hA' hm
        | exact match_jmp_sound m h hA' hm
        | simp at hm
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨hef, hq⟩ := hm
      cases hs : insA.absSucc (m.φ (s.cpu k).pc) with
      | none => rw [hs] at hq; simp at hq
      | some q =>
        rw [hs] at hq
        simp only [List.all_eq_true, beq_iff_eq] at hq
        exact match_ctl_sound m h hA' hef hs hq

/-- One concrete step stutters or matches one abstract step. -/
theorem sim_step (m : RMap) {Pc Pa : List Instr} (hsim : simOK m Pc Pa = true) (s : Sys n) (k : Fin n) (v : Nat) :
    m.absS (step Pc s k v) = m.absS s ∨ m.absS (step Pc s k v) = m.projS (step Pa (m.absS s) k v) := by
  cases h : Pc[(s.cpu k).pc]? with
  | none => left; rw [step_none h]
  | some ins =>
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h
    have hp := List.all_eq_true.1 hsim _ (List.mem_range.2 hlt)
    rw [h] at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with hs | hm
    · exact Or.inl (stutter_sound m h hs)
    · exact Or.inr (match_sound m h hm)

/-- Every state the concrete program reaches projects to a state the
abstract program reaches. -/
theorem Reach_refines (m : RMap) {Pc Pa : List Instr} (hr : respects m Pa = true) (hsim : simOK m Pc Pa = true)
    (h0 : m.φ 0 = 0) {s : Sys n} (h : Reach Pc (init n) s) :
    ∃ s', Reach Pa (init n) s' ∧ m.absS s = m.projS s' := by
  induction h with
  | refl =>
    refine ⟨init n, Reach.refl, Sys.ext' rfl ?_ ?_⟩
    · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, h0]
    · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, h0]
  | next k v _ ih =>
    obtain ⟨s', hr', he⟩ := ih
    rcases sim_step m hsim _ k v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step Pa s' k v, Reach.next k v hr', by rw [hm, he]; exact (projS_step m hr s' k v).symm⟩

/-- What the equation of projections says about one CPU and one word. -/
theorem refines_pc (m : RMap) {s s' : Sys n} (he : m.absS s = m.projS s') (c : Fin n) :
    m.φ (s.cpu c).pc = (s'.cpu c).pc := by
  have := congrArg (fun t => (t.cpu c).pc) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this

theorem refines_local (m : RMap) {s s' : Sys n} (he : m.absS s = m.projS s') (c : Fin n) {x : String}
    (hx : m.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := by
  have := congrArg (fun t => (t.cpu c).l x) he
  simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, hx] using this

theorem refines_word (m : RMap) {s s' : Sys n} (he : m.absS s = m.projS s') {w : String} (hw : m.keepW w = true)
    (i : Nat) : s.g w i = s'.g w i := by
  have := congrArg (fun t => t.g w i) he
  simpa [RMap.absS, RMap.projS, RMap.store, hw] using this

end Model
