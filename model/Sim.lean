-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine

/-!
# model/Sim.lean

Forward simulation with an abstract program that has state of its
own (PLAN.md, 7b, part A).

model/Refine.lean relates a concrete program to an abstract one by a
syntactic check, and asks that the abstract program read only what
the map keeps. That fits a procedure whose specification is a few
instructions on the caller's own words. It does not fit a
specification that keeps a word the concrete program lacks (a queue's
membership word, where the real queue is heads and links), nor one
whose single step stands for several of the abstract program's. This
module is the same relation, `m.absS c = m.projS a`, used one step at
a time against any related abstract state `a` instead of the
abstraction itself, so that:

* the abstract program may read and write words and locals the map
  drops; the relation says nothing of them, and a client carries what
  it needs of them in a relation of its own beside this one;
* a concrete step may be answered by any number of abstract steps of
  the same CPU (`stepsK`), each justified in turn;
* the instructions Refine.lean's check leaves out are covered: a
  context switch and a context's preparation that both programs make
  (`switch_rel`, `ctxinit_rel`), and a concrete instruction and an
  abstract one that each write only what the map drops (`invis_rel`:
  a linearization point's store to the real structure against the
  specification's store to its own word).

`sim_reach` is the induction: a relation that holds initially and is
kept by every concrete step, each answered by abstract steps from a
reachable abstract state, holds of every state the concrete program
reaches with some state the abstract program reaches. The client's
relation is this module's equation of projections together with
whatever it needs of the dropped state (an invariant of the concrete
structure; what the abstract program's own words say of it).
-/

set_option warningAsError true

namespace Model

variable {n : Nat}

/-- Several steps of one CPU, one environment value each. -/
def stepsK (prog : List Instr) (k : Fin n) (s : Sys n) (vs : List Nat) : Sys n :=
  vs.foldl (fun s v => step prog s k v) s

@[simp] theorem stepsK_nil (prog : List Instr) (k : Fin n) (s : Sys n) : stepsK prog k s [] = s := rfl
@[simp] theorem stepsK_cons (prog : List Instr) (k : Fin n) (s : Sys n) (v : Nat) (vs : List Nat) :
    stepsK prog k s (v :: vs) = stepsK prog k (step prog s k v) vs := rfl

theorem Reach.stepsK {prog : List Instr} {s0 s : Sys n} (h : Reach prog s0 s) (k : Fin n)
    (vs : List Nat) : Reach prog s0 (Model.stepsK prog k s vs) := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (Reach.next k v h)

/-- Forward simulation: a relation that holds of the initial states
and that every concrete step keeps, against some reachable abstract
state, relates every state the concrete program reaches to one the
abstract program reaches. -/
theorem sim_reach {Pc Pa : List Instr} {Rel : Sys n → Sys n → Prop}
    (h0 : Rel (init n) (init n))
    (hstep : ∀ (c a : Sys n) (k : Fin n) (v : Nat), Reach Pc (init n) c → Reach Pa (init n) a →
      Rel c a → ∃ a', Reach Pa (init n) a' ∧ Rel (step Pc c k v) a')
    {c : Sys n} (h : Reach Pc (init n) c) : ∃ a, Reach Pa (init n) a ∧ Rel c a := by
  induction h with
  | refl => exact ⟨init n, Reach.refl, h0⟩
  | next k v hr ih =>
    obtain ⟨a, ha, hrel⟩ := ih
    exact hstep _ a k v hr ha hrel

/-! ## The equation of projections, one step at a time -/

theorem rel_g (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) : m.store c.g = m.store a.g :=
  congrArg Sys.g he

theorem rel_cpu (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) :
    m.abs (c.cpu k) = m.proj (a.cpu k) :=
  congrFun (congrArg Sys.cpu he) k

theorem rel_ctx (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (t : Nat) :
    m.absT (c.ctx t) = m.projT (a.ctx t) :=
  congrFun (congrArg Sys.ctx he) t

theorem rel_pc (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) :
    (a.cpu k).pc = m.φ (c.cpu k).pc :=
  (congrArg Cpu.pc (rel_cpu m he k)).symm

theorem rel_id (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) :
    (a.cpu k).id = (c.cpu k).id :=
  (congrArg Cpu.id (rel_cpu m he k)).symm

theorem rel_locals (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) :
    m.locals (a.cpu k).l = m.locals (c.cpu k).l :=
  (congrArg Cpu.l (rel_cpu m he k)).symm

/-- A kept local has the same value on both sides. -/
theorem rel_local (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) {x : String}
    (hx : m.keepL x = true) : (a.cpu k).l x = (c.cpu k).l x := by
  have := congrFun (rel_locals m he k) x
  simpa [RMap.locals, hx] using this

/-- A kept word has the same value on both sides. -/
theorem rel_word (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) {w : String}
    (hw : m.keepW w = true) (i : Nat) : a.g w i = c.g w i := by
  have := congrFun (congrFun (rel_g m he) w) i
  simpa [RMap.store, hw] using this.symm

/-- An expression over kept locals has the same value on both sides. -/
theorem rel_eval (m : RMap) {c a : Sys n} (he : m.absS c = m.projS a) (k : Fin n) {e : Expr}
    (hk : e.kept m = true) : e.eval (a.cpu k) = e.eval (c.cpu k) := by
  have h1 : e.eval (m.abs (c.cpu k)) = e.eval (c.cpu k) :=
    Expr.eval_kept (m := m) (c := c.cpu k) (c' := m.abs (c.cpu k)) rfl rfl hk
  have h2 : e.eval (m.proj (a.cpu k)) = e.eval (a.cpu k) :=
    Expr.eval_kept (m := m) (c := a.cpu k) (c' := m.proj (a.cpu k)) rfl rfl hk
  rw [← h2, ← rel_cpu m he k, h1]

/-- An abstract step's projection depends only on the projection, at
an instruction that reads kept state only (Refine.lean's
`projS_step`, for one instruction, not a whole program's). -/
theorem projS_step_at (m : RMap) {Pa : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : Pa[(s.cpu k).pc]? = some ins) (hk : ins.readsKept m = true) :
    m.projS (step Pa s k v) = m.projS (step Pa (m.projS s) k v) := by
  have hpc : ((m.projS s).cpu k).pc = (s.cpu k).pc := rfl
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
      · simp only [RMap.proj]
        exact exec_locals_kept m (c := s.cpu i) (c' := m.proj (s.cpu i)) rfl rfl hk v
    · simp only [RMap.projS, upd_ne _ _ _ _ hik, m.proj_proj]

/-- A concrete step with no abstract step. -/
theorem stutter_rel (m : RMap) {Pc : List Instr} {c a : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hs : stutterOK m (c.cpu k).pc ins = true) : m.absS (step Pc c k v) = m.projS a :=
  (stutter_sound m h hs).trans he

/-- A concrete step answered by the abstract instruction it matches,
from any related abstract state. -/
theorem match_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v : Nat}
    {ins insA : Instr} (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hm : matchOK m Pa (c.cpu k).pc ins = true) (hA : Pa[(a.cpu k).pc]? = some insA)
    (hk : insA.readsKept m = true) : m.absS (step Pc c k v) = m.projS (step Pa a k v) := by
  rw [match_sound m h hm, he]
  exact (projS_step_at m hA hk).symm

/-- A concrete instruction and an abstract one that each write only
what the map drops, the abstract one falling through: the real
structure's store against the specification's store to a word of its
own. -/
theorem invis_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {ins insA : Instr} (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hef : ins.effectFree m = true) (hA : Pa[(a.cpu k).pc]? = some insA)
    (hefA : insA.effectFree m = true) (hnb : ∀ cd t, insA ≠ .br cd t) (hnj : ∀ t, insA ≠ .jmp t)
    (hsucc : ∀ q ∈ ins.succs (c.cpu k).pc, m.φ q = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  rw [step_plain h (effectFree_plain hef), step_plain hA (effectFree_plain hefA)]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store _ = m.store _
    rw [exec_effectFree_store m hef, exec_effectFree_store m hefA]; exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]
        rw [hsucc _ (exec_pc_succs _ _ _ (effectFree_plain hef)), exec_pc_data _ _ _ hnb hnj,
          rel_pc m he i]
      · simp [RMap.abs, RMap.proj, exec_id, rel_id m he i]
      · simp only [RMap.abs, RMap.proj]
        rw [exec_effectFree_locals m hef, exec_effectFree_locals m hefA]
        exact (rel_locals m he i).symm
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

/-- A context prepared by both programs: the same thread, the entry
point mapped. -/
theorem ctxinit_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {t : Expr} {p0 p0' : Nat} (he : m.absS c = m.projS a)
    (h : Pc[(c.cpu k).pc]? = some (.ctxinit t p0)) (hA : Pa[(a.cpu k).pc]? = some (.ctxinit t p0'))
    (ht : t.kept m = true) (hp0 : m.φ p0 = p0')
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  have hev := rel_eval m he k ht
  simp only [step, h, hA]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store c.g = m.store a.g
    exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]; rw [hφ, rel_pc m he i]
      · simp [RMap.abs, RMap.proj, rel_id m he i]
      · simp only [RMap.abs, RMap.proj]; exact (rel_locals m he i).symm
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext τ
    simp only [RMap.absS, RMap.projS]
    rw [hev]
    by_cases hτ : τ = t.eval (c.cpu k)
    · subst hτ
      simp only [upd_same, RMap.absT, RMap.projT, hp0]
      rw [rel_locals m he k]
    · simp only [upd_ne _ _ _ _ hτ]; exact rel_ctx m he τ

/-- A context switch made by both programs. -/
theorem switch_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {sv ld : Expr} (he : m.absS c = m.projS a)
    (h : Pc[(c.cpu k).pc]? = some (.switch sv ld)) (hA : Pa[(a.cpu k).pc]? = some (.switch sv ld))
    (hs : sv.kept m = true) (hl : ld.kept m = true)
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  have hes := rel_eval m he k hs
  have hel := rel_eval m he k hl
  -- the contexts after the save, related pointwise
  have hctx : ∀ τ, m.absT (upd c.ctx (sv.eval (c.cpu k)) { pc := (c.cpu k).pc + 1, l := (c.cpu k).l } τ) =
      m.projT (upd a.ctx (sv.eval (c.cpu k)) { pc := (a.cpu k).pc + 1, l := (a.cpu k).l } τ) := by
    intro τ
    by_cases hτ : τ = sv.eval (c.cpu k)
    · subst hτ
      simp only [upd_same, RMap.absT, RMap.projT]
      rw [hφ, rel_pc m he k, rel_locals m he k]
    · simp only [upd_ne _ _ _ _ hτ]; exact rel_ctx m he τ
  simp only [step, h, hA, hes, hel]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store c.g = m.store a.g
    exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      have hb := hctx (ld.eval (c.cpu i))
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]; exact congrArg Ctxt.pc hb
      · simp [RMap.abs, RMap.proj, rel_id m he i]
      · simp only [RMap.abs, RMap.proj]; exact congrArg Ctxt.l hb
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext τ; exact hctx τ

/-- A store by both programs to the same word, index and value. -/
theorem store_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {r r' : Ref} {e e' : Expr} (he : m.absS c = m.projS a)
    (h : Pc[(c.cpu k).pc]? = some (.store r e)) (hA : Pa[(a.cpu k).pc]? = some (.store r' e'))
    (hn : r.name = r'.name) (hi : r.eval (c.cpu k) = r'.eval (a.cpu k))
    (hv : e.eval (c.cpu k) = e'.eval (a.cpu k))
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  rw [step_plain h rfl, step_plain hA rfl]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store (c.g.set r.name (r.eval (c.cpu k)) (e.eval (c.cpu k))) =
      m.store (a.g.set r'.name (r'.eval (a.cpu k)) (e'.eval (a.cpu k)))
    rw [hn, hi, hv]
    by_cases hk : m.keepW r'.name = true
    · rw [m.store_set_kept hk, m.store_set_kept hk, rel_g m he]
    · have hk' : m.keepW r'.name = false := by simpa using hk
      rw [m.store_set_unkept hk', m.store_set_unkept hk']; exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · show m.φ ((c.cpu i).pc + 1) = (a.cpu i).pc + 1
        rw [hφ, rel_pc m he i]
      · exact (rel_id m he i).symm
      · exact (rel_locals m he i).symm
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

/-- A branch by both programs whose conditions agree, though they may
read what the map drops. -/
theorem br_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {cd cd' : Cond} {t t' : Nat} (he : m.absS c = m.projS a)
    (h : Pc[(c.cpu k).pc]? = some (.br cd t)) (hA : Pa[(a.cpu k).pc]? = some (.br cd' t'))
    (hcd : cd.eval (c.cpu k) = cd'.eval (a.cpu k))
    (hφ1 : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) (hφ2 : m.φ t = t') :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  rw [step_plain h rfl, step_plain hA rfl]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store c.g = m.store a.g
    exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · show m.φ (if cd.eval (c.cpu i) then (c.cpu i).pc + 1 else t) =
          (if cd'.eval (a.cpu i) then (a.cpu i).pc + 1 else t')
        rw [hcd]
        by_cases hb : cd'.eval (a.cpu i) = true
        · simp only [hb, ite_true]; rw [hφ1, rel_pc m he i]
        · simp only [hb]; exact hφ2
      · exact (rel_id m he i).symm
      · exact (rel_locals m he i).symm
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

theorem stepsK_cpu_other (prog : List Instr) (k j : Fin n) (h : j ≠ k) (s : Sys n) (vs : List Nat) :
    (stepsK prog k s vs).cpu j = s.cpu j := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [stepsK_cons, ih]
    unfold step
    rcases hins : prog[(s.cpu k).pc]? with _ | ins
    · rfl
    · cases ins <;> simp [upd_ne _ _ _ _ h]

/-! ## A step as a function of what it reads

A step of CPU `k` reads memory, `k`'s own state and the contexts, and
changes those. So a rewriting of the CPUs' states that leaves `k`
alone, before the step and after it, commutes with the step
(`step_mapCpu`): a relation may view the other CPUs through such a
rewriting (a local that is a scratch cursor at some pcs, say) and
still use the lemmas above. -/

theorem upd_eq_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd, h]

theorem upd_twice {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd, h]

/-- One step of a CPU as a function of memory, the CPU and the
contexts. -/
def stepL (prog : List Instr) (g : Store) (c : Cpu) (ctx : Nat → Ctxt) (v : Nat) :
    Store × Cpu × (Nat → Ctxt) :=
  match prog[c.pc]? with
  | none => (g, c, ctx)
  | some (.switch save load) =>
      let ctx' := upd ctx (save.eval c) { pc := c.pc + 1, l := c.l }
      (g, { c with pc := (ctx' (load.eval c)).pc, l := (ctx' (load.eval c)).l }, ctx')
  | some (.ctxinit t pc0) =>
      (g, { c with pc := c.pc + 1 }, upd ctx (t.eval c) { pc := pc0, l := c.l })
  | some ins => ((execInstr g c v ins).1, (execInstr g c v ins).2, ctx)

theorem step_eq (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    step prog s k v =
      { g := (stepL prog s.g (s.cpu k) s.ctx v).1, cpu := upd s.cpu k (stepL prog s.g (s.cpu k) s.ctx v).2.1,
        ctx := (stepL prog s.g (s.cpu k) s.ctx v).2.2 } := by
  unfold step stepL
  rcases h : prog[(s.cpu k).pc]? with _ | ins
  · simp [upd_eq_self]
  · cases ins <;> rfl

/-- A step changes memory, the stepping CPU and the contexts. -/
theorem step_shape (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    step prog s k v =
      { g := (step prog s k v).g, cpu := upd s.cpu k ((step prog s k v).cpu k),
        ctx := (step prog s k v).ctx } := by
  rw [step_eq]
  refine Sys.ext' rfl ?_ rfl
  funext j
  by_cases hj : j = k <;> simp [upd, hj]

/-- Rewrite every CPU's state. -/
def mapCpu (f : Cpu → Cpu) (s : Sys n) : Sys n := { s with cpu := fun j => f (s.cpu j) }

theorem step_mapCpu (f : Cpu → Cpu) (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat)
    (h1 : f (s.cpu k) = s.cpu k) (h2 : f ((step prog s k v).cpu k) = (step prog s k v).cpu k) :
    mapCpu f (step prog s k v) = step prog (mapCpu f s) k v := by
  have hk : (step prog s k v).cpu k = (stepL prog s.g (s.cpu k) s.ctx v).2.1 := by
    rw [step_eq]; simp
  rw [hk] at h2
  rw [step_eq prog (mapCpu f s), step_eq prog s]
  have e : (mapCpu f s).cpu k = s.cpu k := h1
  rw [e]
  refine Sys.ext' rfl ?_ rfl
  funext j
  by_cases hj : j = k
  · subst hj; simp [mapCpu, h2]
  · simp [mapCpu, hj]

theorem step_cpu_other (prog : List Instr) (s : Sys n) (k j : Fin n) (v : Nat) (h : j ≠ k) :
    (step prog s k v).cpu j = s.cpu j := by
  rw [step_eq]; simp [h]

theorem step_ctx_plain {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) : (step prog s k v).ctx = s.ctx := by
  rw [step_plain h hp]

theorem step_pc_succs {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) :
    ((step prog s k v).cpu k).pc ∈ ins.succs (s.cpu k).pc := by
  rw [step_plain h hp]; simp only [upd_same]; exact exec_pc_succs _ _ _ hp

/-- The abstract instruction a matched concrete one stands for reads
kept state only. -/
theorem matchOK_abs {m : RMap} {Pa : List Instr} {p : Nat} {ins : Instr}
    (h : matchOK m Pa p ins = true) : ∃ insA, Pa[m.φ p]? = some insA ∧ insA.readsKept m = true := by
  unfold matchOK at h
  cases hA : Pa[m.φ p]? with
  | none => rw [hA] at h; simp at h
  | some insA =>
    rw [hA] at h
    refine ⟨insA, rfl, ?_⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · cases ins <;> cases insA <;> simp only [Bool.and_eq_true, beq_iff_eq] at h <;>
        first
        | (obtain ⟨⟨e, hk⟩, _⟩ := h; cases e; exact hk)
        | (obtain ⟨⟨⟨e, hk⟩, _⟩, _⟩ := h; subst e; simpa [Instr.readsKept] using hk)
        | rfl
        | (simp at h)
    · cases insA with
      | br cd t => cases cd <;> simp [Instr.absSucc, Instr.readsKept, Cond.kept] at h ⊢
      | _ => simp [Instr.absSucc, Instr.readsKept] at h ⊢

/-! No `sorry` beneath the theorems. -/

/-- info: 'Model.sim_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms sim_reach
/-- info: 'Model.match_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms match_rel
/-- info: 'Model.invis_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invis_rel
/-- info: 'Model.switch_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms switch_rel
/-- info: 'Model.ctxinit_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ctxinit_rel

end Model
