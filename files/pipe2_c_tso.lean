-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_tso
import model.Call

/-!
# files/pipe2_c_tso.lean

Carry the pipe's simulation through x86-TSO. Keep just the stores
to visible words in each FIFO. A private store disappears, a flush
of a kept store flushes the oldest kept store, and a drain inside
the lock can be matched by flushing the abstract CPU's whole FIFO.
The pipe has no fence, so no abstract control move needs a drain.

For an instruction's CPU and its read-modify-writes, execute the SC
instruction on memory with that CPU's buffer drained (localSC).
That lets the same stutter and match proofs do the work under TSO.
Only the buffer action and the choice of memory to publish remain.
-/

set_option warningAsError true

namespace Files.Pipe2.Buffered
open Model
variable {n : Nat} {P : List Instr} {T A : SysT n} {m : RMap}

def kept (m : RMap) (b : Buf) : Buf := b.filter fun e => m.keepW e.1

structure Rel (m : RMap) (T A : SysT n) : Prop where
  state : m.absS T.toSC = m.projS A.toSC
  fifo : ∀ i, kept m (T.buf i) = A.buf i

theorem drain {g a : Store} (h : m.store g = m.store a) (b : Buf) :
    m.store (bufDrain g b) = m.store (bufDrain a (kept m b)) := by
  induction b generalizing g a with
  | nil => exact h
  | cons e b ih =>
    cases he : m.keepW e.1
    · simp only [kept, List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, bufDrain_cons]
      exact ih ((m.store_set_unkept he _ _ _).trans h)
    · simp only [kept, List.filter_cons, he, ↓reduceIte, bufDrain_cons]
      apply ih
      rw [m.store_set_kept he, m.store_set_kept he, h]

def localSC (T : SysT n) (i : Fin n) : Sys n :=
  { T.toSC with g := bufDrain T.g (T.buf i) }

theorem Rel.local_eq (h : Rel m T A) (i : Fin n) :
    m.absS (localSC T i) = m.projS (localSC A i) := by
  refine Sys.ext' ?_ (by have e := congrArg Sys.cpu h.state; exact e)
      (by have e := congrArg Sys.ctx h.state; exact e)
  change m.store (bufDrain T.g (T.buf i)) = m.store (bufDrain A.g (A.buf i))
  rw [← h.fifo]
  exact drain (congrArg Sys.g h.state) _

def push (c : Cpu) : Instr → Buf
  | .store r e => [(r.name, r.eval c, e.eval c)]
  | _ => []

def finish (T : SysT n) (i : Fin n) (s : Sys n) (d : Bool) (b : Buf) : SysT n :=
  { g := if d then s.g else T.g
    cpu := s.cpu
    ctx := s.ctx
    buf := upd T.buf i (if d then [] else T.buf i ++ b) }

theorem issue {i : Fin n} {ins : Instr} (hi : P[(T.cpu i).pc]? = some ins)
    (hp : ins.plain = true) (v : Nat) :
    stepT P T i v = finish T i (step P (localSC T i) i v) ins.drains (push (T.cpu i) ins) := by
  rw [step_plain (show P[((localSC T i).cpu i).pc]? = some ins from hi) hp]
  cases ins <;> simp [Instr.plain] at hp <;>
    simp [stepT, hi, finish, localSC, SysT.toSC, execT, execInstr, Instr.drains, push,
      bufRead_eq_bufDrain] <;> rfl

def flushAll (T : SysT n) (i : Fin n) : SysT n :=
  { T with g := bufDrain T.g (T.buf i), buf := upd T.buf i [] }

private theorem overwrite (b : Fin n → Buf) (i : Fin n) (t : Buf) :
    upd (upd b i t) i [] = upd b i [] := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem flushAll_reach (h : ReachT P (initT n) T) (i : Fin n) :
    ReachT P (initT n) (flushAll T i) := by
  generalize hb : T.buf i = b
  induction b generalizing T with
  | nil =>
    have e : flushAll T i = T := by simp [flushAll, hb, upd_buf_nil T i hb]
    rwa [e]
  | cons e b ih =>
    have hf := ih (ReachT.flush i h) (by simp [flushT, hb])
    simpa [flushAll, flushT, hb, bufDrain_cons, overwrite] using hf

theorem finish_idle (h : ReachT P (initT n) A) (i : Fin n) (d : Bool) :
    ReachT P (initT n) (finish A i (localSC A i) d []) := by
  cases d
  · simpa [finish, localSC, SysT.toSC, upd_self] using h
  · exact flushAll_reach h i

theorem finish_step (h : ReachT P (initT n) A) {i : Fin n} {ins : Instr}
    (hi : P[(A.cpu i).pc]? = some ins) (hp : ins.plain = true) (v : Nat)
    {d : Bool} (hd : ins.drains = d ∨ (d = true ∧ ins.isStore = false)) :
    ReachT P (initT n) (finish A i (step P (localSC A i) i v) d (push (A.cpu i) ins)) := by
  rcases hd with rfl | ⟨rfl, hs⟩
  · rw [← issue hi hp]
    exact ReachT.exec i v h
  · have hr := ReachT.exec i v (flushAll_reach h i)
    rw [step_plain (show P[((localSC A i).cpu i).pc]? = some ins from hi) hp]
    cases ins <;> simp [Instr.plain, Instr.isStore] at hp hs <;>
      simpa [stepT, flushAll, hi, finish, localSC, SysT.toSC, execT, execInstr, overwrite] using! hr

theorem Rel.finish_eq (h : Rel m T A) (i : Fin n) {s a : Sys n} (he : m.absS s = m.projS a)
    (d : Bool) (b : Buf) : Rel m (finish T i s d b) (finish A i a d (kept m b)) := by
  constructor
  · refine Sys.ext' ?_ (by have e := congrArg Sys.cpu he; exact e)
      (by have e := congrArg Sys.ctx he; exact e)
    cases d
    · have e := congrArg Sys.g h.state; exact e
    · have e := congrArg Sys.g he; exact e
  · intro j
    by_cases hj : j = i
    · subst j
      cases d <;> simp [finish, ← h.fifo, kept]
    · simp only [finish, upd_ne _ _ _ _ hj, h.fifo]

def allowed (m : RMap) : Instr → Bool
  | .fence => false
  | .store r _ => m.keepW r.name
  | _ => true

theorem hidden {ins : Instr} (h : ins.effectFree m = true) (c : Cpu) :
    kept m (push c ins) = [] := by
  cases ins <;> simp [Instr.effectFree, kept, push] at * <;> assumption

theorem same_push {ins : Instr} {c a : Cpu} (he : m.abs c = m.proj a)
    (hk : ins.readsKept m = true) (hw : allowed m ins = true) :
    kept m (push c ins) = push a ins := by
  cases ins <;> try rfl
  case store r e =>
    simp only [Instr.readsKept, Bool.and_eq_true] at hk
    change m.keepW r.name = true at hw
    have hr : r.eval c = r.eval a := by
      rw [← Ref.eval_kept (c' := m.abs c) rfl rfl hk.1, he]
      exact Ref.eval_kept (c := a) (c' := m.proj a) rfl rfl hk.1
    have hv : e.eval c = e.eval a := by
      rw [← Expr.eval_kept (c' := m.abs c) rfl rfl hk.2, he]
      exact Expr.eval_kept (c := a) (c' := m.proj a) rfl rfl hk.2
    simp [kept, push, hw, hr, hv]

theorem actions {ins j : Instr} {c a : Cpu} (he : m.abs c = m.proj a)
    (hm : matchOK m P c.pc ins = true) (hj : P[m.φ c.pc]? = some j)
    (hk : j.readsKept m = true) (hw : allowed m j = true) :
    ins.plain = true ∧ kept m (push c ins) = push a j ∧
    (j.drains = ins.drains ∨ ins.drains = true ∧ j.isStore = false) := by
  unfold matchOK at hm
  rw [hj] at hm
  simp only [Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · split at hm <;> try contradiction
    · exact ⟨rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, Or.inl rfl⟩
    · have eq := beq_iff_eq.1 ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hm).1).1
      subst j
      exact ⟨readsKept_plain hk, same_push he hk hw, Or.inl rfl⟩
  · have h := (Bool.and_eq_true _ _).mp hm
    refine ⟨effectFree_plain h.1, ?_⟩
    rw [hidden h.1]
    have hc := h.2
    cases j <;> simp [Instr.absSucc, allowed] at hc hw
    all_goals cases hd : ins.drains <;> simp [Instr.drains, Instr.isStore, push]

theorem exec_rel (hr : respects m prog = true) (hw : prog.all (allowed m) = true)
    (hs : simOK m P prog = true) (ha : ReachT prog (initT n) A) (h : Rel m T A)
    (i : Fin n) (v : Nat) : ∃ B, ReachT prog (initT n) B ∧ Rel m (stepT P T i v) B := by
  cases hi : P[(T.cpu i).pc]? with
  | none => exact ⟨A, ha, by simpa [stepT, hi] using h⟩
  | some ins =>
    have hi' : P[((localSC T i).cpu i).pc]? = some ins := hi
    have ho := (Call.simOK_iff ..).1 hs _ _ hi
    rcases Bool.or_eq_true _ _ |>.mp ho with ht | hm
    · have hf := (Bool.and_eq_true _ _).mp ht |>.1
      rw [issue hi (effectFree_plain hf)]
      have he := (stutter_sound m (v := v) hi' ht).trans (h.local_eq i)
      have hb := h.finish_eq i he ins.drains (push (T.cpu i) ins)
      rw [hidden hf] at hb
      exact ⟨_, finish_idle ha i _, hb⟩
    · cases hj : prog[m.φ (T.cpu i).pc]? with
      | none => simp [matchOK, hj] at hm
      | some j =>
        have hc : m.abs (T.cpu i) = m.proj (A.cpu i) := by
          have e := congrArg (fun s => s.cpu i) h.state
          exact e
        have hk := List.all_eq_true.1 hr j (List.mem_of_getElem? hj)
        obtain ⟨hp, hb, hd⟩ := actions hc hm hj hk (List.all_eq_true.1 hw j (List.mem_of_getElem? hj))
        have he := match_sound m (v := v) hi' hm
        rw [h.local_eq, ← projS_step m hr] at he
        have hf := h.finish_eq i he ins.drains (push (T.cpu i) ins)
        rw [hb] at hf
        rw [issue hi hp]
        have hpc : m.φ (T.cpu i).pc = (A.cpu i).pc := refines_pc m h.state i
        rw [hpc] at hj
        exact ⟨_, finish_step ha hj (readsKept_plain hk) v hd, hf⟩

theorem flush_rel (ha : ReachT prog (initT n) A) (h : Rel m T A) (i : Fin n) :
    ∃ B, ReachT prog (initT n) B ∧ Rel m (flushT T i) B := by
  have hg : m.store T.g = m.store A.g := congrArg Sys.g h.state
  have hc := congrArg Sys.cpu h.state
  have hx := congrArg Sys.ctx h.state
  cases hi : T.buf i with
  | nil => exact ⟨_, ha, by rwa [flushT_nil T i hi]⟩
  | cons e b =>
    cases hw : m.keepW e.1
    · refine ⟨_, ha, ?_, ?_⟩
      · rw [flushT, hi]
        exact Sys.ext' ((m.store_set_unkept hw _ _ _).trans hg) hc hx
      · intro j
        by_cases hj : j = i
        · subst j
          simp [flushT, hi, ← h.fifo, kept, hw]
        · simp [flushT, hi, hj, h.fifo]
    · have hb : A.buf i = e :: kept m b := by simp [← h.fifo, hi, kept, hw]
      refine ⟨_, ReachT.flush i ha, ?_, ?_⟩
      · rw [flushT, hi, flushT, hb]
        refine Sys.ext' ?_ hc hx
        change m.store (T.g.set e.1 e.2.1 e.2.2) = m.store (A.g.set e.1 e.2.1 e.2.2)
        rw [m.store_set_kept hw, m.store_set_kept hw, hg]
      · intro j
        by_cases hj : j = i
        · subst j
          simp [flushT, hi, hb]
        · simp [flushT, hi, hb, hj, h.fifo]

theorem Rel.view_eq (h : Rel m T A) : m.absS T.view = m.projS A.view := by
  have hc := congrArg Sys.cpu h.state
  have hx := congrArg Sys.ctx h.state
  refine Sys.ext' ?_ hc hx
  change m.store (drainAll T.g T.buf) = m.store (drainAll A.g A.buf)
  suffices ∀ (l : List (Fin n)) (g a : Store), m.store g = m.store a →
      m.store (l.foldl (fun g i => bufDrain g (T.buf i)) g) =
      m.store (l.foldl (fun g i => bufDrain g (A.buf i)) a) from
    this _ _ _ (congrArg Sys.g h.state)
  intro l
  induction l with
  | nil => exact fun _ _ he => he
  | cons i l ih =>
    intro g a he
    simp only [List.foldl_cons]
    apply ih
    rw [← h.fifo]
    exact drain he _

theorem refines (hr : respects m prog = true) (hw : prog.all (allowed m) = true)
    (hs : simOK m P prog = true) (hz : m.φ 0 = 0) (h : ReachT P (initT n) T) :
    ∃ A, ReachT prog (initT n) A ∧ Rel m T A := by
  induction h with
  | refl =>
    refine ⟨_, ReachT.refl, Sys.ext' rfl ?_ ?_, fun _ => rfl⟩
    · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, SysT.toSC, initT, hz]
    · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, SysT.toSC, initT, hz]
  | exec i v _ ih =>
    obtain ⟨_, ha, he⟩ := ih
    exact exec_rel hr hw hs ha he i v
  | flush i _ ih =>
    obtain ⟨_, ha, he⟩ := ih
    exact flush_rel ha he i

end Files.Pipe2.Buffered
