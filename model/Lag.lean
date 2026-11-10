-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.DRF

/-!
# model/Lag.lean

The third bridge from SC to x86-TSO (PLAN.md, "Memory model"), for a
program whose plain stores are read by other CPUs through
read-modify-writes: the thread state word, which its owner stores
plainly and a waker compare-and-swaps. `model/DRF.lean` does not cover
it, because the store and the exchange race by design: with the store
still in its CPU's buffer the exchange reads the old value and fails,
which no SC execution that puts the store first allows. The SC
execution that explains it puts the store at its flush. This module
proves that such an execution always exists.

## The theorem

`lag_tso`. Let `W` be a set of pcs, the *windows*, with every plain
store in it, closed under the successors of every instruction in it
that does not drain the store buffer, and holding no `switch` or
`ctxinit` (`Windows`, checked by `decide`); so a CPU with a store
pending is at a pc of `W`. Let `Stab s j`, a set of words depending on
the SC state, name what CPU `j` may plainly load before it next
drains, with (`Stable`):

* `load`: a plain load at a pc of `W` is of a word of `Stab`;
* `own`: across a non-draining instruction of its CPU at a pc of `W`
  the set does not grow, so it holds every word the CPU will load
  until it drains; `other`: across a step of another CPU it does not
  shrink;
* `apart`: no other CPU's store or read-modify-write is to a word of
  it.

Then for every TSO-reachable state `T`:

1. (`lag_tso`) there is an SC-reachable state `s` with `T`'s memory,
   memory itself and not the drained view, and `T`'s contexts, in
   which a CPU whose buffer is empty is as in `T`, and a CPU with
   stores pending is at the instruction of its oldest pending store,
   from where its own steps alone, on that memory, perform exactly
   the pending stores and bring it to its state in `T` (`Lagged`).
   So every SC theorem about memory alone holds of `T.g`.
2. (`lag_view`) `T.view`, with every buffer drained, is SC-reachable:
   the conclusion of `drf_tso`, so every SC theorem about pcs, locals
   and drained memory transfers as it does there.

Nothing is asked of stores: two CPUs may store plainly to one word,
and any CPU may exchange on a word another has pending. What is asked
is of plain loads inside a window. With none there (`Stable.none`:
the thread state machine, whose loads are all read-modify-writes)
the hypotheses are the `decide` on the program text alone. With loads
under a lock there (a queue's head while its lock is held) `Stab` is
the lock's words and `apart` is the lock's mutual exclusion.

## Why it holds

The SC state lags: a CPU with pending stores has not, in `s`, executed
the first of them. A step of a CPU with nothing pending is the same
step of `s`. A store, or a local instruction after one, leaves `s`
alone and extends the run that leads from the lagging CPU to its
state in `T` (`Run`); a load in it reads the buffer over memory, which
is what the run reads when it is replayed, memory with the run's own
stores (`bufRead_eq_bufDrain`). A flush is the SC store, after which
`s` advances to the next pending store. A read-modify-write first
replays the whole run, then acts. What can break a run is another
CPU's write to a word it loads; `apart` forbids it, since the run's
loads are in `Stab` at its first state (`load`, `own`) and stay there
while others step (`other`).

## What it does not cover

* A plain load, inside a window, of a word another CPU writes: the
  triangular race of Owens's theorem, which is the store-buffering
  litmus (model/TSO.lean, `SB`) and needs a `fence`.
* A `switch` with a store pending: the saved context would carry the
  buffer's owner away. scheduler/loop.lean's switches are outside
  this theorem until its stores before a switch are drained by one.
* One thread per CPU, and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model

variable {n : Nat}

/-! ## Instructions -/

/-- A local instruction: it neither writes memory, nor drains, nor
touches the context table. Its SC effect on memory is none. -/
def Instr.isLocal : Instr → Bool
  | .assign .. | .load .. | .choose .. | .br .. | .jmp .. | .label .. | .prim .. => true
  | _ => false

/-- The word a write names: a plain store's or a read-modify-write's. -/
def Instr.wref? : Instr → Option Ref
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r
  | _ => none

/-- The windows: every store is in `W`; `W` is closed under the
successors of its non-draining instructions; no context operation is
in it. -/
structure Windows (prog : List Instr) (W : Nat → Prop) : Prop where
  store : ∀ (pc : Nat) r e, prog[pc]? = some (Instr.store r e) → W pc
  closed : ∀ (pc : Nat) ins, prog[pc]? = some ins → W pc → ins.drains = false →
    ∀ pc' ∈ ins.nextPcs pc, W pc'
  noCtx : ∀ (pc : Nat) ins, prog[pc]? = some ins → W pc →
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p)

/-- The words a CPU may plainly load inside a window. -/
structure Stable {n : Nat} (prog : List Instr) (W : Nat → Prop)
    (Stab : Sys n → Fin n → String → Nat → Prop) : Prop where
  load : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) x r,
    prog[(s.cpu k).pc]? = some (Instr.load x r) → W (s.cpu k).pc →
    Stab s k r.name (r.eval (s.cpu k))
  own : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
    prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
    ∀ w x, Stab (step prog s k v) k w x → Stab s k w x
  other : ∀ s : Sys n, Reach prog (init n) s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
    ∀ w x, Stab s j w x → Stab (step prog s k v) j w x
  apart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu i).pc]? = some ins → ins.wref? = some r →
    ¬ Stab s j r.name (r.eval (s.cpu i))

/-! ## Local facts about one instruction -/

theorem Instr.isLocal_drains {ins : Instr} (h : ins.isLocal = true) : ins.drains = false := by
  cases ins <;> simp_all [Instr.isLocal, Instr.drains]

theorem Instr.isLocal_wref {ins : Instr} (h : ins.isLocal = true) : ins.wref? = none := by
  cases ins <;> simp_all [Instr.isLocal, Instr.wref?]

/-- A local instruction leaves memory alone. -/
theorem execInstr_local_g {ins : Instr} (h : ins.isLocal = true) (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v ins).1 = g := by
  cases ins <;> simp_all [Instr.isLocal, execInstr]

/-- The SC step of an instruction that is not a context operation. -/
theorem step_exec (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins)
    (hs : ∀ a b, ins ≠ Instr.switch a b) (hc : ∀ t p, ins ≠ Instr.ctxinit t p) :
    step prog s k v =
      { s with g := (execInstr s.g (s.cpu k) v ins).1,
               cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } := by
  unfold step
  rw [hins]
  cases ins with
  | switch a b => exact absurd rfl (hs a b)
  | ctxinit t p => exact absurd rfl (hc t p)
  | _ => rfl

theorem Instr.isLocal_noCtx {ins : Instr} (h : ins.isLocal = true) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  cases ins <;> simp_all [Instr.isLocal]

/-- Two memories that agree on the word a local instruction loads give
it the same result. -/
theorem execInstr_local_congr {ins : Instr} (h : ins.isLocal = true) (g g' : Store) (c : Cpu) (v : Nat)
    (hl : ∀ x r, ins = Instr.load x r → g r.name (r.eval c) = g' r.name (r.eval c)) :
    (execInstr g c v ins).2 = (execInstr g' c v ins).2 := by
  cases ins with
  | load x r => simp only [execInstr]; rw [hl x r rfl]
  | _ => first | rfl | simp [Instr.isLocal] at h

/-! ## Runs

`Run prog W g c b c'`: from the CPU state `c` on memory `g`, the CPU's
own instructions, all at pcs of `W` and none draining, perform exactly
the stores `b`, in order, and end at `c'`. The loads of the run read
`g` with the run's earlier stores applied. -/

inductive Run (prog : List Instr) (W : Nat → Prop) : Store → Cpu → Buf → Cpu → Prop
  | done (g : Store) (c : Cpu) : Run prog W g c [] c
  | loc {g : Store} {c c' : Cpu} {b : Buf} (v : Nat) (ins : Instr) :
      W c.pc → prog[c.pc]? = some ins → ins.isLocal = true →
      Run prog W g (execInstr g c v ins).2 b c' → Run prog W g c b c'
  | st {g : Store} {c c' : Cpu} {b : Buf} (r : Ref) (e : Expr) :
      W c.pc → prog[c.pc]? = some (Instr.store r e) →
      Run prog W (g.set r.name (r.eval c) (e.eval c)) { c with pc := c.pc + 1 } b c' →
      Run prog W g c ((r.name, r.eval c, e.eval c) :: b) c'

/-- A run that does anything ends at a pc of `W`. -/
theorem Run.end_W {prog : List Instr} {W : Nat → Prop} (hw : Windows prog W)
    {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog W g c b c') : c = c' ∨ W c'.pc := by
  induction h with
  | done g c => exact Or.inl rfl
  | @loc g c c' b v ins hW hins hl _ ih =>
    right
    rcases ih with e | e
    · rw [← e]
      have hmem : (execInstr g c v ins).2.pc ∈ ins.nextPcs c.pc := by
        cases ins with
        | br cnd t => simp only [execInstr, Instr.nextPcs]; by_cases h : cnd.eval c = true <;> simp [h]
        | _ => first | simp [execInstr, Instr.nextPcs] | simp [Instr.isLocal] at hl
      exact hw.closed _ ins hins hW (Instr.isLocal_drains hl) _ hmem
    · exact e
  | @st g c c' b r e hW hins _ ih =>
    right
    rcases ih with e' | e'
    · rw [← e']
      exact hw.closed _ _ hins hW rfl _ (by simp [Instr.nextPcs])
    · exact e'

/-- A run extended by one local instruction at its end. The load of the
instruction reads memory with the run's stores applied. -/
theorem Run.snoc_loc {prog : List Instr} {W : Nat → Prop}
    {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog W g c b c') (v : Nat) (ins : Instr)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some ins) (hl : ins.isLocal = true) :
    Run prog W g c b (execInstr (bufDrain g b) c' v ins).2 := by
  induction h with
  | done g c => exact Run.loc v ins hW hins hl (Run.done _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r e hW' hins' _ ih => rw [bufDrain_cons]; exact Run.st r e hW' hins' (ih hW hins)

/-- A run extended by one store at its end. -/
theorem Run.snoc_st {prog : List Instr} {W : Nat → Prop}
    {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog W g c b c') (r : Ref) (e : Expr)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some (Instr.store r e)) :
    Run prog W g c (b ++ [(r.name, r.eval c', e.eval c')]) { c' with pc := c'.pc + 1 } := by
  induction h with
  | done g c => exact Run.st r e hW hins (Run.done _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r' e' hW' hins' _ ih => exact Run.st r' e' hW' hins' (ih hW hins)

/-! ## A run against the system

A run from CPU `k`'s state in a reachable `s`, on `s`'s memory, is a
sequence of SC steps of `k`. -/

section sys
variable {prog : List Instr} {W : Nat → Prop} {Stab : Sys n → Fin n → String → Nat → Prop}

/-- The system after one local step of `k`. -/
theorem step_local (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hl : ins.isLocal = true) :
    step prog s k v = { s with cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } := by
  rw [step_exec prog s k v hins (Instr.isLocal_noCtx hl).1 (Instr.isLocal_noCtx hl).2,
    execInstr_local_g hl]

/-- The system after a store of `k`. -/
theorem step_store (s : Sys n) (k : Fin n) (v : Nat) {r : Ref} {e : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) :
    step prog s k v =
      { s with g := s.g.set r.name (r.eval (s.cpu k)) (e.eval (s.cpu k)),
               cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } } := by
  rw [step_exec prog s k v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
  rfl

/-- A run survives a change of memory outside its CPU's stable words:
its loads are of stable words (`load`, with `own` back to the run's
first state), and its stores are the same stores. -/
theorem Run.frame (hS : Stable prog W Stab) {g : Store} {c c' : Cpu} {b : Buf}
    (h : Run prog W g c b c') :
    ∀ (s : Sys n) (k : Fin n), Reach prog (init n) s → s.cpu k = c → s.g = g →
      ∀ g' : Store, (∀ w x, Stab s k w x → g w x = g' w x) → Run prog W g' c b c' := by
  induction h with
  | done g c => intro s k _ _ _ g' _; exact Run.done _ _
  | @loc g c c' b v ins hW hins hl _ ih =>
    intro s k hr hc hg g' hag
    subst hc; subst hg
    have hstep := step_local (prog := prog) s k v hins hl
    have hr' : Reach prog (init n) (step prog s k v) := Reach.next k v hr
    have hcong : (execInstr s.g (s.cpu k) v ins).2 = (execInstr g' (s.cpu k) v ins).2 :=
      execInstr_local_congr hl _ _ _ _ (fun x r hx => by
        subst hx
        exact hag _ _ (hS.load s hr k x r hins hW))
    refine Run.loc v ins hW hins hl ?_
    rw [← hcong]
    refine ih (step prog s k v) k hr' (by rw [hstep]; simp) (by rw [hstep]) g' (fun w x hst => ?_)
    exact hag w x (hS.own s hr k v ins hins hW (Instr.isLocal_drains hl) w x hst)
  | @st g c c' b r e hW hins _ ih =>
    intro s k hr hc hg g' hag
    subst hc; subst hg
    have hstep := step_store (prog := prog) s k 0 hins
    have hr' : Reach prog (init n) (step prog s k 0) := Reach.next k 0 hr
    refine Run.st r e hW hins ?_
    refine ih (step prog s k 0) k hr' (by rw [hstep]; simp) (by rw [hstep]) _ (fun w x hst => ?_)
    have := hag w x (hS.own s hr k 0 _ hins hW rfl w x hst)
    simp only [Store.set_def, this]

/-- A step of another CPU keeps a run: what it writes is no stable word
of the run's CPU. -/
theorem Run.other (hS : Stable prog W Stab) {s : Sys n} (hr : Reach prog (init n) s)
    {i j : Fin n} (hij : i ≠ j) (v : Nat) {b : Buf} {c' : Cpu}
    (h : Run prog W s.g (s.cpu j) b c') :
    Run prog W (step prog s i v).g (s.cpu j) b c' := by
  refine h.frame hS s j hr rfl rfl _ (fun w x hst => ?_)
  rcases hins : prog[(s.cpu i).pc]? with _ | ins
  · have : step prog s i v = s := by unfold step; rw [hins]
    rw [this]
  · have hap := hS.apart s hr i j hij ins
    cases ins with
    | switch a b => simp [step, hins]
    | ctxinit t p => simp [step, hins]
    | store r e =>
      have := hap r hins rfl
      rw [step_store s i v hins]
      simp only [Store.set_def]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩; exact this hst
    | fetchAdd y r e =>
      have := hap r hins rfl
      rw [step_exec prog s i v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      simp only [execInstr, Store.set_def]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩; exact this hst
    | cas y r a bb =>
      have := hap r hins rfl
      rw [step_exec prog s i v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      simp only [execInstr]
      split
      · simp only [Store.set_def]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl⟩; exact this hst
      · rfl
    | xchg y r e =>
      have := hap r hins rfl
      rw [step_exec prog s i v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      simp only [execInstr, Store.set_def]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩; exact this hst
    | _ =>
      rw [step_exec prog s i v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      rfl

/-- Replaying a run: CPU `i`'s own SC steps perform its stores and bring
it to the run's end; the other CPUs are where they were, and their
runs survive. -/
theorem Run.replay (hS : Stable prog W Stab) {g : Store} {c c' : Cpu} {b : Buf}
    (h : Run prog W g c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = bufDrain g b ∧ s'.cpu i = c' ∧
        (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧ s'.ctx = s.ctx ∧
        (∀ j, j ≠ i → ∀ bj cj, Run prog W s.g (s.cpu j) bj cj → Run prog W s'.g (s.cpu j) bj cj) := by
  induction h with
  | done g c =>
    intro s i hr hc hg
    exact ⟨s, hr, by rw [hg]; rfl, hc, fun _ _ => rfl, rfl, fun _ _ _ _ h => h⟩
  | @loc g c c' b v ins hW hins hl _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', hc', ho, hx, hrun⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', hg', hc', fun j hj => ?_, ?_, fun j hj bj cj hj' => ?_⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · rw [hx, hstep]
    · have h1 := hrun j hj bj cj
      rw [hstep] at h1
      simp only [upd_ne _ _ _ _ hj] at h1
      exact h1 hj'
  | @st g c c' b r e hW hins _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_store (prog := prog) s i 0 hins
    obtain ⟨s', hr', hg', hc', ho, hx, hrun⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', by rw [hg', bufDrain_cons], hc', fun j hj => ?_, ?_, fun j hj bj cj hj' => ?_⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · rw [hx, hstep]
    · have h0 := Run.other hS hr (Ne.symm hj) 0 hj'
      have h1 := hrun j hj bj cj
      have hcj : (step prog s i 0).cpu j = s.cpu j := by rw [hstep]; simp [upd_ne _ _ _ _ hj]
      rw [hcj] at h1
      exact h1 h0

/-! ## The lagging state -/

/-- CPU `j` of the SC state against CPU `j` of the TSO state: with
nothing pending they are the same; with stores pending the SC CPU is
at the oldest one's instruction, and a run from there, on memory,
performs the pending stores and ends at the TSO CPU. -/
def Lagged (prog : List Instr) (W : Nat → Prop) (g : Store) (c : Cpu) (b : Buf) (c' : Cpu) : Prop :=
  (b = [] ∧ c = c') ∨
  (b ≠ [] ∧ Run prog W g c b c' ∧ ∃ r e, prog[c.pc]? = some (Instr.store r e))

/-- Either way there is a run. -/
theorem Lagged.run {g : Store} {c c' : Cpu} {b : Buf} (h : Lagged prog W g c b c') :
    Run prog W g c b c' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h, -⟩
  · exact Run.done _ _
  · exact h

/-- After the oldest store has been made, the SC CPU advances over the
local instructions to the next pending store, or to the end. -/
theorem Run.advance {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog W g c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = g ∧ (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧
        s'.ctx = s.ctx ∧ Lagged prog W g (s'.cpu i) b c' := by
  induction h with
  | done g c =>
    intro s i hr hc hg
    exact ⟨s, hr, hg, fun _ _ => rfl, rfl, Or.inl ⟨rfl, hc⟩⟩
  | @loc g c c' b v ins hW hins hl _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', ho, hx, hlag⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', hg', fun j hj => ?_, by rw [hx, hstep], hlag⟩
    rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
  | @st g c c' b r e hW hins hrun _ =>
    intro s i hr hc hg
    refine ⟨s, hr, hg, fun _ _ => rfl, rfl, Or.inr ⟨by simp, ?_, r, e, by rw [hc]; exact hins⟩⟩
    rw [hc]
    exact Run.st r e hW hins hrun

/-- The simulation's invariant: `s` is the lagging SC state of `T`. -/
structure LagInv (prog : List Instr) (W : Nat → Prop) (T : SysT n) (s : Sys n) : Prop where
  reach : Reach prog (init n) s
  g : s.g = T.g
  ctx : s.ctx = T.ctx
  cpu : ∀ j, Lagged prog W T.g (s.cpu j) (T.buf j) (T.cpu j)

/-- Under TSO a local instruction reads the buffer over memory: memory
with the buffer drained. -/
theorem execT_local {ins : Instr} (h : ins.isLocal = true) (g : Store) (b : Buf) (c : Cpu) (v : Nat) :
    execT g b c v ins = (g, b, (execInstr (bufDrain g b) c v ins).2) := by
  cases ins with
  | load x r => simp only [execT, execInstr, bufRead_eq_bufDrain]
  | _ => first | rfl | simp [Instr.isLocal] at h

/-- Under TSO a draining instruction acts on memory with the buffer
drained, as the SC instruction does. -/
theorem execT_drain {ins : Instr} (h : ins.drains = true) (g : Store) (b : Buf) (c : Cpu) (v : Nat) :
    execT g b c v ins =
      ((execInstr (bufDrain g b) c v ins).1, [], (execInstr (bufDrain g b) c v ins).2) := by
  cases ins with
  | fetchAdd x r e => rfl
  | cas x r a bb => simp only [execT, execInstr]
  | xchg x r e => rfl
  | fence => rfl
  | _ => simp [Instr.drains] at h

/-- An instruction is a context operation, a store, local, or drains. -/
theorem Instr.kinds (ins : Instr) :
    (∃ a b, ins = Instr.switch a b) ∨ (∃ t p, ins = Instr.ctxinit t p) ∨
    (∃ r e, ins = Instr.store r e) ∨ ins.isLocal = true ∨ ins.drains = true := by
  cases ins <;> simp [Instr.isLocal, Instr.drains]

/-- The others' lag relations across a change of memory that keeps
their runs. -/
theorem Lagged.mono {g g' : Store} {c c' : Cpu} {b : Buf} (h : Lagged prog W g c b c')
    (hrun : Run prog W g c b c' → Run prog W g' c b c') : Lagged prog W g' c b c' := by
  rcases h with h | ⟨hb, hr, hst⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, hrun hr, hst⟩

/-- A flush is the SC store, and the advance after it. -/
theorem LagInv.flush (hS : Stable prog W Stab) {T : SysT n} {s : Sys n}
    (h : LagInv prog W T s) (i : Fin n) : ∃ s', LagInv prog W (flushT T i) s' := by
  rcases hb : T.buf i with _ | ⟨e, rest⟩
  · exact ⟨s, by rw [flushT_nil T i hb]; exact h⟩
  · have hT : flushT T i = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf i rest } := by
      simp [flushT, hb]
    rcases h.cpu i with ⟨hnil, -⟩ | ⟨-, hrun, r0, e0, hst⟩
    · rw [hb] at hnil; cases hnil
    · rw [hb] at hrun
      -- the run begins with the oldest store
      have hinv : ∃ r e', prog[(s.cpu i).pc]? = some (Instr.store r e') ∧ W (s.cpu i).pc ∧
          e = (r.name, r.eval (s.cpu i), e'.eval (s.cpu i)) ∧
          Run prog W (T.g.set r.name (r.eval (s.cpu i)) (e'.eval (s.cpu i)))
            { s.cpu i with pc := (s.cpu i).pc + 1 } rest (T.cpu i) := by
        cases hrun with
        | loc v ins hW hins hl _ => rw [hst] at hins; cases hins; simp [Instr.isLocal] at hl
        | st r e' hW hins hr => exact ⟨r, e', hins, hW, rfl, hr⟩
      obtain ⟨r, e', hins, hW, he, hrest⟩ := hinv
      have hstep := step_store (prog := prog) s i 0 hins
      have hr1 : Reach prog (init n) (step prog s i 0) := Reach.next i 0 h.reach
      have hg1 : (step prog s i 0).g = T.g.set e.1 e.2.1 e.2.2 := by
        rw [hstep, he, h.g]
      obtain ⟨s', hr', hg', ho, hx, hlag⟩ :=
        hrest.advance (step prog s i 0) i hr1 (by rw [hstep]; simp) (by rw [hg1, he])
      refine ⟨s', ⟨hr', ?_, ?_, fun j => ?_⟩⟩
      · rw [hT, hg', he]
      · rw [hT, hx, hstep]; exact h.ctx
      · rw [hT]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          rw [he]; exact hlag
        · simp only [upd_ne _ _ _ _ hj]
          have hcj : s'.cpu j = s.cpu j := by
            rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
          rw [hcj]
          refine (h.cpu j).mono (fun hrj => ?_)
          have := Run.other hS h.reach (Ne.symm hj) 0 (by rw [h.g]; exact hrj)
          rw [hg1] at this
          exact this

/-- A step of the TSO machine is matched: nothing, the same step, an
extension of the stepping CPU's run, or its replay and then the
step. -/
theorem LagInv.exec (hw : Windows prog W) (hS : Stable prog W Stab) {T : SysT n} {s : Sys n}
    (h : LagInv prog W T s) (i : Fin n) (v : Nat) : ∃ s', LagInv prog W (stepT prog T i v) s' := by
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · exact ⟨s, by have : stepT prog T i v = T := by unfold stepT; rw [hins]
                 rw [this]; exact h⟩
  · -- with stores pending the CPU is in a window
    have hWb : T.buf i ≠ [] → W (T.cpu i).pc := by
      intro hne
      rcases h.cpu i with ⟨hnil, -⟩ | ⟨-, hrun, r0, e0, hst⟩
      · exact absurd hnil hne
      · rcases hrun.end_W hw with e | e
        · rw [← e]; exact hw.store _ _ _ hst
        · exact e
    rcases ins.kinds with ⟨a, b, rfl⟩ | ⟨t, p, rfl⟩ | ⟨r, e, rfl⟩ | hl | hd
    · -- switch: nothing pending
      have hb : T.buf i = [] :=
        Classical.byContradiction fun hne => (hw.noCtx _ _ hins (hWb hne)).1 a b rfl
      have hc : s.cpu i = T.cpu i := by
        rcases h.cpu i with ⟨-, hc⟩ | ⟨hne, -⟩
        · exact hc
        · exact absurd hb hne
      have hins' : prog[(s.cpu i).pc]? = some (Instr.switch a b) := by rw [hc]; exact hins
      refine ⟨step prog s i v, ⟨Reach.next i v h.reach, ?_, ?_, fun j => ?_⟩⟩
      · simp only [step, stepT, hins, hins']; exact h.g
      · simp only [step, stepT, hins, hins', hc, h.ctx]
      · simp only [step, stepT, hins, hins']
        by_cases hj : j = i
        · subst hj
          simp only [upd_same, hb, hc, h.ctx]
          exact Or.inl ⟨rfl, rfl⟩
        · simp only [upd_ne _ _ _ _ hj]
          exact h.cpu j
    · -- ctxinit: nothing pending
      have hb : T.buf i = [] :=
        Classical.byContradiction fun hne => (hw.noCtx _ _ hins (hWb hne)).2 t p rfl
      have hc : s.cpu i = T.cpu i := by
        rcases h.cpu i with ⟨-, hc⟩ | ⟨hne, -⟩
        · exact hc
        · exact absurd hb hne
      have hins' : prog[(s.cpu i).pc]? = some (Instr.ctxinit t p) := by rw [hc]; exact hins
      refine ⟨step prog s i v, ⟨Reach.next i v h.reach, ?_, ?_, fun j => ?_⟩⟩
      · simp only [step, stepT, hins, hins']; exact h.g
      · simp only [step, stepT, hins, hins', hc, h.ctx]
      · simp only [step, stepT, hins, hins']
        by_cases hj : j = i
        · subst hj
          simp only [upd_same, hb, hc]
          exact Or.inl ⟨rfl, rfl⟩
        · simp only [upd_ne _ _ _ _ hj]
          exact h.cpu j
    · -- a store: the SC state stays, the run grows
      have hT : stepT prog T i v =
          { T with buf := upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))]),
                   cpu := upd T.cpu i { T.cpu i with pc := (T.cpu i).pc + 1 } } := by
        simp [stepT, hins, execT]
      have hWi : W (T.cpu i).pc := hw.store _ _ _ hins
      refine ⟨s, ⟨h.reach, by rw [hT]; exact h.g, by rw [hT]; exact h.ctx, fun j => ?_⟩⟩
      rw [hT]
      by_cases hj : j = i
      · subst hj
        simp only [upd_same]
        rcases h.cpu j with ⟨hnil, hc⟩ | ⟨hne, hrun, hst⟩
        · refine Or.inr ⟨by simp, ?_, r, e, by rw [hc]; exact hins⟩
          rw [hnil, hc]
          exact Run.st r e hWi hins (Run.done _ _)
        · exact Or.inr ⟨by simp, hrun.snoc_st r e hWi hins, hst⟩
      · simp only [upd_ne _ _ _ _ hj]
        exact h.cpu j
    · -- a local instruction
      have hT : stepT prog T i v =
          { T with cpu := upd T.cpu i (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 } := by
        have hnc := Instr.isLocal_noCtx hl
        have : stepT prog T i v =
            { T with g := (execT T.g (T.buf i) (T.cpu i) v ins).1,
                     buf := upd T.buf i (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
                     cpu := upd T.cpu i (execT T.g (T.buf i) (T.cpu i) v ins).2.2 } := by
          unfold stepT
          rw [hins]
          cases ins with
          | switch a b => exact absurd rfl (hnc.1 a b)
          | ctxinit t p => exact absurd rfl (hnc.2 t p)
          | _ => rfl
        rw [this, execT_local hl]
        simp [upd_self]
      rcases h.cpu i with ⟨hnil, hc⟩ | ⟨hne, hrun, hst⟩
      · -- nothing pending: the same SC step
        have hins' : prog[(s.cpu i).pc]? = some ins := by rw [hc]; exact hins
        have hstep := step_local (prog := prog) s i v hins' hl
        refine ⟨step prog s i v, ⟨Reach.next i v h.reach, ?_, ?_, fun j => ?_⟩⟩
        · rw [hT, hstep]; exact h.g
        · rw [hT, hstep]; exact h.ctx
        · rw [hT, hstep]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same, hnil, bufDrain_nil, hc, h.g]
            exact Or.inl ⟨rfl, rfl⟩
          · simp only [upd_ne _ _ _ _ hj]
            exact h.cpu j
      · -- stores pending: the run grows
        refine ⟨s, ⟨h.reach, by rw [hT]; exact h.g, by rw [hT]; exact h.ctx, fun j => ?_⟩⟩
        rw [hT]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          exact Or.inr ⟨hne, hrun.snoc_loc v ins (hWb hne) hins hl, hst⟩
        · simp only [upd_ne _ _ _ _ hj]
          exact h.cpu j
    · -- a draining instruction: replay, then the step
      have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
        cases ins <;> simp [Instr.drains] at hd <;> exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      have hT : stepT prog T i v =
          { T with g := (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).1,
                   buf := upd T.buf i [],
                   cpu := upd T.cpu i (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 } := by
        have : stepT prog T i v =
            { T with g := (execT T.g (T.buf i) (T.cpu i) v ins).1,
                     buf := upd T.buf i (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
                     cpu := upd T.cpu i (execT T.g (T.buf i) (T.cpu i) v ins).2.2 } := by
          unfold stepT
          rw [hins]
          cases ins with
          | switch a b => exact absurd rfl (hnc.1 a b)
          | ctxinit t p => exact absurd rfl (hnc.2 t p)
          | _ => rfl
        rw [this, execT_drain hd]
      obtain ⟨s1, hr1, hg1, hc1, ho1, hx1, hrun1⟩ :=
        (h.cpu i).run.replay hS s i h.reach rfl h.g
      have hins1 : prog[(s1.cpu i).pc]? = some ins := by rw [hc1]; exact hins
      have hstep := step_exec prog s1 i v hins1 hnc.1 hnc.2
      refine ⟨step prog s1 i v, ⟨Reach.next i v hr1, ?_, ?_, fun j => ?_⟩⟩
      · rw [hT, hstep, hg1, hc1]
      · rw [hT, hstep, hx1]; exact h.ctx
      · rw [hT]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          refine Or.inl ⟨rfl, ?_⟩
          rw [hstep]; simp only [upd_same]; rw [hg1, hc1]
        · simp only [upd_ne _ _ _ _ hj]
          have hcj : (step prog s1 i v).cpu j = s.cpu j := by
            rw [hstep]; simp only [upd_ne _ _ _ _ hj]; exact ho1 j hj
          rw [hcj]
          refine (h.cpu j).mono (fun hrj => ?_)
          have h1 := hrun1 j hj _ _ (by rw [h.g]; exact hrj)
          have h2 := Run.other hS hr1 (Ne.symm hj) v (by rw [ho1 j hj]; exact h1)
          rw [ho1 j hj] at h2
          have hgT : (step prog s1 i v).g = (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).1 := by
            rw [hstep, hg1, hc1]
          rw [hgT] at h2
          exact h2

end sys

/-! ## The theorems -/

section thm
variable {prog : List Instr} {W : Nat → Prop} {Stab : Sys n → Fin n → String → Nat → Prop}

/-- Every TSO-reachable state has a lagging SC state: SC-reachable, with
the same memory and contexts, each CPU as in `T` or, with stores
pending, at its oldest pending store with a run to its state in `T`. -/
theorem lag_tso (hw : Windows prog W) (hS : Stable prog W Stab) {T : SysT n}
    (h : ReachT prog (initT n) T) : ∃ s : Sys n, LagInv prog W T s := by
  induction h with
  | refl => exact ⟨init n, ⟨Reach.refl, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩⟩
  | exec i v _ ih => obtain ⟨s, hs⟩ := ih; exact hs.exec hw hS i v
  | flush i _ ih => obtain ⟨s, hs⟩ := ih; exact hs.flush hS i

/-- A CPU with a store pending is at a pc of a window. -/
theorem LagInv.window (hw : Windows prog W) {T : SysT n} {s : Sys n} (h : LagInv prog W T s)
    (j : Fin n) (hne : T.buf j ≠ []) : W (T.cpu j).pc := by
  rcases h.cpu j with ⟨hnil, -⟩ | ⟨-, hrun, r0, e0, hst⟩
  · exact absurd hnil hne
  · rcases hrun.end_W hw with e | e
    · rw [← e]; exact hw.store _ _ _ hst
    · exact e

/-- Outside the windows a CPU's buffer is empty. -/
theorem lag_tso_empty (hw : Windows prog W) (hS : Stable prog W Stab) {T : SysT n}
    (h : ReachT prog (initT n) T) (j : Fin n) (hj : ¬ W (T.cpu j).pc) : T.buf j = [] := by
  obtain ⟨s, hs⟩ := lag_tso hw hS h
  exact Classical.byContradiction fun hne => hj (hs.window hw j hne)

/-- Memory under TSO is the memory of an SC-reachable state. -/
theorem lag_tso_mem (hw : Windows prog W) (hS : Stable prog W Stab) {T : SysT n}
    (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.g ∧ s.ctx = T.ctx ∧
      ∀ j, T.buf j = [] → s.cpu j = T.cpu j := by
  obtain ⟨s, hs⟩ := lag_tso hw hS h
  refine ⟨s, hs.reach, hs.g, hs.ctx, fun j hb => ?_⟩
  rcases hs.cpu j with ⟨-, hc⟩ | ⟨hne, -⟩
  · exact hc
  · exact absurd hb hne

/-- Catching up the CPUs of a list, one after another: each replays its
run, and the runs of those still to come survive. -/
theorem catch_up (hS : Stable prog W Stab) (T : SysT n) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (s : Sys n), Reach prog (init n) s → s.ctx = T.ctx →
      (∀ j ∈ l, Run prog W s.g (s.cpu j) (T.buf j) (T.cpu j)) → (∀ j, j ∉ l → s.cpu j = T.cpu j) →
      ∃ s' : Sys n, Reach prog (init n) s' ∧
        s'.g = l.foldl (fun g j => bufDrain g (T.buf j)) s.g ∧ s'.ctx = T.ctx ∧
        ∀ j, s'.cpu j = T.cpu j := by
  intro l
  induction l with
  | nil =>
    intro _ s hr hx _ hc
    exact ⟨s, hr, rfl, hx, fun j => hc j (by simp)⟩
  | cons a t ih =>
    intro hnd s hr hx hrun hc
    rw [List.nodup_cons] at hnd
    obtain ⟨s1, hr1, hg1, hc1, ho1, hx1, hrun1⟩ :=
      (hrun a (List.mem_cons_self ..)).replay hS s a hr rfl rfl
    obtain ⟨s', hr', hg', hx', hc'⟩ := ih hnd.2 s1 hr1 (by rw [hx1, hx])
      (fun j hj => by
        have hja : j ≠ a := fun e => hnd.1 (e ▸ hj)
        rw [ho1 j hja]
        exact hrun1 j hja _ _ (hrun j (List.mem_cons_of_mem _ hj)))
      (fun j hj => by
        by_cases hja : j = a
        · rw [hja]; exact hc1
        · rw [ho1 j hja]
          exact hc j (fun hm => by
            rcases List.mem_cons.1 hm with e | e
            · exact hja e
            · exact hj e))
    exact ⟨s', hr', by rw [hg', hg1]; rfl, hx', hc'⟩

/-- The drained view of a TSO-reachable state is SC-reachable: the
conclusion of `drf_tso`, for a program whose plain stores other CPUs
read by read-modify-writes. -/
theorem lag_view (hw : Windows prog W) (hS : Stable prog W Stab) {T : SysT n}
    (h : ReachT prog (initT n) T) : Reach prog (init n) T.view := by
  obtain ⟨s, hs⟩ := lag_tso hw hS h
  obtain ⟨s', hr', hg', hx', hc'⟩ := catch_up hS T (List.finRange n) (List.nodup_finRange n) s
    hs.reach hs.ctx (fun j _ => by rw [hs.g]; exact (hs.cpu j).run)
    (fun j hj => absurd (List.mem_finRange j) hj)
  have : s' = T.view := by
    cases s' with
    | mk g cpu ctx =>
      simp only [SysT.view, Sys.mk.injEq]
      exact ⟨by rw [← hs.g]; exact hg', funext hc', hx'⟩
  rw [← this]; exact hr'

/-- An SC invariant holds of the drained view. -/
theorem lag_view_transfer (hw : Windows prog W) (hS : Stable prog W Stab) {P : Sys n → Prop}
    (hP : ∀ s, Reach prog (init n) s → P s) {T : SysT n} (h : ReachT prog (initT n) T) :
    P T.view := hP _ (lag_view hw hS h)

end thm

/-! ## Checking the hypotheses

A module states `W` as a Boolean function and proves `Windows` by
`decide` on `windowsCheck`. With no plain load at a pc of `W`
(`noLoadCheck`) the stable sets are empty and `Stable` is free. -/

/-- The windows, as a computation over the program's instructions. -/
def windowsCheck (prog : List Instr) (W : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins =>
      (match ins with | .store .. => W pc | _ => true) &&
      (!W pc || ins.drains || (ins.nextPcs pc).all W) &&
      (!W pc || (match ins with | .switch .. => false | .ctxinit .. => false | _ => true))

theorem Windows.of_check {prog : List Instr} {W : Nat → Bool}
    (h : windowsCheck prog W = true) : Windows prog (fun pc => W pc = true) := by
  have key : ∀ (pc : Nat) ins, prog[pc]? = some ins →
      ((match ins with | .store .. => W pc | _ => true) &&
      (!W pc || ins.drains || (ins.nextPcs pc).all W) &&
      (!W pc || (match ins with | .switch .. => false | .ctxinit .. => false | _ => true))) = true := by
    intro pc ins hins
    have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h pc (List.mem_range.2 hlt)
    simpa [hins] using this
  refine ⟨fun pc r e hins => ?_, fun pc ins hins hW hdr => ?_, fun pc ins hins hW => ?_⟩
  · have := key pc _ hins
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  · have := key pc ins hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.1.2 with (h1 | h1) | h1
    · simp [hW] at h1
    · simp [hdr] at h1
    · exact List.all_eq_true.1 h1
  · have := key pc ins hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with h1 | h1
    · simp [hW] at h1
    · constructor
      · intro a b he; subst he; simp at h1
      · intro t p he; subst he; simp at h1

/-- No plain load at a pc of `W`. -/
def noLoadCheck (prog : List Instr) (W : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | some (.load ..) => !W pc
    | _ => true

/-- With no plain load in a window nothing need be stable. -/
theorem Stable.none {prog : List Instr} {W : Nat → Bool} (h : noLoadCheck prog W = true) :
    Stable (n := n) prog (fun pc => W pc = true) (fun _ _ _ _ => False) where
  load := by
    intro s _ k x r hins hW
    have hlt : (s.cpu k).pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h _ (List.mem_range.2 hlt)
    simp [hins, hW] at this
  own := fun _ _ _ _ _ _ _ _ _ _ h => h
  other := fun _ _ _ _ _ _ _ _ h => h
  apart := fun _ _ _ _ _ _ _ _ _ h => h

/-- The drained view is SC-reachable for a program with no plain load
in a window: the thread state machine's case. -/
theorem lag_view_noload {prog : List Instr} {W : Nat → Bool}
    (hw : windowsCheck prog W = true) (hl : noLoadCheck prog W = true) {T : SysT n}
    (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view (Windows.of_check hw) (Stable.none hl) h

/-! ## For clients: what a step keeps

A stable set under a lock is usually keyed by a local (the queue's
index); `own` then needs the local kept across the instructions of
the window, which is a fact of the program text. -/

/-- The local an instruction assigns. -/
def Instr.def? : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

/-- A step keeps every local its instruction does not assign. -/
theorem step_keeps_local (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hs : ∀ a b, ins ≠ Instr.switch a b)
    {y : String} (hy : ins.def? ≠ some y) :
    ((step prog s k v).cpu k).l y = (s.cpu k).l y := by
  unfold step
  rw [hins]
  cases ins with
  | switch a b => exact absurd rfl (hs a b)
  | assign x e =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | load x r =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | fetchAdd x r e =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | cas x r a b =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | xchg x r e =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | choose x b =>
    have : y ≠ x := fun h => hy (by rw [h]; rfl)
    simp [execInstr, upd_apply, this]
  | _ => simp [execInstr]

/-- A written word is an accessed word. -/
theorem Instr.wref_ref {ins : Instr} {r : Ref} (h : ins.wref? = some r) : ins.ref? = some r := by
  cases ins <;> simp_all [Instr.wref?, Instr.ref?]

/-- A write that does not drain is a plain store. -/
theorem Instr.wref_plain {ins : Instr} {r : Ref} (h : ins.wref? = some r)
    (hd : ins.drains = false) : ∃ e, ins = Instr.store r e := by
  cases ins <;> simp_all [Instr.wref?, Instr.drains]

/-- A step changes memory only at the word its instruction writes. -/
theorem step_g_frame (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) {w : String} {x : Nat}
    (hw : ∀ r, ins.wref? = some r → ¬ (w = r.name ∧ x = r.eval (s.cpu k))) :
    (step prog s k v).g w x = s.g w x := by
  unfold step
  rw [hins]
  cases ins with
  | store r e =>
    have := hw r rfl
    simp [execInstr, this]
  | fetchAdd y r e =>
    have := hw r rfl
    simp [execInstr, this]
  | cas y r a b =>
    have := hw r rfl
    simp only [execInstr]
    split <;> simp [this]
  | xchg y r e =>
    have := hw r rfl
    simp [execInstr, this]
  | _ => simp [execInstr]

/-! ## The race the theorem is for

CPU 0 makes `x` 1 by an exchange and stores 0 to it plainly; CPU 1
compare-and-swaps `x` from 0 to 2. Under TSO the swap can fail with
the store still in CPU 0's buffer (`stale_reaches`), which no SC
execution with the store first allows and the discipline of
model/DRF.lean excludes (`not_drf`: the swap is an access to the
stored word outside any section that excludes the store). The drained
state is SC-reachable all the same (`stale_view`): by the swap first. -/
namespace Race

def x : Ref := Ref.scalar "x"

def test : Stmt :=
  .ite (.eq .cpu (.lit 0))
    (.seq (.xchg "_" x (.lit 1)) (.store x (.lit 0)))
    (.cas "old" x (.lit 0) (.lit 2))

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [ .br (.eq .cpu (.lit 0)) 4,          -- 0
      .xchg "_" x (.lit 1),               -- 1
      .store x (.lit 0),                  -- 2
      .jmp 5,                             -- 3
      .cas "old" x (.lit 0) (.lit 2) ] := by  -- 4
  decide

/-- The window: the store and what follows it. -/
def W (pc : Nat) : Bool := decide (pc = 2 ∨ pc = 3 ∨ 5 ≤ pc)

theorem windows : windowsCheck prog W = true := by decide
theorem noLoad : noLoadCheck prog W = true := by decide

/-- Branch, exchange, store (buffered); branch, swap (fails: memory
still holds 1). -/
def stale : SysT 2 :=
  stepT prog (stepT prog (stepT prog (stepT prog (stepT prog (initT 2) 0 0) 0 0) 0 0) 1 0) 1 0

theorem stale_reach : ReachT prog (initT 2) stale :=
  ReachT.exec 1 0 (ReachT.exec 1 0 (ReachT.exec 0 0 (ReachT.exec 0 0 (ReachT.exec 0 0 ReachT.refl))))

/-- The swap failed, having read 1, with the store of 0 still pending. -/
theorem stale_reaches : (stale.cpu 1).l "old" = 1 ∧ stale.buf 0 = [("x", 0, 0)] ∧ stale.g "x" 0 = 1 := by
  decide

/-- The drained state, `x` 0 and the swap failed, is SC-reachable. -/
theorem stale_view : Reach prog (init 2) stale.view := lag_view_noload windows noLoad stale_reach

/-- No lock's discipline holds of the program with `x` protected: the
swap at pc 4 and the store at pc 2 would both be in the section, and
the section could not be left between them. With `x` unprotected the
store is a plain store to an unprotected word. Either way
`disciplineCheck` fails for the natural choices; for every `H`, with
`x` protected it demands pc 2 and pc 4 in `H`, which two CPUs occupy
at once in `stale`'s execution. -/
theorem not_drf (H : Nat → Bool) (h : disciplineCheck prog H (fun w => w == "x") = true) :
    H 2 = true ∧ H 4 = true := by
  have h2 := List.all_eq_true.1 h 2 (by decide)
  have h4 := List.all_eq_true.1 h 4 (by decide)
  rw [prog_eq] at h2 h4
  simp [Instr.ref?, x, Instr.drains, Instr.nextPcs] at h2 h4
  exact ⟨h2.1, h4⟩

end Race

/-- info: 'Model.lag_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lag_tso

/-- info: 'Model.lag_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lag_view

/-- info: 'Model.Race.stale_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Race.stale_view

end Model
