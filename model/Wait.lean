-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.DRF
import model.Lag

/-!
# model/Wait.lean

The bridge from SC to x86-TSO (PLAN.md, "Memory model") for a word
whose reader waits out one named stale value: the link of an
exchange push,

    next[t] = PENDING;  prev = xchg(head[d], t);  next[t] = prev;

which a drainer loads plainly and spins on while it reads PENDING.
Neither earlier theorem covers it. `model/DRF.lean` wants every plain
access under a lock. `model/Lag.lean` lets a CPU with stores pending
lag behind them in the SC state, and replays its loads later, so the
words it loads must not change meanwhile (`Stable`); the drainer
stores a thread's state and then loads the next thread's link, which
its pusher may still be about to write. The drained view is then not
SC-reachable at all: the drainer can hold PENDING in a local after
the pusher's later compare-and-swap has seen the state the drainer's
buffered store replaces, and no interleaving orders those three.

What saves the protocol is that the stale value is thrown away: a
reader that read PENDING goes round its spin and loads again, and
nothing else of it has moved. So a reader that has read only PENDING
*has not read*. This module proves that this is all the difference
there is.

## The theorem

`wait_view`. For every TSO-reachable state `T` there is an
SC-reachable state `s` whose memory is `T`'s with every buffer
drained, whose contexts are `T`'s, and in which each CPU is `T`'s or
is related to it by `Sp`, the module's spin relation: the SC CPU at
the load, `T`'s CPU somewhere in the spin with the stale value, or
the SC CPU one jump ahead of it out of the spin. `wait_tso` is the
simulation's invariant, for what a client needs of the buffers
themselves.

It is `lag_tso` with three additions, each with its hypotheses:

1. A stale read is no read (`Spin`). `Site` names the loads that
   wait, `P` the value they wait out. A load at a site that reads `P`
   leaves the SC state where it was and puts the two CPUs in `Sp`;
   the module shows (`Spin.step`, by cases on a handful of pcs) that
   from a pair in `Sp` the TSO CPU's next instruction is local and
   leads to a pair in `Sp`, to the SC CPU itself, or is a load of the
   same word that the SC CPU makes too once it reads anything but
   `P`. In exchange `Stable.load` asks less: a load inside a window
   is of a stable word, *or* is at a site and the word holds `P`.
   A word joins the stable set when its writer has written it
   (`Stable.other` lets the set grow under others' steps).

2. Windows are sets of CPU states, not of pcs (`Shape`): `W c` may
   say what a local holds, so that a load which is stable only on
   some paths (the cross-call's count, before any mailbox has been
   counted) is asked for on those paths alone. `Win` and `winCheck`
   are the form with one local that is zero, checked by `decide`.

3. A store its readers wait out may be made early (`Tolerant`). A
   store at a pc of `Tol` is executed with the buffer empty
   (`Shape.entry`) over a word that holds `P` (`pend`), and no CPU
   but its own reads the word except at a site. The SC state makes
   it at once, ahead of memory: the word reads `P` in `T`'s memory
   until the flush, so a reader there is a stale reader (1), and the
   storing CPU is not lagging, so its own later loads are in step
   (the cross-call's read of the count after its last link). `Late`
   is the module's account of such a word while its store is
   pending; it is kept by every step but a load of the word by
   another CPU, which is the one step the simulation never takes.
   What `Late` says is the module's to choose, and is where "no
   reader has got past this link" is carried (`WInv.late`).

With `Tol` empty, no site and `W` a set of pcs this is `lag_tso`
again, for a program without `switch`.

## Why it holds

As in model/Lag.lean, the SC state lags: a CPU with lagging stores
pending has not executed the oldest of them, and a `Run` leads from
there to where it is. Here a run ends at `m`, and `T`'s CPU is `m`
or in `Sp` with it: the stale loads are not in the run, so a run's
loads are all of stable words and survive what others write
(`Run.frame`). An early store is not in the run either: it is the
head of the buffer (`ah`), already in SC memory, and `T`'s memory
holds `P` under it (`WInv.ahT`). Memory agrees elsewhere
(`WInv.mem`). Flushing an early store changes `T` alone; flushing a
lagging one is the SC store; a read-modify-write replays the run
first.

## What it does not cover

* `switch` and `ctxinit` anywhere in the program (`Shape.noCtx`).
  Neither client has one; model/Lag.lean's treatment would carry.
* A store both read early by a remote read-modify-write and waited
  out by a remote load: a store is early or lagging, not both.
* One thread per CPU, and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model
namespace Wait

variable {n : Nat}

/-! ## One instruction -/

theorem exec_pc_mem (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ ins.nextPcs c.pc := by
  cases ins with
  | br cnd t => simp only [execInstr, Instr.nextPcs]; by_cases h : cnd.eval c = true <;> simp [h]
  | _ => simp [execInstr, Instr.nextPcs]

/-- An instruction keeps its CPU's index. -/
theorem exec_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.id = c.id := by
  cases ins <;> simp [execInstr]

/-- An instruction keeps every local it does not assign. -/
theorem exec_keeps (g : Store) (c : Cpu) (v : Nat) {ins : Instr} {y : String}
    (hy : ins.def? ≠ some y) : (execInstr g c v ins).2.l y = c.l y := by
  cases ins with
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

/-- What an instruction does to its CPU depends on memory only at the
word it names. -/
theorem exec_cpu_congr (ins : Instr) (g g' : Store) (c : Cpu) (v : Nat)
    (h : ∀ r, ins.ref? = some r → g r.name (r.eval c) = g' r.name (r.eval c)) :
    (execInstr g c v ins).2 = (execInstr g' c v ins).2 := by
  cases ins with
  | load x r => simp only [execInstr]; rw [h r rfl]
  | fetchAdd x r e => simp only [execInstr]; rw [h r rfl]
  | cas x r a b => simp only [execInstr]; rw [h r rfl]
  | xchg x r e => simp only [execInstr]; rw [h r rfl]
  | _ => rfl

/-- An instruction changes memory only at the word it writes. -/
theorem exec_g_frame (ins : Instr) (g : Store) (c : Cpu) (v : Nat) {w : String} {x : Nat}
    (h : ∀ r, ins.wref? = some r → ¬ (w = r.name ∧ x = r.eval c)) :
    (execInstr g c v ins).1 w x = g w x := by
  cases ins with
  | store r e => have := h r rfl; simp [execInstr, this]
  | fetchAdd y r e => have := h r rfl; simp [execInstr, this]
  | cas y r a b =>
    have := h r rfl
    simp only [execInstr]
    split <;> simp [this]
  | xchg y r e => have := h r rfl; simp [execInstr, this]
  | _ => simp [execInstr]

/-- Memory after an instruction, at a word, depends on memory before
at that word and at the word the instruction names. -/
theorem exec_g_congr (ins : Instr) (g g' : Store) (c : Cpu) (v : Nat) {w : String} {x : Nat}
    (hw : g w x = g' w x)
    (h : ∀ r, ins.ref? = some r → g r.name (r.eval c) = g' r.name (r.eval c)) :
    (execInstr g c v ins).1 w x = (execInstr g' c v ins).1 w x := by
  cases ins with
  | store r e => simp only [execInstr, Store.set_def]; rw [hw]
  | fetchAdd y r e => simp only [execInstr, Store.set_def]; rw [hw, h r rfl]
  | cas y r a b =>
    simp only [execInstr]
    rw [h r rfl]
    split
    · simp only [Store.set_def]; rw [hw]
    · exact hw
  | xchg y r e => simp only [execInstr, Store.set_def]; rw [hw]
  | _ => exact hw

/-- A draining instruction names the word it writes, if any. -/
theorem drains_ref {ins : Instr} (h : ins.drains = true) : ins.ref? = ins.wref? := by
  cases ins <;> simp_all [Instr.drains, Instr.ref?, Instr.wref?]

theorem bufDrain_append (g : Store) (a b : Buf) :
    bufDrain g (a ++ b) = bufDrain (bufDrain g a) b := by
  simp [bufDrain, List.foldl_append]

/-- The TSO step of an instruction that is not a context operation. -/
theorem stepT_exec (prog : List Instr) (T : SysT n) (i : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(T.cpu i).pc]? = some ins)
    (hs : ∀ a b, ins ≠ Instr.switch a b) (hc : ∀ t p, ins ≠ Instr.ctxinit t p) :
    stepT prog T i v =
      { T with g := (execT T.g (T.buf i) (T.cpu i) v ins).1,
               buf := upd T.buf i (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
               cpu := upd T.cpu i (execT T.g (T.buf i) (T.cpu i) v ins).2.2 } := by
  unfold stepT
  rw [hins]
  cases ins with
  | switch a b => exact absurd rfl (hs a b)
  | ctxinit t p => exact absurd rfl (hc t p)
  | _ => rfl

/-! ## The hypotheses -/

/-- The SC CPU against the TSO CPU: the same, or in the spin. -/
def Rel (Sp : Cpu → Cpu → Prop) (c c' : Cpu) : Prop := c = c' ∨ Sp c c'

/-- The program's shape: no context operation; every lagging store is
in a window; a window is closed under its non-draining instructions;
an early store is entered only from a draining instruction. -/
structure Shape (prog : List Instr) (Tol : Nat → Prop) (W : Cpu → Prop) : Prop where
  noCtx : ∀ (pc : Nat) ins, prog[pc]? = some ins →
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p)
  store : ∀ (c : Cpu) r e, prog[c.pc]? = some (Instr.store r e) → ¬ Tol c.pc → W c
  closed : ∀ (c : Cpu) ins (g : Store) (v : Nat), prog[c.pc]? = some ins → W c →
    ins.drains = false → W (execInstr g c v ins).2
  entry : ∀ (pc : Nat) ins, prog[pc]? = some ins → ins.drains = false →
    ∀ pc' ∈ ins.nextPcs pc, ¬ Tol pc'

/-- The spin: a load at a site that reads `P` puts the reader in `Sp`
with itself before the load; from a pair in `Sp` the TSO side's next
instruction is local, and either leaves the pair in `Rel`, or is a
load of the word the SC side is about to load, which the SC side
makes too when it does not read `P`. -/
structure Spin (prog : List Instr) (P : Nat) (Site : Nat → Prop) (Sp : Cpu → Cpu → Prop) :
    Prop where
  stale : ∀ (c : Cpu) x r, prog[c.pc]? = some (Instr.load x r) → Site c.pc →
    Sp c { c with pc := c.pc + 1, l := upd c.l x P }
  step : ∀ (c c' : Cpu) ins' (g : Store) (v : Nat), Sp c c' → prog[c'.pc]? = some ins' →
    ins'.isLocal = true ∧
    (Rel Sp c (execInstr g c' v ins').2 ∨
     ∃ x r x' r', prog[c.pc]? = some (Instr.load x r) ∧ ins' = Instr.load x' r' ∧
       r'.name = r.name ∧ r'.eval c' = r.eval c ∧ g r.name (r.eval c) ≠ P ∧
       Rel Sp (execInstr g c v (Instr.load x r)).2 (execInstr g c' v ins').2)

/-- The words a CPU may plainly load inside a window: model/Lag.lean's
`Stable`, but a load at a site may instead be of a word that holds
`P`. -/
structure Stable {n : Nat} (prog : List Instr) (P : Nat) (Site : Nat → Prop) (W : Cpu → Prop)
    (Stab : Sys n → Fin n → String → Nat → Prop) : Prop where
  load : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) x r,
    prog[(s.cpu k).pc]? = some (Instr.load x r) → W (s.cpu k) →
    Stab s k r.name (r.eval (s.cpu k)) ∨
      (Site (s.cpu k).pc ∧ s.g r.name (r.eval (s.cpu k)) = P)
  own : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
    prog[(s.cpu k).pc]? = some ins → W (s.cpu k) → ins.drains = false →
    ∀ w x, Stab (step prog s k v) k w x → Stab s k w x
  other : ∀ s : Sys n, Reach prog (init n) s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
    ∀ w x, Stab s j w x → Stab (step prog s k v) j w x
  apart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu i).pc]? = some ins → ins.wref? = some r →
    ¬ Stab s j r.name (r.eval (s.cpu i))

/-- The early stores. `Late s i w x`: CPU `i`'s store to `w[x]` may
be pending, made in `s` and not yet in memory. -/
structure Tolerant {n : Nat} (prog : List Instr) (P : Nat) (Site Tol : Nat → Prop)
    (Stab Late : Sys n → Fin n → String → Nat → Prop) : Prop where
  /-- An early store overwrites `P`. -/
  pend : ∀ s : Sys n, Reach prog (init n) s → ∀ (i : Fin n) r e,
    prog[(s.cpu i).pc]? = some (Instr.store r e) → Tol (s.cpu i).pc →
    s.g r.name (r.eval (s.cpu i)) = P
  /-- It makes its word late. -/
  enter : ∀ s : Sys n, Reach prog (init n) s → ∀ (i : Fin n) r e,
    prog[(s.cpu i).pc]? = some (Instr.store r e) → Tol (s.cpu i).pc →
    ∀ v, Late (step prog s i v) i r.name (r.eval (s.cpu i))
  /-- A late word stays late across its CPU's local instructions. -/
  own : ∀ s : Sys n, Reach prog (init n) s → ∀ (i : Fin n) (v : Nat) ins,
    prog[(s.cpu i).pc]? = some ins → ins.isLocal = true →
    ∀ w x, Late s i w x → Late (step prog s i v) i w x
  /-- And across another CPU's step, unless that step loads it. -/
  other : ∀ s : Sys n, Reach prog (init n) s → ∀ (i j : Fin n) (v : Nat), j ≠ i →
    ∀ w x, Late s i w x →
    (∀ y r, prog[(s.cpu j).pc]? = some (Instr.load y r) →
      ¬ (r.name = w ∧ r.eval (s.cpu j) = x)) →
    Late (step prog s j v) i w x
  /-- No other CPU writes a late word. -/
  apart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu j).pc]? = some ins → ins.wref? = some r →
    ¬ Late s i r.name (r.eval (s.cpu j))
  /-- Another CPU loads it only at a site. -/
  site : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ y r,
    prog[(s.cpu j).pc]? = some (Instr.load y r) →
    Late s i r.name (r.eval (s.cpu j)) → Site (s.cpu j).pc
  /-- A late word is in no other CPU's stable set. -/
  stab : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ w x,
    Late s i w x → ¬ Stab s j w x

/-- No early store: nothing is late. -/
theorem Tolerant.none {prog : List Instr} {P : Nat} {Site Tol : Nat → Prop}
    {Stab : Sys n → Fin n → String → Nat → Prop} (hT : ∀ pc, ¬ Tol pc) :
    Tolerant (n := n) prog P Site Tol Stab (fun _ _ _ _ => False) where
  pend := fun _ _ _ _ _ _ h => (hT _ h).elim
  enter := fun _ _ _ _ _ _ h => (hT _ h).elim
  own := fun _ _ _ _ _ _ _ _ _ h => h
  other := fun _ _ _ _ _ _ _ _ h _ => h
  apart := fun _ _ _ _ _ _ _ _ _ h => h
  site := fun _ _ _ _ _ _ _ _ h => h.elim
  stab := fun _ _ _ _ _ _ _ h => h.elim

/-! ## Runs

`Run g c b c'`: from the CPU state `c` on memory `g`, the CPU's own
instructions, all in windows and none draining, perform exactly the
lagging stores `b`, in order, and end at `c'`. A load of the run reads
`g` with the run's earlier stores applied, and at a site does not
read `P`: a stale load is never part of a run. -/

inductive Run (prog : List Instr) (P : Nat) (Site Tol : Nat → Prop) (W : Cpu → Prop) :
    Store → Cpu → Buf → Cpu → Prop
  | done (g : Store) (c : Cpu) : Run prog P Site Tol W g c [] c
  | loc {g : Store} {c c' : Cpu} {b : Buf} (v : Nat) (ins : Instr) :
      W c → prog[c.pc]? = some ins → ins.isLocal = true →
      (∀ x r, ins = Instr.load x r → Site c.pc → g r.name (r.eval c) ≠ P) →
      Run prog P Site Tol W g (execInstr g c v ins).2 b c' → Run prog P Site Tol W g c b c'
  | st {g : Store} {c c' : Cpu} {b : Buf} (r : Ref) (e : Expr) :
      W c → ¬ Tol c.pc → prog[c.pc]? = some (Instr.store r e) →
      Run prog P Site Tol W (g.set r.name (r.eval c) (e.eval c)) { c with pc := c.pc + 1 } b c' →
      Run prog P Site Tol W g c ((r.name, r.eval c, e.eval c) :: b) c'

section run
variable {prog : List Instr} {P : Nat} {Site Tol : Nat → Prop} {W : Cpu → Prop}
  {Sp : Cpu → Cpu → Prop} {Stab Late : Sys n → Fin n → String → Nat → Prop}

/-- A run that does anything ends in a window. -/
theorem Run.end_W (hw : Shape prog Tol W) {g : Store} {c c' : Cpu} {b : Buf}
    (h : Run prog P Site Tol W g c b c') : c = c' ∨ W c' := by
  induction h with
  | done g c => exact Or.inl rfl
  | @loc g c c' b v ins hW hins hl _ _ ih =>
    right
    rcases ih with e | e
    · rw [← e]; exact hw.closed c ins g v hins hW (Instr.isLocal_drains hl)
    · exact e
  | @st g c c' b r e hW _ hins _ ih =>
    right
    rcases ih with e' | e'
    · rw [← e']; exact hw.closed c _ g 0 hins hW rfl
    · exact e'

/-- A run that does anything starts in a window. -/
theorem Run.start_W {g : Store} {c c' : Cpu} {b : Buf}
    (h : Run prog P Site Tol W g c b c') : b ≠ [] → W c := by
  cases h with
  | done => exact fun hb => absurd rfl hb
  | loc v ins hW _ _ _ _ => exact fun _ => hW
  | st r e hW _ _ _ => exact fun _ => hW

/-- A run extended by one local instruction at its end. -/
theorem Run.snoc_loc {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog P Site Tol W g c b c')
    (v : Nat) (ins : Instr) (hW : W c') (hins : prog[c'.pc]? = some ins) (hl : ins.isLocal = true)
    (hnp : ∀ x r, ins = Instr.load x r → Site c'.pc → bufDrain g b r.name (r.eval c') ≠ P) :
    Run prog P Site Tol W g c b (execInstr (bufDrain g b) c' v ins).2 := by
  induction h with
  | done g c => exact Run.loc v ins hW hins hl hnp (Run.done _ _)
  | loc v' ins' hW' hins' hl' hnp' _ ih => exact Run.loc v' ins' hW' hins' hl' hnp' (ih hW hins hnp)
  | st r e hW' ht' hins' _ ih =>
    rw [bufDrain_cons]
    exact Run.st r e hW' ht' hins' (ih hW hins (by rw [bufDrain_cons] at hnp; exact hnp))

/-- A run extended by one lagging store at its end. -/
theorem Run.snoc_st {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog P Site Tol W g c b c')
    (r : Ref) (e : Expr) (hW : W c') (ht : ¬ Tol c'.pc)
    (hins : prog[c'.pc]? = some (Instr.store r e)) :
    Run prog P Site Tol W g c (b ++ [(r.name, r.eval c', e.eval c')])
      { c' with pc := c'.pc + 1 } := by
  induction h with
  | done g c => exact Run.st r e hW ht hins (Run.done _ _)
  | loc v' ins' hW' hins' hl' hnp' _ ih => exact Run.loc v' ins' hW' hins' hl' hnp' (ih hW ht hins)
  | st r' e' hW' ht' hins' _ ih => exact Run.st r' e' hW' ht' hins' (ih hW ht hins)

/-- A run survives a change of memory outside its CPU's stable words. -/
theorem Run.frame (hS : Stable prog P Site W Stab) {g : Store} {c c' : Cpu} {b : Buf}
    (h : Run prog P Site Tol W g c b c') :
    ∀ (s : Sys n) (k : Fin n), Reach prog (init n) s → s.cpu k = c → s.g = g →
      ∀ g' : Store, (∀ w x, Stab s k w x → g w x = g' w x) →
        Run prog P Site Tol W g' c b c' := by
  induction h with
  | done g c => intro s k _ _ _ g' _; exact Run.done _ _
  | @loc g c c' b v ins hW hins hl hnp _ ih =>
    intro s k hr hc hg g' hag
    subst hc; subst hg
    have hstep := step_local (prog := prog) s k v hins hl
    have hr' : Reach prog (init n) (step prog s k v) := Reach.next k v hr
    have hval : ∀ x r, ins = Instr.load x r →
        s.g r.name (r.eval (s.cpu k)) = g' r.name (r.eval (s.cpu k)) := by
      intro x r hx
      subst hx
      rcases hS.load s hr k x r hins hW with hst | ⟨hsite, hP⟩
      · exact hag _ _ hst
      · exact absurd hP (hnp x r rfl hsite)
    have hcong : (execInstr s.g (s.cpu k) v ins).2 = (execInstr g' (s.cpu k) v ins).2 :=
      execInstr_local_congr hl _ _ _ _ hval
    refine Run.loc v ins hW hins hl (fun x r hx hsite => ?_) ?_
    · rw [← hval x r hx]; exact hnp x r hx hsite
    · rw [← hcong]
      refine ih (step prog s k v) k hr' (by rw [hstep]; simp) (by rw [hstep]) g' (fun w x hst => ?_)
      exact hag w x (hS.own s hr k v ins hins hW (Instr.isLocal_drains hl) w x hst)
  | @st g c c' b r e hW ht hins _ ih =>
    intro s k hr hc hg g' hag
    subst hc; subst hg
    have hstep := step_store (prog := prog) s k 0 hins
    have hr' : Reach prog (init n) (step prog s k 0) := Reach.next k 0 hr
    refine Run.st r e hW ht hins ?_
    refine ih (step prog s k 0) k hr' (by rw [hstep]; simp) (by rw [hstep]) _ (fun w x hst => ?_)
    have := hag w x (hS.own s hr k 0 _ hins hW rfl w x hst)
    simp only [Store.set_def, this]

/-- A step of another CPU keeps a run. -/
theorem Run.other (hS : Stable prog P Site W Stab) {s : Sys n} (hr : Reach prog (init n) s)
    {i j : Fin n} (hij : i ≠ j) (v : Nat) {b : Buf} {c' : Cpu}
    (h : Run prog P Site Tol W s.g (s.cpu j) b c') :
    Run prog P Site Tol W (step prog s i v).g (s.cpu j) b c' := by
  refine h.frame hS s j hr rfl rfl _ (fun w x hst => ?_)
  rcases hins : prog[(s.cpu i).pc]? with _ | ins
  · have : step prog s i v = s := by unfold step; rw [hins]
    rw [this]
  · refine (step_g_frame prog s i v hins (fun r hwr hh => ?_)).symm
    have := hS.apart s hr i j hij ins r hins hwr
    rw [← hh.1, ← hh.2] at this
    exact this hst

/-- Replaying a run: CPU `i`'s own SC steps perform its stores and
bring it to the run's end. The others are where they were and their
runs survive; what is late for them stays late, and no store of the
run is to it. -/
theorem Run.replay (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late)
    {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog P Site Tol W g c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = bufDrain g b ∧ s'.cpu i = c' ∧
        (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧ s'.ctx = s.ctx ∧
        (∀ j, j ≠ i → ∀ bj cj, Run prog P Site Tol W s.g (s.cpu j) bj cj →
          Run prog P Site Tol W s'.g (s.cpu j) bj cj) ∧
        (∀ j, j ≠ i → ∀ w x, Late s j w x →
          Late s' j w x ∧ ∀ e ∈ b, ¬ (e.1 = w ∧ e.2.1 = x)) := by
  induction h with
  | done g c =>
    intro s i hr hc hg
    exact ⟨s, hr, by rw [hg]; rfl, hc, fun _ _ => rfl, rfl, fun _ _ _ _ h => h,
      fun _ _ _ _ h => ⟨h, fun _ he => by simp at he⟩⟩
  | @loc g c c' b v ins hW hins hl hnp _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', hc', ho, hx, hrun, hlate⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', hg', hc', fun j hj => ?_, ?_, fun j hj bj cj hj' => ?_, fun j hj w x hl' => ?_⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · rw [hx, hstep]
    · have h1 := hrun j hj bj cj
      rw [hstep] at h1
      simp only [upd_ne _ _ _ _ hj] at h1
      exact h1 hj'
    · refine hlate j hj w x (hL.other s hr j i v (Ne.symm hj) w x hl' (fun y r hld hh => ?_))
      rw [hins] at hld
      have hx' : ins = Instr.load y r := Option.some.inj hld
      rcases hS.load s hr i y r (by rw [hins, hx']) hW with hst | ⟨hsite, hP⟩
      · rw [hh.1, hh.2] at hst
        exact hL.stab s hr j i hj w x hl' hst
      · exact hnp y r hx' hsite hP
  | @st g c c' b r e hW ht hins _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_store (prog := prog) s i 0 hins
    obtain ⟨s', hr', hg', hc', ho, hx, hrun, hlate⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', by rw [hg', bufDrain_cons], hc', fun j hj => ?_, ?_,
      fun j hj bj cj hj' => ?_, fun j hj w x hl' => ?_⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · rw [hx, hstep]
    · have h0 := Run.other hS hr (Ne.symm hj) 0 hj'
      have h1 := hrun j hj bj cj
      have hcj : (step prog s i 0).cpu j = s.cpu j := by rw [hstep]; simp [upd_ne _ _ _ _ hj]
      rw [hcj] at h1
      exact h1 h0
    · have hoff : ¬ (r.name = w ∧ r.eval (s.cpu i) = x) := fun hh => by
        have := hL.apart s hr j i hj _ r hins rfl
        rw [hh.1, hh.2] at this
        exact this hl'
      have h1 := hlate j hj w x (hL.other s hr j i 0 (Ne.symm hj) w x hl' (fun y r' hld _ => by
        rw [hins] at hld; cases hld))
      refine ⟨h1.1, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hoff
      · exact h1.2 e' he'

/-- After the oldest lagging store has been made, the SC CPU advances
over the local instructions to the next one, or to the run's end. -/
theorem Run.advance (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late)
    {g : Store} {c c' : Cpu} {b : Buf} (h : Run prog P Site Tol W g c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = g ∧ (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧
        s'.ctx = s.ctx ∧ (∀ j, j ≠ i → ∀ w x, Late s j w x → Late s' j w x) ∧
        ((b = [] ∧ s'.cpu i = c') ∨
         (b ≠ [] ∧ Run prog P Site Tol W g (s'.cpu i) b c' ∧
           ∃ r e, prog[(s'.cpu i).pc]? = some (Instr.store r e))) := by
  induction h with
  | done g c =>
    intro s i hr hc hg
    exact ⟨s, hr, hg, fun _ _ => rfl, rfl, fun _ _ _ _ h => h, Or.inl ⟨rfl, hc⟩⟩
  | @loc g c c' b v ins hW hins hl hnp _ ih =>
    intro s i hr hc hg
    subst hc; subst hg
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', ho, hx, hlate, hlag⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep])
    refine ⟨s', hr', hg', fun j hj => ?_, by rw [hx, hstep], fun j hj w x hl' => ?_, hlag⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · refine hlate j hj w x (hL.other s hr j i v (Ne.symm hj) w x hl' (fun y r hld hh => ?_))
      rw [hins] at hld
      have hx' : ins = Instr.load y r := Option.some.inj hld
      rcases hS.load s hr i y r (by rw [hins, hx']) hW with hst | ⟨hsite, hP⟩
      · rw [hh.1, hh.2] at hst
        exact hL.stab s hr j i hj w x hl' hst
      · exact hnp y r hx' hsite hP
  | @st g c c' b r e hW ht hins hrun _ =>
    intro s i hr hc hg
    refine ⟨s, hr, hg, fun _ _ => rfl, rfl, fun _ _ _ _ h => h,
      Or.inr ⟨by simp, ?_, r, e, by rw [hc]; exact hins⟩⟩
    rw [hc]
    exact Run.st r e hW ht hins hrun

/-! ## The lagging state -/

/-- CPU `j` of the SC state against CPU `j` of the TSO state, `b` its
lagging stores: with none the SC CPU is at `m`; with some it is at
the oldest one's instruction, and a run from there, on SC memory,
performs them and ends at `m`. The TSO CPU is `m`, or in the spin
with it. -/
def Lagged (prog : List Instr) (P : Nat) (Site Tol : Nat → Prop) (W : Cpu → Prop)
    (Sp : Cpu → Cpu → Prop) (g : Store) (c : Cpu) (b : Buf) (c' : Cpu) : Prop :=
  ∃ m, Rel Sp m c' ∧
    ((b = [] ∧ c = m) ∨
     (b ≠ [] ∧ Run prog P Site Tol W g c b m ∧ ∃ r e, prog[c.pc]? = some (Instr.store r e)))

/-- Either way there is a run to `m`. -/
theorem lag_run {g : Store} {c m : Cpu} {b : Buf}
    (h : (b = [] ∧ c = m) ∨
      (b ≠ [] ∧ Run prog P Site Tol W g c b m ∧ ∃ r e, prog[c.pc]? = some (Instr.store r e))) :
    Run prog P Site Tol W g c b m := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h, -⟩
  · exact Run.done _ _
  · exact h

/-- The others' lag relations across a change of memory that keeps
their runs. -/
theorem Lagged.mono {g g' : Store} {c c' : Cpu} {b : Buf}
    (h : Lagged prog P Site Tol W Sp g c b c')
    (hrun : ∀ m, Run prog P Site Tol W g c b m → Run prog P Site Tol W g' c b m) :
    Lagged prog P Site Tol W Sp g' c b c' := by
  obtain ⟨m, hrel, h | ⟨hb, hr, hst⟩⟩ := h
  · exact ⟨m, hrel, Or.inl h⟩
  · exact ⟨m, hrel, Or.inr ⟨hb, hrun m hr, hst⟩⟩

/-- The simulation's invariant. `ah j` is CPU `j`'s early store, the
head of its buffer if there is one; `lag j` is the rest. -/
structure WInv (prog : List Instr) (P : Nat) (Site Tol : Nat → Prop) (W : Cpu → Prop)
    (Sp : Cpu → Cpu → Prop) (Late : Sys n → Fin n → String → Nat → Prop)
    (T : SysT n) (s : Sys n) (ah : Fin n → Option (String × Nat × Nat)) (lag : Fin n → Buf) :
    Prop where
  reach : Reach prog (init n) s
  ctx : s.ctx = T.ctx
  buf : ∀ j, T.buf j = (ah j).toList ++ lag j
  /-- An early store is in SC memory. -/
  ahS : ∀ j e, ah j = some e → s.g e.1 e.2.1 = e.2.2
  /-- And `T`'s memory still holds `P` under it. -/
  ahT : ∀ j e, ah j = some e → T.g e.1 e.2.1 = P
  /-- Elsewhere the two memories agree. -/
  mem : ∀ w x, (∀ j e, ah j = some e → ¬ (e.1 = w ∧ e.2.1 = x)) → s.g w x = T.g w x
  late : ∀ j e, ah j = some e → Late s j e.1 e.2.1
  disj : ∀ i j e e', ah i = some e → ah j = some e' → e.1 = e'.1 → e.2.1 = e'.2.1 → i = j
  cpu : ∀ j, Lagged prog P Site Tol W Sp s.g (s.cpu j) (lag j) (T.cpu j)
  /-- A CPU with a store pending is not at an early store. -/
  tol : ∀ j, T.buf j ≠ [] → ¬ Tol (T.cpu j).pc

section inv
variable {T : SysT n} {s : Sys n} {ah : Fin n → Option (String × Nat × Nat)} {lag : Fin n → Buf}

/-- What CPU `i` reads under TSO at a word no other CPU has early is
what its run reads. -/
theorem WInv.read_off (h : WInv prog P Site Tol W Sp Late T s ah lag) (i : Fin n) {w : String}
    {x : Nat} (hoff : ∀ j, j ≠ i → ∀ e, ah j = some e → ¬ (e.1 = w ∧ e.2.1 = x)) :
    bufDrain T.g (T.buf i) w x = bufDrain s.g (lag i) w x := by
  rw [h.buf i, bufDrain_append]
  apply bufDrain_agree
  rcases hah : ah i with _ | e
  · simp only [Option.toList, bufDrain_nil]
    exact (h.mem w x (fun j e he => by
      by_cases hj : j = i
      · rw [hj, hah] at he; cases he
      · exact hoff j hj e he)).symm
  · simp only [Option.toList, bufDrain_cons, bufDrain_nil, Store.set_def]
    by_cases he : w = e.1 ∧ x = e.2.1
    · simp only [he, and_self, ite_true]
      exact (h.ahS i e hah).symm
    · simp only [he, ite_false]
      exact (h.mem w x (fun j e' he' hh => by
        by_cases hj : j = i
        · rw [hj, hah] at he'; cases he'
          exact he ⟨hh.1.symm, hh.2.symm⟩
        · exact hoff j hj e' he' hh)).symm

/-- And at a word another CPU has early, with no lagging store of its
own there, it reads `P`. -/
theorem WInv.read_on (h : WInv prog P Site Tol W Sp Late T s ah lag) (i : Fin n) {j : Fin n}
    (hj : j ≠ i) {e : String × Nat × Nat} (he : ah j = some e)
    (hlag : ∀ e' ∈ lag i, ¬ (e'.1 = e.1 ∧ e'.2.1 = e.2.1)) :
    bufDrain T.g (T.buf i) e.1 e.2.1 = P := by
  rw [bufDrain_at, h.ahT j e he]
  intro e' he'
  rw [h.buf i] at he'
  rcases List.mem_append.1 he' with h1 | h1
  · rcases hah : ah i with _ | e0
    · rw [hah] at h1; simp at h1
    · rw [hah] at h1
      simp only [Option.toList, List.mem_singleton] at h1
      subst h1
      intro hh
      exact hj (h.disj j i e e' he hah hh.1.symm hh.2.symm)
  · exact hlag e' h1

/-- A flush: of the early store, which the SC state has made already,
or of the oldest lagging one, which is the SC store, and the advance
after it. -/
theorem WInv.flush (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late)
    (h : WInv prog P Site Tol W Sp Late T s ah lag) (i : Fin n) :
    ∃ s' ah' lag', WInv prog P Site Tol W Sp Late (flushT T i) s' ah' lag' := by
  rcases hb : T.buf i with _ | ⟨e, rest⟩
  · exact ⟨s, ah, lag, by rw [flushT_nil T i hb]; exact h⟩
  · have hT : flushT T i = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf i rest } := by
      simp [flushT, hb]
    have hbi := h.buf i
    rw [hb] at hbi
    rcases hah : ah i with _ | e0
    · -- the oldest lagging store
      rw [hah] at hbi
      simp only [Option.toList, List.nil_append] at hbi
      obtain ⟨m, hrel, hlg⟩ := h.cpu i
      rw [← hbi] at hlg
      rcases hlg with ⟨hnil, -⟩ | ⟨-, hrun, r0, e0, hst⟩
      · cases hnil
      · have hinv : ∃ r e', prog[(s.cpu i).pc]? = some (Instr.store r e') ∧
            e = (r.name, r.eval (s.cpu i), e'.eval (s.cpu i)) ∧
            Run prog P Site Tol W (s.g.set r.name (r.eval (s.cpu i)) (e'.eval (s.cpu i)))
              { s.cpu i with pc := (s.cpu i).pc + 1 } rest m := by
          cases hrun with
          | loc v ins hW hins hl _ _ => rw [hst] at hins; cases hins; simp [Instr.isLocal] at hl
          | st r e' hW _ hins hr => exact ⟨r, e', hins, rfl, hr⟩
        obtain ⟨r, e', hins, he, hrest⟩ := hinv
        have hstep := step_store (prog := prog) s i 0 hins
        have hr1 : Reach prog (init n) (step prog s i 0) := Reach.next i 0 h.reach
        have hg1 : (step prog s i 0).g = s.g.set e.1 e.2.1 e.2.2 := by rw [hstep, he]
        obtain ⟨s', hr', hg', ho, hx, hlate, hlag⟩ :=
          hrest.advance hS hL (step prog s i 0) i hr1 (by rw [hstep]; simp) (by rw [hstep])
        -- the flushed word is nobody's early word
        have hoff : ∀ j e1, ah j = some e1 → ¬ (e1.1 = e.1 ∧ e1.2.1 = e.2.1) := by
          intro j e1 he1 hh
          have hj : j ≠ i := fun hji => by rw [hji, hah] at he1; cases he1
          have := hL.apart s h.reach j i hj _ r hins rfl
          rw [he] at hh
          simp only at hh
          rw [← hh.1, ← hh.2] at this
          exact this (h.late j e1 he1)
        have hg'' : s'.g = s.g.set e.1 e.2.1 e.2.2 := by rw [hg', he]
        refine ⟨s', ah, upd lag i rest, ⟨hr', ?_, ?_, ?_, ?_, ?_, ?_, h.disj, ?_, ?_⟩⟩
        · rw [hT, hx, hstep]; exact h.ctx
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj; simp [upd_same, hah]
          · simp only [upd_ne _ _ _ _ hj]; exact h.buf j
        · intro j e1 he1
          have := hoff j e1 he1
          rw [hg'']
          simp only [Store.set_def, this, ite_false]
          exact h.ahS j e1 he1
        · intro j e1 he1
          have := hoff j e1 he1
          rw [hT]
          simp only [Store.set_def, this, ite_false]
          exact h.ahT j e1 he1
        · intro w x hwx
          rw [hT, hg'']
          simp only [Store.set_def]
          rw [h.mem w x hwx]
        · intro j e1 he1
          have hj : j ≠ i := fun hji => by rw [hji, hah] at he1; cases he1
          refine hlate j hj _ _ (hL.other s h.reach j i 0 (Ne.symm hj) _ _ (h.late j e1 he1)
            (fun y r' hld _ => by rw [hins] at hld; cases hld))
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same]
            refine ⟨m, hrel, ?_⟩
            rw [hg'', he]
            exact hlag
          · simp only [upd_ne _ _ _ _ hj]
            have hcj : s'.cpu j = s.cpu j := by
              rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
            rw [hcj, hg'', ← hg1]
            exact (h.cpu j).mono (fun mj hrj => Run.other hS h.reach (Ne.symm hj) 0 hrj)
        · intro j hne
          rw [hT] at hne ⊢
          by_cases hj : j = i
          · subst hj; exact h.tol j (by rw [hb]; simp)
          · simp only [upd_ne _ _ _ _ hj] at hne; exact h.tol j hne
    · -- the early store: SC made it when it was executed
      rw [hah] at hbi
      simp only [Option.toList, List.singleton_append, List.cons.injEq] at hbi
      obtain ⟨he, hrest⟩ := hbi
      subst he
      refine ⟨s, upd ah i none, lag, ⟨h.reach, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hT]; exact h.ctx
      · intro j
        rw [hT]
        by_cases hj : j = i
        · subst hj; simp [upd_same, hrest]
        · simp only [upd_ne _ _ _ _ hj]; exact h.buf j
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1; exact h.ahS j e1 he1
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1
          have : ¬ (e1.1 = e.1 ∧ e1.2.1 = e.2.1) := fun hh =>
            hj (h.disj j i e1 e he1 hah hh.1 hh.2)
          rw [hT]
          simp only [Store.set_def, this, ite_false]
          exact h.ahT j e1 he1
      · intro w x hwx
        rw [hT]
        simp only [Store.set_def]
        by_cases hh : w = e.1 ∧ x = e.2.1
        · simp only [hh, and_self, ite_true]
          exact h.ahS i e hah
        · simp only [hh, ite_false]
          refine h.mem w x (fun j e1 he1 hh1 => ?_)
          by_cases hj : j = i
          · rw [hj, hah] at he1; cases he1
            exact hh ⟨hh1.1.symm, hh1.2.symm⟩
          · exact hwx j e1 (by simp only [upd_ne _ _ _ _ hj]; exact he1) hh1
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1; exact h.late j e1 he1
      · intro j1 j2 e1 e2 h1 h2
        by_cases hj1 : j1 = i
        · subst hj1; simp at h1
        · by_cases hj2 : j2 = i
          · subst hj2; simp at h2
          · simp only [upd_ne _ _ _ _ hj1] at h1
            simp only [upd_ne _ _ _ _ hj2] at h2
            exact h.disj j1 j2 e1 e2 h1 h2
      · intro j; rw [hT]; exact h.cpu j
      · intro j hne
        rw [hT] at hne ⊢
        by_cases hj : j = i
        · subst hj; exact h.tol j (by rw [hb]; simp)
        · simp only [upd_ne _ _ _ _ hj] at hne; exact h.tol j hne

/-- Another CPU's lag relation across an SC step of `i`. -/
theorem Lagged.other (hS : Stable prog P Site W Stab) (hr : Reach prog (init n) s) {i j : Fin n}
    (hij : i ≠ j) (v : Nat) {b : Buf} {c' : Cpu}
    (h : Lagged prog P Site Tol W Sp s.g (s.cpu j) b c') :
    Lagged prog P Site Tol W Sp (step prog s i v).g (s.cpu j) b c' :=
  h.mono (fun _ hrj => Run.other hS hr hij v hrj)

/-- A step of the TSO machine is matched: by nothing (a stale load, a
step inside the spin), by the same step, by an extension of the
stepping CPU's run, by an early store, or by the run's replay and
then the step. -/
theorem WInv.exec (hw : Shape prog Tol W) (hp : Spin prog P Site Sp)
    (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late)
    (h : WInv prog P Site Tol W Sp Late T s ah lag) (i : Fin n) (v : Nat) :
    ∃ s' ah' lag', WInv prog P Site Tol W Sp Late (stepT prog T i v) s' ah' lag' := by
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · exact ⟨s, ah, lag, by
      have : stepT prog T i v = T := by unfold stepT; rw [hins]
      rw [this]; exact h⟩
  · have hnc := hw.noCtx _ _ hins
    have hT0 := stepT_exec prog T i v hins hnc.1 hnc.2
    obtain ⟨m, hrel, hlg⟩ := h.cpu i
    have hrun := lag_run hlg
    obtain ⟨sr, hrr, hgr, hcr, hor, hxr, hrunr, hlater⟩ := hrun.replay hS hL s i h.reach rfl rfl
    -- outside the spin the TSO CPU is the run's end
    have hm : ins.isLocal = false → m = T.cpu i := by
      intro hnl
      rcases hrel with e | e
      · exact e
      · have := (hp.step m (T.cpu i) ins T.g v e hins).1
        rw [hnl] at this; cases this
    -- the next pc is no early store's while anything is pending
    have htol : ins.drains = false → ∀ p, p ∈ ins.nextPcs (T.cpu i).pc → ¬ Tol p :=
      fun hd p hp' => hw.entry _ _ hins hd p hp'
    -- another CPU's early word, read by `i`: `P`
    have hon : ∀ j, j ≠ i → ∀ e, ah j = some e →
        bufDrain T.g (T.buf i) e.1 e.2.1 = P ∧ Late sr j e.1 e.2.1 := by
      intro j hj e he
      have := hlater j hj _ _ (h.late j e he)
      exact ⟨h.read_on i hj he this.2, this.1⟩
    rcases ins.kinds with ⟨a, b, rfl⟩ | ⟨t, p, rfl⟩ | ⟨r, e, rfl⟩ | hl | hd
    · exact absurd rfl (hnc.1 a b)
    · exact absurd rfl (hnc.2 t p)
    · -- a store
      have hmc : m = T.cpu i := hm rfl
      have hT : stepT prog T i v =
          { T with buf := upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))]),
                   cpu := upd T.cpu i { T.cpu i with pc := (T.cpu i).pc + 1 } } := by
        rw [hT0]; simp [execT]
      have htl : ∀ j, (upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))]) j) ≠ [] →
          ¬ Tol ((upd T.cpu i { T.cpu i with pc := (T.cpu i).pc + 1 }) j).pc := by
        intro j hne
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          exact htol rfl _ (by simp [Instr.nextPcs])
        · simp only [upd_ne _ _ _ _ hj] at hne ⊢; exact h.tol j hne
      by_cases htp : Tol (T.cpu i).pc
      · -- an early store: the buffer is empty and SC makes it now
        have hbuf : T.buf i = [] := Classical.byContradiction fun hne => h.tol i hne htp
        have hbi := h.buf i
        rw [hbuf] at hbi
        have hahn : ah i = none := by
          rcases hah : ah i with _ | e0
          · rfl
          · rw [hah] at hbi; simp [Option.toList] at hbi
        have hlagn : lag i = [] := by
          rw [hahn] at hbi; simpa [Option.toList] using hbi.symm
        have hsc : s.cpu i = T.cpu i := by
          rcases hlg with ⟨-, hc⟩ | ⟨hne, -⟩
          · rw [hc, hmc]
          · exact absurd hlagn hne
        have hins' : prog[(s.cpu i).pc]? = some (Instr.store r e) := by rw [hsc]; exact hins
        have hstep := step_store (prog := prog) s i v hins'
        -- the stored word is nobody's early word
        have hoff : ∀ j e1, ah j = some e1 →
            ¬ (e1.1 = r.name ∧ e1.2.1 = r.eval (s.cpu i)) := by
          intro j e1 he1 hh
          have hj : j ≠ i := fun hji => by rw [hji, hahn] at he1; cases he1
          have := hL.apart s h.reach j i hj _ r hins' rfl
          rw [← hh.1, ← hh.2] at this
          exact this (h.late j e1 he1)
        refine ⟨step prog s i v, upd ah i (some (r.name, r.eval (T.cpu i), e.eval (T.cpu i))), lag,
          ⟨Reach.next i v h.reach, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [hT, hstep]; exact h.ctx
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj; simp [upd_same, hbuf, hlagn, Option.toList]
          · simp only [upd_ne _ _ _ _ hj]; exact h.buf j
        · intro j e1 he1
          rw [hstep]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same, Option.some.injEq] at he1
            subst he1
            simp [Store.set_def, hsc]
          · simp only [upd_ne _ _ _ _ hj] at he1
            have := hoff j e1 he1
            simp only [Store.set_def, this, ite_false]
            exact h.ahS j e1 he1
        · intro j e1 he1
          rw [hT]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same, Option.some.injEq] at he1
            subst he1
            simp only
            rw [← hsc, ← h.mem _ _ (fun j e1 he1 => hoff j e1 he1)]
            exact hL.pend s h.reach j r e hins' (by rw [hsc]; exact htp)
          · simp only [upd_ne _ _ _ _ hj] at he1; exact h.ahT j e1 he1
        · intro w x hwx
          rw [hT, hstep]
          have h1 := hwx i (r.name, r.eval (T.cpu i), e.eval (T.cpu i)) (by simp [upd_same])
          simp only at h1
          have h2 : ¬ (w = r.name ∧ x = r.eval (s.cpu i)) := fun hh =>
            h1 ⟨hh.1.symm, by rw [← hsc]; exact hh.2.symm⟩
          simp only [Store.set_def, h2, ite_false]
          refine h.mem w x (fun j e1 he1 => ?_)
          have hj : j ≠ i := fun hji => by rw [hji, hahn] at he1; cases he1
          exact hwx j e1 (by simp only [upd_ne _ _ _ _ hj]; exact he1)
        · intro j e1 he1
          by_cases hj : j = i
          · subst hj
            simp only [upd_same, Option.some.injEq] at he1
            subst he1
            simp only
            rw [← hsc]
            exact hL.enter s h.reach j r e hins' (by rw [hsc]; exact htp) v
          · simp only [upd_ne _ _ _ _ hj] at he1
            exact hL.other s h.reach j i v (Ne.symm hj) _ _ (h.late j e1 he1)
              (fun y r' hld _ => by rw [hins'] at hld; cases hld)
        · intro j1 j2 e1 e2 h1 h2 hn hx
          by_cases hj1 : j1 = i <;> by_cases hj2 : j2 = i
          · rw [hj1, hj2]
          · exfalso
            subst hj1
            simp only [upd_same, Option.some.injEq] at h1
            subst h1
            simp only [upd_ne _ _ _ _ hj2] at h2
            exact hoff j2 e2 h2 ⟨hn.symm, by rw [hsc]; exact hx.symm⟩
          · exfalso
            subst hj2
            simp only [upd_same, Option.some.injEq] at h2
            subst h2
            simp only [upd_ne _ _ _ _ hj1] at h1
            exact hoff j1 e1 h1 ⟨hn, by rw [hsc]; exact hx⟩
          · simp only [upd_ne _ _ _ _ hj1] at h1
            simp only [upd_ne _ _ _ _ hj2] at h2
            exact h.disj j1 j2 e1 e2 h1 h2 hn hx
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same]
            refine ⟨_, Or.inl rfl, Or.inl ⟨hlagn, ?_⟩⟩
            rw [hstep]; simp [upd_same, hsc]
          · simp only [upd_ne _ _ _ _ hj]
            have hcj : (step prog s i v).cpu j = s.cpu j := by
              rw [hstep]; simp [upd_ne _ _ _ _ hj]
            rw [hcj]
            exact (h.cpu j).other hS h.reach (Ne.symm hj) v
        · rw [hT]; exact htl
      · -- a lagging store: the SC state stays, the run grows
        have hWi : W (T.cpu i) := hw.store _ _ _ hins htp
        refine ⟨s, ah, upd lag i (lag i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))]),
          ⟨h.reach, by rw [hT]; exact h.ctx, ?_, h.ahS, by rw [hT]; exact h.ahT,
            by rw [hT]; exact h.mem, h.late, h.disj, ?_, by rw [hT]; exact htl⟩⟩
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj; simp only [upd_same]; rw [h.buf j, List.append_assoc]
          · simp only [upd_ne _ _ _ _ hj]; exact h.buf j
        · intro j
          rw [hT]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same]
            refine ⟨_, Or.inl rfl, Or.inr ⟨by simp, ?_, ?_⟩⟩
            · have := hrun.snoc_st r e (by rw [hmc]; exact hWi) (by rw [hmc]; exact htp)
                (by rw [hmc]; exact hins)
              rw [hmc] at this
              exact this
            · rcases hlg with ⟨-, hc⟩ | ⟨-, -, hst⟩
              · exact ⟨r, e, by rw [hc, hmc]; exact hins⟩
              · exact hst
          · simp only [upd_ne _ _ _ _ hj]
            exact h.cpu j
    · -- a local instruction
      have hT : stepT prog T i v =
          { T with cpu := upd T.cpu i (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 } := by
        rw [hT0, execT_local hl]
        simp [upd_self]
      have htl : ∀ j, T.buf j ≠ [] →
          ¬ Tol ((upd T.cpu i (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2) j).pc := by
        intro j hne
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          exact htol (Instr.isLocal_drains hl) _ (exec_pc_mem _ _ _ _)
        · simp only [upd_ne _ _ _ _ hj]; exact h.tol j hne
      -- the TSO CPU moves and the SC state does not
      have alone : ∀ m', Rel Sp m' (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 →
          ((lag i = [] ∧ s.cpu i = m') ∨
            (lag i ≠ [] ∧ Run prog P Site Tol W s.g (s.cpu i) (lag i) m' ∧
              ∃ r e, prog[(s.cpu i).pc]? = some (Instr.store r e))) →
          ∃ s' ah' lag', WInv prog P Site Tol W Sp Late (stepT prog T i v) s' ah' lag' := by
        intro m' hrel' hlg'
        refine ⟨s, ah, lag, ⟨h.reach, by rw [hT]; exact h.ctx, by rw [hT]; exact h.buf, h.ahS,
          by rw [hT]; exact h.ahT, by rw [hT]; exact h.mem, h.late, h.disj, ?_,
          by rw [hT]; exact htl⟩⟩
        intro j
        rw [hT]
        by_cases hj : j = i
        · subst hj; simp only [upd_same]; exact ⟨m', hrel', hlg'⟩
        · simp only [upd_ne _ _ _ _ hj]; exact h.cpu j
      -- the SC CPU, at `m`, executes the local instruction `ins0`,
      -- which reads what the TSO side reads and loads no early word
      have along : ∀ ins0 : Instr, prog[m.pc]? = some ins0 → ins0.isLocal = true →
          (∀ x r, ins0 = Instr.load x r →
            bufDrain T.g (T.buf i) r.name (r.eval m) ≠ P ∨ ¬ Site m.pc) →
          Rel Sp (execInstr (bufDrain T.g (T.buf i)) m v ins0).2
            (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 →
          ∃ s' ah' lag', WInv prog P Site Tol W Sp Late (stepT prog T i v) s' ah' lag' := by
        intro ins0 hins0 hl0 hreal hrel'
        have hins0r : prog[(sr.cpu i).pc]? = some ins0 := by rw [hcr]; exact hins0
        -- a load of `ins0` is of no other CPU's early word
        have hoffl : ∀ x r, ins0 = Instr.load x r → ∀ j, j ≠ i → ∀ e1, ah j = some e1 →
            ¬ (e1.1 = r.name ∧ e1.2.1 = r.eval m) := by
          intro x r hx j hj e1 he1 hh
          obtain ⟨hP, hlt⟩ := hon j hj e1 he1
          rw [hh.1, hh.2] at hP hlt
          have hsite : Site m.pc := by
            have := hL.site sr hrr j i hj x r (by rw [hins0r, hx]) (by rw [hcr]; exact hlt)
            rw [hcr] at this; exact this
          rcases hreal x r hx with h1 | h1
          · exact h1 hP
          · exact h1 hsite
        have hval : ∀ x r, ins0 = Instr.load x r →
            bufDrain T.g (T.buf i) r.name (r.eval m) = bufDrain s.g (lag i) r.name (r.eval m) :=
          fun x r hx => h.read_off i (hoffl x r hx)
        have hcong : (execInstr (bufDrain T.g (T.buf i)) m v ins0).2 =
            (execInstr (bufDrain s.g (lag i)) m v ins0).2 :=
          execInstr_local_congr hl0 _ _ _ _ hval
        rw [hcong] at hrel'
        rcases hlg with ⟨hlagn, hc⟩ | ⟨hne, hrun', hst⟩
        · -- nothing lagging: the SC step
          rw [hlagn, bufDrain_nil] at hrel'
          have hins0s : prog[(s.cpu i).pc]? = some ins0 := by rw [hc]; exact hins0
          have hstep := step_local (prog := prog) s i v hins0s hl0
          refine ⟨step prog s i v, ah, lag, ⟨Reach.next i v h.reach, ?_, ?_, ?_, ?_, ?_, ?_, h.disj,
            ?_, by rw [hT]; exact htl⟩⟩
          · rw [hT, hstep]; exact h.ctx
          · rw [hT]; exact h.buf
          · rw [hstep]; exact h.ahS
          · rw [hT]; exact h.ahT
          · rw [hT, hstep]; exact h.mem
          · intro j e1 he1
            by_cases hj : j = i
            · subst hj
              exact hL.own s h.reach j v ins0 hins0s hl0 _ _ (h.late j e1 he1)
            · refine hL.other s h.reach j i v (Ne.symm hj) _ _ (h.late j e1 he1)
                (fun y r' hld hh => ?_)
              rw [hins0s] at hld
              have hx' : ins0 = Instr.load y r' := Option.some.inj hld
              rw [hc] at hh
              exact hoffl y r' hx' j hj e1 he1 ⟨hh.1.symm, hh.2.symm⟩
          · intro j
            rw [hT]
            by_cases hj : j = i
            · subst hj
              simp only [upd_same]
              refine ⟨_, hrel', Or.inl ⟨hlagn, ?_⟩⟩
              rw [hstep]; simp [upd_same, hc]
            · simp only [upd_ne _ _ _ _ hj]
              have hcj : (step prog s i v).cpu j = s.cpu j := by
                rw [hstep]; simp [upd_ne _ _ _ _ hj]
              have hgj : (step prog s i v).g = s.g := by rw [hstep]
              rw [hcj, hgj]
              exact h.cpu j
        · -- lagging: the run grows
          have hWm : W m := by
            rcases hrun'.end_W hw with e | e
            · obtain ⟨r, e', hst'⟩ := hst
              rw [e, hins0] at hst'
              cases hst'
              simp [Instr.isLocal] at hl0
            · exact e
          refine alone _ hrel' (Or.inr ⟨hne, hrun'.snoc_loc v ins0 hWm hins0 hl0 ?_, hst⟩)
          intro x r hx hsite
          rw [← hval x r hx]
          rcases hreal x r hx with h1 | h1
          · exact h1
          · exact absurd hsite h1
      rcases hrel with hmeq | hsp
      · -- at the run's end
        by_cases hst : ∃ x r, ins = Instr.load x r ∧ Site (T.cpu i).pc ∧
            bufDrain T.g (T.buf i) r.name (r.eval (T.cpu i)) = P
        · -- a stale load: no read
          obtain ⟨x, r, rfl, hsite, hP⟩ := hst
          refine alone m (Or.inr ?_) hlg
          have := hp.stale (T.cpu i) x r hins hsite
          rw [hmeq]
          simpa [execInstr, hP] using this
        · refine along ins (by rw [hmeq]; exact hins) hl (fun x r hx => ?_)
            (by rw [hmeq]; exact Or.inl rfl)
          rw [hmeq]
          by_cases hsite : Site (T.cpu i).pc
          · exact Or.inl fun hP => hst ⟨x, r, hx, hsite, hP⟩
          · exact Or.inr hsite
      · -- inside the spin
        obtain ⟨-, halt⟩ := hp.step m (T.cpu i) ins (bufDrain T.g (T.buf i)) v hsp hins
        rcases halt with hrel' | ⟨x, r, x', r', hmload, rfl, hname, hidx, hne, hrel'⟩
        · exact alone m hrel' hlg
        · refine along (Instr.load x r) hmload rfl (fun x1 r1 hx1 => ?_) hrel'
          cases hx1; exact Or.inl hne
    · -- a draining instruction: replay, then the step
      have hmc : m = T.cpu i := hm (by cases ins <;> simp_all [Instr.drains, Instr.isLocal])
      have hT : stepT prog T i v =
          { T with g := (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).1,
                   buf := upd T.buf i [],
                   cpu := upd T.cpu i (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 } := by
        rw [hT0, execT_drain hd]
      have hinsr : prog[(sr.cpu i).pc]? = some ins := by rw [hcr, hmc]; exact hins
      have hstep := step_exec prog sr i v hinsr hnc.1 hnc.2
      rw [hcr, hmc] at hstep
      -- the instruction's word is nobody else's early word
      have htgt : ∀ r, ins.wref? = some r → ∀ j, j ≠ i → ∀ e1, ah j = some e1 →
          ¬ (e1.1 = r.name ∧ e1.2.1 = r.eval (T.cpu i)) := by
        intro r hwr j hj e1 he1 hh
        have := hL.apart sr hrr j i hj _ r hinsr hwr
        rw [hcr, hmc, ← hh.1, ← hh.2] at this
        exact this (hon j hj e1 he1).2
      have hrd : ∀ r, ins.ref? = some r →
          bufDrain T.g (T.buf i) r.name (r.eval (T.cpu i)) = sr.g r.name (r.eval (T.cpu i)) := by
        intro r hrf
        rw [hgr]
        exact h.read_off i (htgt r (by rw [← drains_ref hd]; exact hrf))
      have hcpu : (execInstr (bufDrain T.g (T.buf i)) (T.cpu i) v ins).2 =
          (execInstr sr.g (T.cpu i) v ins).2 := exec_cpu_congr ins _ _ _ _ hrd
      -- what survives of the others' early words
      have hkeep : ∀ j, j ≠ i → ∀ e1, ah j = some e1 →
          sr.g e1.1 e1.2.1 = e1.2.2 ∧
          (∀ g : Store, (execInstr g (T.cpu i) v ins).1 e1.1 e1.2.1 = g e1.1 e1.2.1) := by
        intro j hj e1 he1
        refine ⟨?_, fun g => exec_g_frame ins g _ v (fun r hwr hh =>
          htgt r hwr j hj e1 he1 hh)⟩
        rw [hgr, bufDrain_at _ _ _ _ (hlater j hj _ _ (h.late j e1 he1)).2]
        exact h.ahS j e1 he1
      refine ⟨step prog sr i v, upd ah i none, upd lag i [],
        ⟨Reach.next i v hrr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hT, hstep, hxr]; exact h.ctx
      · intro j
        rw [hT]
        by_cases hj : j = i
        · subst hj; simp [upd_same, Option.toList]
        · simp only [upd_ne _ _ _ _ hj]; exact h.buf j
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1
          rw [hstep]
          simp only
          rw [(hkeep j hj e1 he1).2]
          exact (hkeep j hj e1 he1).1
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1
          rw [hT]
          simp only
          rw [(hkeep j hj e1 he1).2]
          exact (hon j hj e1 he1).1
      · intro w x hwx
        rw [hT, hstep]
        simp only
        refine (exec_g_congr ins _ _ _ v ?_ hrd).symm
        rw [hgr]
        exact h.read_off i (fun j hj e1 he1 =>
          hwx j e1 (by simp only [upd_ne _ _ _ _ hj]; exact he1))
      · intro j e1 he1
        by_cases hj : j = i
        · subst hj; simp at he1
        · simp only [upd_ne _ _ _ _ hj] at he1
          refine hL.other sr hrr j i v (Ne.symm hj) _ _ (hon j hj e1 he1).2 (fun y r' hld _ => ?_)
          rw [hinsr] at hld
          have hx' : ins = Instr.load y r' := Option.some.inj hld
          rw [hx'] at hd; simp [Instr.drains] at hd
      · intro j1 j2 e1 e2 h1 h2
        by_cases hj1 : j1 = i
        · subst hj1; simp at h1
        · by_cases hj2 : j2 = i
          · subst hj2; simp at h2
          · simp only [upd_ne _ _ _ _ hj1] at h1
            simp only [upd_ne _ _ _ _ hj2] at h2
            exact h.disj j1 j2 e1 e2 h1 h2
      · intro j
        rw [hT]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          refine ⟨_, Or.inl rfl, Or.inl ⟨rfl, ?_⟩⟩
          rw [hstep]; simp only [upd_same]; rw [hcpu]
        · simp only [upd_ne _ _ _ _ hj]
          have hcj : (step prog sr i v).cpu j = s.cpu j := by
            rw [step_cpu_ne sr i j v hj]; exact hor j hj
          rw [hcj]
          have h1 : Lagged prog P Site Tol W Sp sr.g (sr.cpu j) (lag j) (T.cpu j) := by
            rw [hor j hj]
            exact (h.cpu j).mono (fun mj hrj => hrunr j hj _ _ hrj)
          have h2 := h1.other hS hrr (Ne.symm hj) v
          rw [hor j hj] at h2
          exact h2
      · intro j hne
        rw [hT] at hne ⊢
        by_cases hj : j = i
        · subst hj; simp at hne
        · simp only [upd_ne _ _ _ _ hj] at hne ⊢; exact h.tol j hne

end inv

/-! ## The theorems -/

/-- Every TSO-reachable state has its lagging SC state. -/
theorem wait_tso (hw : Shape prog Tol W) (hp : Spin prog P Site Sp)
    (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late) {T : SysT n}
    (h : ReachT prog (initT n) T) : ∃ s ah lag, WInv prog P Site Tol W Sp Late T s ah lag := by
  induction h with
  | refl =>
    exact ⟨init n, fun _ => none, fun _ => [], ⟨Reach.refl, rfl, fun _ => rfl,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), fun _ _ _ => rfl,
      (fun _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h),
      fun _ => ⟨_, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩, fun _ h => absurd rfl h⟩⟩
  | exec i v _ ih => obtain ⟨s, ah, lag, hs⟩ := ih; exact hs.exec hw hp hS hL i v
  | flush i _ ih => obtain ⟨s, ah, lag, hs⟩ := ih; exact hs.flush hS hL i

section inv2
variable {T : SysT n} {s : Sys n} {ah : Fin n → Option (String × Nat × Nat)} {lag : Fin n → Buf}

/-- A CPU with nothing pending is in step, up to the spin. -/
theorem WInv.sync (h : WInv prog P Site Tol W Sp Late T s ah lag) (j : Fin n)
    (hb : T.buf j = []) : Rel Sp (s.cpu j) (T.cpu j) := by
  obtain ⟨m, hrel, hlg⟩ := h.cpu j
  have hbj := h.buf j
  rw [hb] at hbj
  rcases hlg with ⟨-, hc⟩ | ⟨hne, -⟩
  · rw [hc]; exact hrel
  · exact absurd (List.append_eq_nil_iff.1 hbj.symm).2 hne

/-- With no early store pending anywhere, memory is SC memory. -/
theorem WInv.mem_eq (h : WInv prog P Site Tol W Sp Late T s ah lag) (hn : ∀ j, ah j = none) :
    s.g = T.g := by
  funext w x
  exact h.mem w x (fun j e he => by rw [hn j] at he; cases he)

/-- A CPU with a lagging store pending is in a window, up to the
spin, and the SC CPU is at a lagging store. -/
theorem WInv.lag_W (hw : Shape prog Tol W) (h : WInv prog P Site Tol W Sp Late T s ah lag)
    (j : Fin n) (hne : lag j ≠ []) :
    ∃ m, Rel Sp m (T.cpu j) ∧ W m ∧ ∃ r e, prog[(s.cpu j).pc]? = some (Instr.store r e) := by
  obtain ⟨m, hrel, hlg⟩ := h.cpu j
  rcases hlg with ⟨hnil, -⟩ | ⟨-, hrun, r, e, hst⟩
  · exact absurd hnil hne
  · refine ⟨m, hrel, ?_, r, e, hst⟩
    have hW0 : W (s.cpu j) := hrun.start_W hne
    rcases hrun.end_W hw with e' | e'
    · rw [← e']; exact hW0
    · exact e'

/-- Catching up the CPUs of a list, one after another. `G` is memory
without the early stores of the CPUs still to come. -/
theorem catch_up (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late)
    (T : SysT n) (ah : Fin n → Option (String × Nat × Nat)) (lag : Fin n → Buf)
    (hbuf : ∀ j, T.buf j = (ah j).toList ++ lag j) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (s : Sys n) (G : Store), Reach prog (init n) s →
      s.ctx = T.ctx →
      (∀ j ∈ l, ∃ m, Rel Sp m (T.cpu j) ∧ Run prog P Site Tol W s.g (s.cpu j) (lag j) m) →
      (∀ j, j ∉ l → Rel Sp (s.cpu j) (T.cpu j)) →
      (∀ j ∈ l, ∀ e, ah j = some e → s.g e.1 e.2.1 = e.2.2 ∧ Late s j e.1 e.2.1) →
      (∀ w x, (∀ j ∈ l, ∀ e, ah j = some e → ¬ (e.1 = w ∧ e.2.1 = x)) → s.g w x = G w x) →
      ∃ s' : Sys n, Reach prog (init n) s' ∧
        s'.g = l.foldl (fun g j => bufDrain g (T.buf j)) G ∧ s'.ctx = T.ctx ∧
        ∀ j, Rel Sp (s'.cpu j) (T.cpu j) := by
  intro l
  induction l with
  | nil =>
    intro _ s G hr hx _ hc _ hm
    exact ⟨s, hr, funext fun w => funext fun x => hm w x (fun _ hj => by simp at hj), hx,
      fun j => hc j (by simp)⟩
  | cons a t ih =>
    intro hnd s G hr hx hrun hc hah hm
    rw [List.nodup_cons] at hnd
    obtain ⟨m, hrel, hra⟩ := hrun a (List.mem_cons_self ..)
    obtain ⟨s1, hr1, hg1, hc1, ho1, hx1, hrun1, hlate1⟩ := hra.replay hS hL s a hr rfl rfl
    have hat : ∀ j ∈ t, j ≠ a := fun j hj e => hnd.1 (e ▸ hj)
    obtain ⟨s', hr', hg', hx', hc'⟩ := ih hnd.2 s1 (bufDrain G (T.buf a)) hr1 (by rw [hx1, hx])
      (fun j hj => by
        obtain ⟨mj, hrelj, hrj⟩ := hrun j (List.mem_cons_of_mem _ hj)
        rw [ho1 j (hat j hj)]
        exact ⟨mj, hrelj, hrun1 j (hat j hj) _ _ hrj⟩)
      (fun j hj => by
        by_cases hja : j = a
        · rw [hja, hc1]; exact hrel
        · rw [ho1 j hja]
          exact hc j (fun hm' => by
            rcases List.mem_cons.1 hm' with e | e
            · exact hja e
            · exact hj e))
      (fun j hj e he => by
        obtain ⟨h1, h2⟩ := hah j (List.mem_cons_of_mem _ hj) e he
        obtain ⟨h3, h4⟩ := hlate1 j (hat j hj) _ _ h2
        exact ⟨by rw [hg1, bufDrain_at _ _ _ _ h4]; exact h1, h3⟩)
      (fun w x hwx => by
        rw [hg1, hbuf a, bufDrain_append]
        apply bufDrain_agree
        rcases haa : ah a with _ | e
        · simp only [Option.toList, bufDrain_nil]
          refine hm w x (fun j hj e he => ?_)
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [haa] at he; cases he
          · exact hwx j hj e he
        · simp only [Option.toList, bufDrain_cons, bufDrain_nil, Store.set_def]
          by_cases he : w = e.1 ∧ x = e.2.1
          · simp only [he, and_self, ite_true]
            exact (hah a (List.mem_cons_self ..) e haa).1
          · simp only [he, ite_false]
            refine hm w x (fun j hj e' he' hh => ?_)
            rcases List.mem_cons.1 hj with rfl | hj
            · rw [haa] at he'; cases he'
              exact he ⟨hh.1.symm, hh.2.symm⟩
            · exact hwx j hj e' he' hh)
    exact ⟨s', hr', by rw [hg']; rfl, hx', hc'⟩

/-- The drained view of a TSO-reachable state is SC-reachable, up to
the spin: there is an SC-reachable state with the view's memory and
contexts, each CPU the view's or in `Sp` with it. -/
theorem wait_view (hw : Shape prog Tol W) (hp : Spin prog P Site Sp)
    (hS : Stable prog P Site W Stab) (hL : Tolerant prog P Site Tol Stab Late) {T : SysT n}
    (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.view.g ∧ s.ctx = T.ctx ∧
      ∀ j, Rel Sp (s.cpu j) (T.cpu j) := by
  obtain ⟨s, ah, lag, hs⟩ := wait_tso hw hp hS hL h
  obtain ⟨s', hr', hg', hx', hc'⟩ := catch_up hS hL T ah lag hs.buf (List.finRange n)
    (List.nodup_finRange n) s T.g hs.reach hs.ctx
    (fun j _ => by
      obtain ⟨m, hrel, hlg⟩ := hs.cpu j
      exact ⟨m, hrel, lag_run hlg⟩)
    (fun j hj => absurd (List.mem_finRange j) hj)
    (fun j _ e he => ⟨hs.ahS j e he, hs.late j e he⟩)
    (fun w x hwx => hs.mem w x (fun j e he => hwx j (List.mem_finRange j) e he))
  exact ⟨s', hr', hg', hx', hc'⟩

end inv2
end run

/-! ## Checking the shape

A module states the windows as a set of pcs `Wp`, with a set `K` of
them at which the local `y` is zero, and proves `Shape` by `decide`
on three checks over the program text. -/

def noCtxCheck (prog : List Instr) : Bool :=
  prog.all fun ins => match ins with
    | .switch .. => false
    | .ctxinit .. => false
    | _ => true

/-- An early store is entered only from a draining instruction. -/
def entryCheck (prog : List Instr) (Tol : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => ins.drains || (ins.nextPcs pc).all fun p => !Tol p

/-- The windows: a lagging store is at a pc of `Wp` outside `K`; from
a pc of `Wp` a non-draining instruction leads to pcs of `Wp`, and to
one of `K` only from `K` without assigning `y`, or by `y = 0`. -/
def winCheck (prog : List Instr) (Tol Wp K : Nat → Bool) (y : String) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins =>
      (match ins with | .store .. => Tol pc || (Wp pc && !K pc) | _ => true) &&
      (!Wp pc || ins.drains || (ins.nextPcs pc).all fun p' =>
        Wp p' && (!K p' || (K pc && ins.def? != some y) ||
          decide (ins = Instr.assign y (.lit 0))))

/-- In a window, with `y` zero where `K` says so. -/
def Win (Wp K : Nat → Bool) (y : String) (c : Cpu) : Prop :=
  Wp c.pc = true ∧ (K c.pc = true → c.l y = 0)

theorem Shape.of_check {prog : List Instr} {Tol Wp K : Nat → Bool} {y : String}
    (h1 : noCtxCheck prog = true) (h2 : entryCheck prog Tol = true)
    (h3 : winCheck prog Tol Wp K y = true) :
    Shape prog (fun pc => Tol pc = true) (Win Wp K y) := by
  have key : ∀ (pc : Nat) ins, prog[pc]? = some ins →
      ((match ins with | .store .. => Tol pc || (Wp pc && !K pc) | _ => true) &&
      (!Wp pc || ins.drains || (ins.nextPcs pc).all fun p' =>
        Wp p' && (!K p' || (K pc && ins.def? != some y) ||
          decide (ins = Instr.assign y (.lit 0))))) = true := by
    intro pc ins hins
    have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h3 pc (List.mem_range.2 hlt)
    simpa [hins] using this
  refine ⟨fun pc ins hins => ?_, fun c r e hins ht => ?_, fun c ins g v hins hW hdr => ?_,
    fun pc ins hins hdr pc' hpc' => ?_⟩
  · have := List.all_eq_true.1 h1 ins (List.mem_of_getElem? hins)
    constructor
    · intro a b he; subst he; simp at this
    · intro t p he; subst he; simp at this
  · have := key c.pc _ hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.1 with h | h
    · exact absurd h ht
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1, fun hk => by rw [h.2] at hk; cases hk⟩
  · have := key c.pc ins hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with (h | h) | h
    · simp [hW.1] at h
    · simp [hdr] at h
    · have hn := List.all_eq_true.1 h _ (exec_pc_mem g c v ins)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
        decide_eq_true_eq] at hn
      refine ⟨hn.1, fun hk => ?_⟩
      rcases hn.2 with (h | h) | h
      · rw [h] at hk; cases hk
      · rw [exec_keeps g c v h.2]; exact hW.2 h.1
      · subst h; simp [execInstr, Expr.eval, upd_apply]
  · have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h2 pc (List.mem_range.2 hlt)
    simp only [hins, Bool.or_eq_true] at this
    rcases this with h | h
    · simp [hdr] at h
    · have := List.all_eq_true.1 h pc' hpc'
      simpa using this

/-- A check of every instruction of the program with its pc, for the
facts of the program text a module's hypotheses rest on. -/
def allPcs (prog : List Instr) (f : Nat → Instr → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => f pc ins

theorem allPcs_at {prog : List Instr} {f : Nat → Instr → Bool} (h : allPcs prog f = true)
    {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) : f pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 h pc (List.mem_range.2 hlt)
  simpa [hins] using this

/-- info: 'Model.Wait.wait_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_tso

/-- info: 'Model.Wait.wait_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_view

end Wait
end Model
