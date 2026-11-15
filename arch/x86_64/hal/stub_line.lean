-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Progress

/-!
# arch/x86_64/hal/stub_line.lean

A program with no way back ends within its longest path, in its own
steps, whatever else happens. The method the interrupt stubs' bounds
use (PLAN.md, X11a; HACKING.md, recipe 11): timer_stub.lean,
resched_stub.lean, serial_stub.lean, keyboard_stub.lean,
spurious_stub.lean, and stub_max.lean, which takes their largest.

`rank prog p` is the longest path from pc `p` to the program's end,
in instructions, computed on the text (`dist`, with the program's
length as fuel). `lineOK prog` checks, by evaluation, that at every
pc inside the program the instruction is not a `switch` (the one
instruction whose next pc is not on the text), the rank is positive,
and every pc it may go to next (`succs`) is at most the end and of a
smaller rank. A `br` or `jmp` back, a loop, fails it; so does a
`while`, which is the only way the language waits.

What follows from `lineOK` for one CPU `k`, over any number of CPUs:

* `own_lowers`: a step of `k` inside the program lowers its rank,
  whatever the memory and the other CPUs hold.
* `other_keeps`: a step of another CPU leaves `k` as it was.
* `ranked`: Progress.lean's `Ranked`, with `k` the CPU awaited, so
  `Ranked.bound` holds of it: while `k` is inside, the steps `k`
  takes number at most the rank where it was.
* `ends_within`: in any run from `k`'s pc 0 in which `k` takes
  `rank prog 0` steps of its own, interleaved with anything at all
  that leaves `k`'s own pc and locals alone (`Run`: another CPU's
  step, or any change of memory and of the other CPUs), `k` is at
  the program's end. `ends_within_trace` is the same for a trace of
  this program's steps (`runTrace`).

The rank is a function of the pc alone, so no value the program
reads enters it: the bound holds for every memory, every value an
environment's `choose` returns, and every branch taken.
-/

set_option warningAsError true

namespace Arch.Stub
open Model

/-- The pcs an instruction at `p` can go to next. `switch` goes to a
saved context, which the text does not name; `lineOK` excludes it. -/
def succs (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

/-- The longest path from `p` to the end, in instructions, with fuel. -/
def dist (prog : List Instr) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, p =>
    match prog[p]? with
    | none => 0
    | some i => 1 + ((succs p i).map (dist prog f)).foldl max 0

/-- The rank of a pc: its longest path to the end. -/
def rank (prog : List Instr) (p : Nat) : Nat := dist prog prog.length p

def isSwitch : Instr → Bool
  | .switch _ _ => true
  | _ => false

/-- The check, on the text: no switch, a positive rank inside, and
every next pc at most the end and lower in rank. -/
def lineOK (prog : List Instr) : Bool :=
  (List.range prog.length).all fun p =>
    match prog[p]? with
    | none => true
    | some i => !isSwitch i && 0 < rank prog p &&
        (succs p i).all fun q => q ≤ prog.length && rank prog q < rank prog p

theorem lineOK_at {prog : List Instr} (h : lineOK prog = true) {p : Nat} {i : Instr}
    (hi : prog[p]? = some i) :
    isSwitch i = false ∧ 0 < rank prog p ∧
      ∀ q ∈ succs p i, q ≤ prog.length ∧ rank prog q < rank prog p := by
  have hp : p < prog.length := by
    rcases Nat.lt_or_ge p prog.length with hp | hp
    · exact hp
    · rw [List.getElem?_eq_none hp] at hi; cases hi
  have := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  simp only [hi, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- An instruction's next pc, outside `step`'s context moves, is one
of its `succs`. -/
theorem exec_pc (g : Store) (c : Cpu) (v : Nat) (i : Instr) :
    (execInstr g c v i).2.pc ∈ succs c.pc i := by
  cases i with
  | br cond t =>
    simp only [execInstr, succs]
    split <;> simp
  | jmp t => simp [execInstr, succs]
  | _ => simp [execInstr, succs]

variable {n : Nat}

/-- Inside the program, a step of `k` goes to one of its `succs`. -/
theorem step_pc {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {i : Instr}
    (hi : prog[(s.cpu k).pc]? = some i) (hs : isSwitch i = false) :
    ((Model.step prog s k v).cpu k).pc ∈ succs (s.cpu k).pc i := by
  unfold Model.step
  rw [hi]
  cases i with
  | switch a b => simp [isSwitch] at hs
  | ctxinit t p0 => simp [succs]
  | _ => simpa [upd_apply] using exec_pc s.g (s.cpu k) v _

/-- **A step of `k` inside the program lowers its rank**, and stays
within the program's end. -/
theorem own_lowers {prog : List Instr} (h : lineOK prog = true) (s : Sys n) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc < prog.length) :
    rank prog ((Model.step prog s k v).cpu k).pc < rank prog (s.cpu k).pc ∧
      ((Model.step prog s k v).cpu k).pc ≤ prog.length := by
  obtain ⟨i, hi⟩ : ∃ i, prog[(s.cpu k).pc]? = some i :=
    ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨hs, -, hq⟩ := lineOK_at h hi
  have := hq _ (step_pc s k v hi hs)
  exact ⟨this.2, this.1⟩

/-- **A step of another CPU leaves `k` as it was.** -/
theorem other_keeps (prog : List Instr) (s : Sys n) (j k : Fin n) (v : Nat) (hjk : j ≠ k) :
    (Model.step prog s j v).cpu k = s.cpu k := by
  unfold Model.step
  split
  · rfl
  · simp [upd_apply, Ne.symm hjk]
  · simp [Ne.symm hjk]
  · simp [Ne.symm hjk]

/-- At or past the end, `k` is halted: its own step changes nothing. -/
theorem own_halted (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat)
    (hp : prog.length ≤ (s.cpu k).pc) : Model.step prog s k v = s := by
  unfold Model.step
  rw [List.getElem?_eq_none hp]

/-- `k` is inside the program. -/
def Pend (prog : List Instr) (k : Fin n) (s : Sys n) : Prop := (s.cpu k).pc < prog.length

/-- **The ranking of recipe 11**, with `k` the CPU awaited: positive
inside, raised by no step, lowered by every step of `k`. -/
theorem ranked {prog : List Instr} (h : lineOK prog = true) (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (Pend prog k) (fun _ j => j = k) (fun s m => m = rank prog (s.cpu k).pc) where
  pos := by
    intro s m _ hP hm
    subst hm
    obtain ⟨i, hi⟩ : ∃ i, prog[(s.cpu k).pc]? = some i :=
      ⟨_, List.getElem?_eq_getElem hP⟩
    exact (lineOK_at h hi).2.1
  step := by
    intro s m j v _ hP hm _
    subst hm
    refine ⟨_, rfl, ?_⟩
    by_cases hj : j = k
    · subst hj
      have := (own_lowers h s j v hP).1
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
    · rw [other_keeps prog s j k v hj]
      exact ⟨Nat.le_refl _, fun e => absurd e hj⟩

/-- A run as `k` sees it: its own steps, counted, and between them
anything at all that leaves its pc and locals alone. -/
inductive Run (prog : List Instr) (k : Fin n) : Sys n → Sys n → Nat → Prop
  | refl (s : Sys n) : Run prog k s s 0
  | own {s s' : Sys n} {c : Nat} (v : Nat) :
      Run prog k (Model.step prog s k v) s' c → Run prog k s s' (c + 1)
  | other {s t s' : Sys n} {c : Nat} :
      t.cpu k = s.cpu k → Run prog k t s' c → Run prog k s s' c

/-- At or past the end, `k` stays where it is. -/
theorem Run.halted {prog : List Instr} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (hp : prog.length ≤ (s.cpu k).pc) :
    (s'.cpu k).pc = (s.cpu k).pc := by
  induction hr with
  | refl => rfl
  | own v _ ih => rw [own_halted _ _ _ _ hp] at ih; exact ih hp
  | other he _ ih => rw [he] at ih; exact ih hp

/-- **Within its rank.** Along any run, if `k` is still inside at
the end, it took fewer of its own steps than the rank it started
at. -/
theorem Run.lt_rank {prog : List Instr} (h : lineOK prog = true) {k : Fin n}
    {s s' : Sys n} {c : Nat} (hr : Run prog k s s' c) (hend : Pend prog k s') :
    c < rank prog (s.cpu k).pc := by
  induction hr with
  | refl s =>
    obtain ⟨i, hi⟩ : ∃ i, prog[(s.cpu k).pc]? = some i :=
      ⟨_, List.getElem?_eq_getElem hend⟩
    exact (lineOK_at h hi).2.1
  | @own s s' c v hr' ih =>
    have ih := ih hend
    by_cases hp : (s.cpu k).pc < prog.length
    · have := (own_lowers h s k v hp).1
      omega
    · have hp : prog.length ≤ (s.cpu k).pc := Nat.le_of_not_lt hp
      have := hr'.halted (by rw [own_halted _ _ _ _ hp]; exact hp)
      rw [own_halted _ _ _ _ hp] at this
      unfold Pend at hend
      omega
  | other he _ ih => rw [← he]; exact ih hend

/-- Along any run from a pc at most the end, `k` stays at most the
end. -/
theorem Run.le_end {prog : List Instr} (h : lineOK prog = true) {k : Fin n}
    {s s' : Sys n} {c : Nat} (hr : Run prog k s s' c) (hp : (s.cpu k).pc ≤ prog.length) :
    (s'.cpu k).pc ≤ prog.length := by
  induction hr with
  | refl => exact hp
  | @own s s' c v _ ih =>
    by_cases hin : (s.cpu k).pc < prog.length
    · exact ih (own_lowers h s k v hin).2
    · rw [own_halted _ _ _ _ (Nat.le_of_not_lt hin)] at ih; exact ih hp
  | other he _ ih => exact ih (by rw [he]; exact hp)

/-- **The program ends within its rank at pc 0, of `k`'s own steps,
whatever else happens.** Along any run from `k` at pc 0 in which `k`
takes at least `rank prog 0` steps of its own, `k` is at the end. -/
theorem ends_within {prog : List Instr} (h : lineOK prog = true) {k : Fin n}
    {s s' : Sys n} {c : Nat} (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0)
    (hc : rank prog 0 ≤ c) : (s'.cpu k).pc = prog.length := by
  have hle := hr.le_end h (by rw [h0]; exact Nat.zero_le _)
  have : ¬ Pend prog k s' := fun hP => by
    have := hr.lt_rank h hP
    rw [h0] at this
    omega
  unfold Pend at this
  omega

/-- The steps of `k` in a trace. -/
def ownSteps (k : Fin n) (σ : Trace n) : Nat := (σ.filter fun x => x.1 = k).length

/-- A trace of this program's steps, by any CPUs, is a run. -/
theorem Run.of_trace (prog : List Instr) (k : Fin n) (s : Sys n) (σ : Trace n) :
    Run prog k s (runTrace prog s σ) (ownSteps k σ) := by
  induction σ generalizing s with
  | nil => exact .refl s
  | cons x σ ih =>
    obtain ⟨j, v⟩ := x
    by_cases hj : j = k
    · subst hj
      have : ownSteps j ((j, v) :: σ) = ownSteps j σ + 1 := by simp [ownSteps]
      rw [this, runTrace_cons]
      exact .own v (ih _)
    · have : ownSteps k ((j, v) :: σ) = ownSteps k σ := by simp [ownSteps, hj]
      rw [this, runTrace_cons]
      exact .other (other_keeps prog s j k v hj) (ih _)

/-- `ends_within` for a trace of the program's own steps. -/
theorem ends_within_trace {prog : List Instr} (h : lineOK prog = true) {k : Fin n}
    {s : Sys n} (σ : Trace n) (h0 : (s.cpu k).pc = 0) (hc : rank prog 0 ≤ ownSteps k σ) :
    ((runTrace prog s σ).cpu k).pc = prog.length :=
  ends_within h (Run.of_trace prog k s σ) h0 hc

/-! ## What a stub's text calls

`callTexts` lists every call's text, a callee's inside its caller's,
in the order of the text; `prims` every primitive, each one step of
the model (a device write, `wrmsr`). A stub module states both by
`decide` (`calls_eq`, `prims_eq`), so what is inlined and what is
counted as one step are in its statement. -/

def callTexts : Stmt → List String
  | .call t b => t :: callTexts b
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

def prims : Stmt → List String
  | .prim p => [p]
  | .call _ b => prims b
  | .seq a b => prims a ++ prims b
  | .ite _ t e => prims t ++ prims e
  | .«while» _ b | .ghost b | .block b => prims b
  | _ => []

/-! ## Checked on a small program

A branch and a join: the longer arm is three instructions after the
test, so the rank at pc 0 is four. A loop fails the check. -/

namespace Check
def prog : List Instr :=
  [ .br (.eq (.var "x") (.lit 0)) 3,   -- 0
    .assign "y" (.lit 1),              -- 1
    .jmp 4,                            -- 2
    .assign "y" (.lit 2),              -- 3
    .prim "eoi" ]                      -- 4
example : lineOK prog = true ∧ rank prog 0 = 4 := by decide
example : lineOK [.assign "y" (.lit 1), .jmp 0] = false := by decide
end Check

/-- info: 'Arch.Stub.ends_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ends_within
/-- info: 'Arch.Stub.ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ranked

end Arch.Stub
