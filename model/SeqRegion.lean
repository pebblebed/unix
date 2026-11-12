-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# model/SeqRegion.lean

A sequential run inside a lock's section, among other CPUs
(model/Seq.lean has the run; HACKING.md, recipes 13 and 15).

A region is a set of pcs `inS` with one exit `hi`. It is `closed`
when every instruction in it is of the sequential fragment, loads and
stores no word of the names `D` (the words CPUs outside the section may write),
assigns none of the locals `K` (the lock's own), and goes only to the
region or to the exit: a check on the program's text, by `decide`.
Then, of a CPU in the region:

* `fstep_reg`: a step leaves it in the region or at the exit, with
  the locals `K` and its index as they were;
* `fstep_congr`, `frun_congr`: the run does not read `D`, so in a
  memory that differs only there it is the same run, to a memory that
  differs only there. A step of another CPU that writes only `D`
  therefore leaves a run standing, which is all a module needs to
  carry "from here this CPU, alone, reaches the release with the
  structure well formed" across every interleaving;
* `follows`: and that run is what happens. In every state the system
  reaches while the CPU is in the region, the CPU is where some number
  of the run's steps put it and memory is what they made it, but for
  `D`; once it has left, it left through the run's last state.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model
namespace Seq

/-- `g2` is `g` but for the words named in `D`. -/
def AgreeOff (D : String → Bool) (g g2 : Store) : Prop := ∀ x i, D x = false → g2 x i = g x i

theorem AgreeOff.refl (D : String → Bool) (g : Store) : AgreeOff D g g := fun _ _ _ => rfl

/-- An instruction a closed region may hold at `p`. -/
def regOK (D K : String → Bool) (inS : Nat → Bool) (hi p : Nat) : Instr → Bool
  | .assign x _ => !K x && (inS (p + 1) || p + 1 == hi)
  | .load x r => !K x && !D r.name && (inS (p + 1) || p + 1 == hi)
  | .store r _ => !D r.name && (inS (p + 1) || p + 1 == hi)
  | .br _ t => (inS (p + 1) || p + 1 == hi) && (inS t || t == hi)
  | .jmp t => inS t || t == hi
  | .label _ | .prim _ => inS (p + 1) || p + 1 == hi
  | _ => false

/-- Every instruction of the region is one it may hold. -/
def closed (prog : List Instr) (D K : String → Bool) (inS : Nat → Bool) (hi : Nat) : Bool :=
  (List.range prog.length).all fun p =>
    !inS p || (match prog[p]? with
      | some ins => regOK D K inS hi p ins
      | none => false)

variable {B : Bounds} {prog : List Instr} {D K : String → Bool} {inS : Nat → Bool} {hi : Nat}

theorem closed_at (hc : closed prog D K inS hi = true) {p : Nat} {ins : Instr}
    (hp : inS p = true) (hi' : prog[p]? = some ins) : regOK D K inS hi p ins = true := by
  have hlt : p < prog.length := by
    cases h : decide (p < prog.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have : prog.length ≤ p := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none this] at hi'; cases hi'
  have := (List.all_eq_true.1 hc) p (List.mem_range.2 hlt)
  simp [hp, hi'] at this
  exact this

/-- What a step of a CPU in the region gives. -/
theorem fstep_inv {g : Store} {c : Cpu} {r : Store × Cpu} (h : fstep B prog g c = some r) :
    ∃ ins, prog[c.pc]? = some ins ∧ okInstr B c ins = true ∧ r = execInstr g c 0 ins := by
  unfold fstep at h
  cases hi' : prog[c.pc]? with
  | none => simp [hi'] at h
  | some ins =>
    simp only [hi'] at h
    by_cases hs : okInstr B c ins = true
    · simp only [hs, ite_true, Option.some.injEq] at h
      exact ⟨ins, rfl, hs, h.symm⟩
    · simp [hs] at h

theorem fstep_reg (hc : closed prog D K inS hi = true) {g : Store} {c : Cpu} {r : Store × Cpu}
    (hp : inS c.pc = true) (h : fstep B prog g c = some r) :
    (inS r.2.pc = true ∨ r.2.pc = hi) ∧ (∀ x, K x = true → r.2.l x = c.l x) ∧ r.2.id = c.id ∧
      AgreeOff (fun x => !D x) g r.1 := by
  obtain ⟨ins, hi', _, rfl⟩ := fstep_inv h
  have hr := closed_at hc hp hi'
  cases ins <;> simp [regOK] at hr <;> simp [execInstr, upd_apply, AgreeOff]
  case assign x e =>
    exact ⟨hr.2, fun y hy hxy => by rw [hxy] at hy; rw [hy] at hr; exact absurd hr.1 (by simp)⟩
  case load x rf =>
    exact ⟨hr.2, fun y hy hxy => by rw [hxy] at hy; rw [hy] at hr; exact absurd hr.1.1 (by simp)⟩
  case store rf e =>
    refine ⟨hr.2, ?_⟩
    intro x i hx hn
    rw [hn, hr.1] at hx
    cases hx
  case br cnd t =>
    split
    · exact hr.1
    · exact hr.2
  case jmp t => exact hr
  case label nm => exact hr
  case prim nm => exact hr

theorem fstep_congr (hc : closed prog D K inS hi = true) {g g2 : Store} {c : Cpu}
    {r : Store × Cpu} (hp : inS c.pc = true) (ha : AgreeOff D g g2)
    (h : fstep B prog g c = some r) :
    ∃ r2, fstep B prog g2 c = some r2 ∧ r2.2 = r.2 ∧ AgreeOff D r.1 r2.1 := by
  obtain ⟨ins, hi', hok, rfl⟩ := fstep_inv h
  have hr := closed_at hc hp hi'
  refine ⟨execInstr g2 c 0 ins, by simp [fstep, hi', hok], ?_, ?_⟩
  · cases ins <;> simp [regOK] at hr <;> simp [execInstr]
    case load x rf => rw [ha _ _ hr.1.2]
  · cases ins <;> simp [regOK] at hr <;> simp only [execInstr] <;> try exact ha
    case store rf e =>
      intro x i hx
      simp only [Store.set_def]
      rw [ha x i hx]

/-- A list that is the program's from `base` sits there. -/
theorem emb_of_eq {base : Nat} {code : List Instr}
    (h : (prog.drop base).take code.length = code) : Emb prog base code := by
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop] at this
  exact this

/-- A triple, proved state by state. -/
theorem Tr.pt {id N : Nat} {P Q : Store → Loc → Prop} {s : Stmt}
    (h : ∀ g l, P g l → ∃ P' : Store → Loc → Prop, P' g l ∧ Tr B id N P' s Q) : Tr B id N P s Q :=
  fun g l hp => let ⟨_, hp', ht⟩ := h g l hp; ht g l hp'

/-- The run of a CPU in the region, in a memory that differs only in
`D`: the same steps to the same CPU, the memories differing only in
`D`. `hexit`: the exit is not an instruction of the fragment, so a
run that reaches it has ended. -/
theorem frun_congr (hc : closed prog D K inS hi = true)
    (hexit : ∀ g c, c.pc = hi → fstep B prog g c = none) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu} {g' : Store} {c' : Cpu},
      (inS c.pc = true ∨ c.pc = hi) → AgreeOff D g g2 → frun B prog m g c = some (g', c') →
      ∃ g2', frun B prog m g2 c = some (g2', c') ∧ AgreeOff D g' g2'
  | 0, g, g2, c, g', c', _, ha, h => by
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨g2, rfl, ha⟩
  | m + 1, g, g2, c, g', c', hp, ha, h => by
    unfold frun at h
    cases hs : fstep B prog g c with
    | none => simp [hs] at h
    | some r =>
      simp only [hs] at h
      rcases hp with hp | hp
      · obtain ⟨r2, hs2, hc2, ha2⟩ := fstep_congr hc hp ha hs
        obtain ⟨g2', h2, ha'⟩ := frun_congr hc hexit ((fstep_reg (B := B) hc hp hs).1) ha2 h
        refine ⟨g2', ?_, ha'⟩
        unfold frun; simp only [hs2]; rw [hc2]; exact h2
      · rw [hexit g c hp] at hs; cases hs

/-- A run of at least one step is a step and the rest. -/
theorem frun_succ {m : Nat} {g : Store} {c : Cpu} {r : Store × Cpu}
    (h : frun B prog (m + 1) g c = some r) :
    ∃ r1, fstep B prog g c = some r1 ∧ frun B prog m r1.1 r1.2 = some r := by
  unfold frun at h
  cases hs : fstep B prog g c with
  | none => simp [hs] at h
  | some r1 => exact ⟨r1, rfl, by simpa [hs] using h⟩

/-- An instruction that writes memory only at the names `D`. -/
def writesD (D : String → Bool) : Option Instr → Bool
  | some (.store r _) => D r.name
  | some (.xchg _ r _) => D r.name
  | some (.cas _ r _ _) => D r.name
  | some (.fetchAdd _ r _) => D r.name
  | _ => true

/-- A step at such an instruction leaves every other word as it was. -/
theorem step_writesD {n : Nat} {s : Sys n} {j : Fin n} (v : Nat)
    (h : writesD D prog[(s.cpu j).pc]? = true) : AgreeOff D s.g (step prog s j v).g := by
  intro x i hx
  unfold step
  cases hi' : prog[(s.cpu j).pc]? with
  | none => rfl
  | some ins =>
    rw [hi'] at h
    cases ins <;> simp only [writesD] at h <;> simp only [execInstr] <;> try rfl
    case store r e =>
      have hne : x ≠ r.name := fun e => by rw [e, h] at hx; cases hx
      simp [Store.set_def, hne]
    case xchg y r e =>
      have hne : x ≠ r.name := fun e => by rw [e, h] at hx; cases hx
      simp [Store.set_def, hne]
    case fetchAdd y r e =>
      have hne : x ≠ r.name := fun e => by rw [e, h] at hx; cases hx
      simp [Store.set_def, hne]
    case cas y r a b =>
      have hne : x ≠ r.name := fun e => by rw [e, h] at hx; cases hx
      split <;> simp [Store.set_def, hne]

/-! ## The run is what happens -/

theorem AgreeOff.trans {a b c : Store} (h1 : AgreeOff D a b) (h2 : AgreeOff D b c) :
    AgreeOff D a c := fun x i hx => (h2 x i hx).trans (h1 x i hx)

/-- A run of `a + b` steps is one of `a` and one of `b`. -/
theorem frun_split : ∀ {a b : Nat} {g : Store} {c : Cpu} {r : Store × Cpu},
    frun B prog (a + b) g c = some r →
    ∃ r1, frun B prog a g c = some r1 ∧ frun B prog b r1.1 r1.2 = some r
  | 0, b, g, c, r, h => ⟨(g, c), rfl, by simpa using h⟩
  | a + 1, b, g, c, r, h => by
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at h
    obtain ⟨r1, hs, hr⟩ := frun_succ h
    obtain ⟨r2, h2, h3⟩ := frun_split hr
    exact ⟨r2, by unfold frun; simp only [hs]; exact h2, h3⟩

/-- A run and one more step. -/
theorem frun_snoc {m : Nat} {g : Store} {c : Cpu} {r1 r : Store × Cpu}
    (h : frun B prog m g c = some r1) (hs : fstep B prog r1.1 r1.2 = some r) :
    frun B prog (m + 1) g c = some r :=
  frun_add (g1 := r1.1) (c1 := r1.2) h (by simp [frun, hs])

/-- A run from the region stays in it or is at its exit. -/
theorem frun_reg (hc : closed prog D K inS hi = true)
    (hexit : ∀ g c, c.pc = hi → fstep B prog g c = none) :
    ∀ {m : Nat} {g : Store} {c : Cpu} {r : Store × Cpu},
      (inS c.pc = true ∨ c.pc = hi) → frun B prog m g c = some r →
      (inS r.2.pc = true ∨ r.2.pc = hi)
  | 0, g, c, r, hp, h => by
    simp only [frun, Option.some.injEq] at h
    subst h; exact hp
  | m + 1, g, c, r, hp, h => by
    obtain ⟨r1, hs, hr⟩ := frun_succ h
    rcases hp with hp | hp
    · exact frun_reg hc hexit (fstep_reg hc hp hs).1 hr
    · rw [hexit g c hp] at hs; cases hs

/-- A run that is at the exit has no more steps. -/
theorem frun_exit (hexit : ∀ g c, c.pc = hi → fstep B prog g c = none) {m : Nat} {g : Store}
    {c : Cpu} {r : Store × Cpu} (hp : c.pc = hi) (h : frun B prog m g c = some r) :
    r = (g, c) := by
  cases m with
  | zero => simpa [frun] using h.symm
  | succ m =>
    obtain ⟨r1, hs, _⟩ := frun_succ h
    rw [hexit g c hp] at hs; cases hs

/-- Another CPU's step leaves this one as it was. -/
theorem step_other {n : Nat} (s : Sys n) {j k : Fin n} (v : Nat) (hjk : j ≠ k) :
    (step prog s j v).cpu k = s.cpu k := by
  have hkj : k ≠ j := fun e => hjk e.symm
  unfold step
  split <;> simp [upd_apply, hkj]

/-- The run is what happens. Let CPU `k` be in a closed region from
which, alone, it reaches the exit in `m` steps, in a system with an
invariant `I` under which no other CPU, while `k` is in the region,
is at an instruction that writes a word outside `D`. Then in every
state `t` the system reaches from there, whatever the other CPUs did
in between: either `k` is where `i` steps of that run put it, with
memory what those steps made it but for `D`; or `k` passed through
the run's last state, exactly, memory the run's last but for `D`. -/
theorem follows {n : Nat} {I : Sys n → Prop} {k : Fin n}
    (hc : closed prog D K inS hi = true)
    (hexit : ∀ g c, c.pc = hi → fstep B prog g c = none)
    (hI : ∀ s j v, I s → I (step prog s j v))
    (hout : ∀ s j, I s → inS (s.cpu k).pc = true → j ≠ k →
      writesD D prog[(s.cpu j).pc]? = true)
    {s : Sys n} {m : Nat} {g' : Store} {c' : Cpu}
    (hs : I s) (hS : inS (s.cpu k).pc = true ∨ (s.cpu k).pc = hi)
    (hr : frun B prog m s.g (s.cpu k) = some (g', c')) (hc' : c'.pc = hi)
    {t : Sys n} (ht : Reach prog s t) :
    I t ∧
    ((∃ i gi, i ≤ m ∧ frun B prog i s.g (s.cpu k) = some (gi, t.cpu k) ∧ AgreeOff D gi t.g) ∨
     (∃ u, Reach prog s u ∧ Reach prog u t ∧ u.cpu k = c' ∧ AgreeOff D g' u.g)) := by
  induction ht with
  | refl => exact ⟨hs, Or.inl ⟨0, s.g, Nat.zero_le _, rfl, AgreeOff.refl _ _⟩⟩
  | @next t j v htr ih =>
    obtain ⟨hIt, ih⟩ := ih
    refine ⟨hI _ j v hIt, ?_⟩
    rcases ih with ⟨i, gi, hle, hfi, ha⟩ | ⟨u, hsu, hut, hu, hau⟩
    · -- the rest of the run from where `k` is
      have hrest : frun B prog (m - i) gi (t.cpu k) = some (g', c') := by
        have e : m = i + (m - i) := by omega
        rw [e] at hr
        obtain ⟨r1, h1, h2⟩ := frun_split hr
        rw [hfi] at h1
        cases h1; exact h2
      have hreg := frun_reg hc hexit hS hfi
      by_cases hx : (t.cpu k).pc = hi
      · -- at the exit: the run is over
        have e := frun_exit hexit hx hrest
        simp only [Prod.mk.injEq] at e
        exact Or.inr ⟨t, htr, (Reach.refl).next j v, e.2.symm,
          by rw [e.1]; exact ha⟩
      · have hin : inS (t.cpu k).pc = true := hreg.resolve_right hx
        by_cases hjk : j = k
        · subst hjk
          have hlt : m - i ≠ 0 := by
            intro h0
            rw [h0] at hrest
            simp only [frun, Option.some.injEq, Prod.mk.injEq] at hrest
            exact hx (by rw [hrest.2]; exact hc')
          obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hlt
          rw [hp] at hrest
          obtain ⟨r1, hs1, _⟩ := frun_succ hrest
          obtain ⟨r2, hs2, hc2, ha2⟩ := fstep_congr hc hin ha hs1
          rw [fstep_step hs2 v]
          refine Or.inl ⟨i + 1, r1.1, by omega, ?_, ha2⟩
          have : frun B prog (i + 1) s.g (s.cpu j) = some r1 := frun_snoc hfi hs1
          simpa [upd_apply, hc2] using this
        · refine Or.inl ⟨i, gi, hle, ?_, ha.trans (step_writesD v (hout t j hIt hin hjk))⟩
          rw [step_other t v hjk]; exact hfi
    · exact Or.inr ⟨u, hsu, hut.next j v, hu, hau⟩

/-! ## A region as the program's first instructions -/

/-- A step of the program cut short is a step of the program. -/
theorem fstep_take {N : Nat} {g : Store} {c : Cpu} {r : Store × Cpu}
    (h : fstep B (prog.take N) g c = some r) : fstep B prog g c = some r := by
  unfold fstep at h ⊢
  cases hi' : (prog.take N)[c.pc]? with
  | none => simp [hi'] at h
  | some ins =>
    have : prog[c.pc]? = some ins := by
      rw [List.getElem?_take] at hi'
      split at hi'
      · exact hi'
      · cases hi'
    simpa [hi', this] using h

/-- Past its end the program cut short does not step: a region that
is the first `N` instructions has its exit there, whatever the whole
program holds at `N`. -/
theorem fstep_cut {N : Nat} (g : Store) (c : Cpu) (hp : c.pc = N) :
    fstep B (prog.take N) g c = none := by
  unfold fstep
  rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- A run in the region leaves the locals `K` as they were. -/
theorem frun_keep (hc : closed prog D K inS hi = true)
    (hexit : ∀ g c, c.pc = hi → fstep B prog g c = none) :
    ∀ {m : Nat} {g : Store} {c : Cpu} {r : Store × Cpu},
      (inS c.pc = true ∨ c.pc = hi) → frun B prog m g c = some r →
      ∀ x, K x = true → r.2.l x = c.l x
  | 0, g, c, r, _, h => by
    simp only [frun, Option.some.injEq] at h
    subst h; intro _ _; rfl
  | m + 1, g, c, r, hp, h => by
    obtain ⟨r1, hs, hr⟩ := frun_succ h
    rcases hp with hp | hp
    · intro x hx
      have h1 := fstep_reg hc hp hs
      rw [frun_keep hc hexit h1.1 hr x hx, h1.2.1 x hx]
    · rw [hexit g c hp] at hs; cases hs

/-! ## A statement that names no word of a set -/

/-- `s` loads and stores no word named in `D`. -/
def noName (D : String → Bool) : Stmt → Bool
  | .seq a b => noName D a && noName D b
  | .load _ r | .store r _ => !D r.name
  | .ite _ t e => noName D t && noName D e
  | .«while» _ b | .call _ b | .ghost b | .block b => noName D b
  | .skip | .assign _ _ | .label _ | .prim _ => true
  | _ => false

/-- Such a statement leaves those words as they were, and runs the
same in a memory that differs only there: the same instructions, the
same locals, the memories differing only there. -/
theorem Exec.off {id : Nat} (D : String → Bool) {s : Stmt} {g : Store} {l : Loc} {g' : Store}
    {l' : Loc} {m : Nat} (h : Exec B id s g l g' l' m) : noName D s = true →
    (∀ x i, D x = true → g' x i = g x i) ∧
    ∀ g2, AgreeOff D g g2 → ∃ g2', Exec B id s g2 l g2' l' m ∧ AgreeOff D g' g2' := by
  induction h with
  | skip => exact fun _ => ⟨fun _ _ _ => rfl, fun g2 ha => ⟨g2, .skip, ha⟩⟩
  | seq _ _ ih1 ih2 =>
    intro hn
    simp only [noName, Bool.and_eq_true] at hn
    obtain ⟨f1, c1⟩ := ih1 hn.1
    obtain ⟨f2, c2⟩ := ih2 hn.2
    refine ⟨fun x i hx => (f2 x i hx).trans (f1 x i hx), fun g2 ha => ?_⟩
    obtain ⟨ga, ea, haa⟩ := c1 g2 ha
    obtain ⟨gb, eb, hab⟩ := c2 ga haa
    exact ⟨gb, .seq ea eb, hab⟩
  | assign => exact fun _ => ⟨fun _ _ _ => rfl, fun g2 ha => ⟨g2, .assign, ha⟩⟩
  | @load x r g l hb =>
    intro hn
    simp only [noName, Bool.not_eq_true'] at hn
    refine ⟨fun _ _ _ => rfl, fun g2 ha => ?_⟩
    have e := ha r.name (r.eval ⟨0, id, l⟩) hn
    rw [← e]
    exact ⟨g2, .load hb, ha⟩
  | @store r e g l hb =>
    intro hn
    simp only [noName, Bool.not_eq_true'] at hn
    refine ⟨fun x i hx => ?_, fun g2 ha => ⟨_, .store hb, fun x i hx => ?_⟩⟩
    · have hne : x ≠ r.name := fun e => by rw [e, hn] at hx; cases hx
      simp [Store.set_def, hne]
    · simp only [Store.set_def]; rw [ha x i hx]
  | iteT hc _ ih =>
    intro hn
    simp only [noName, Bool.and_eq_true] at hn
    obtain ⟨f, c⟩ := ih hn.1
    exact ⟨f, fun g2 ha => let ⟨g2', e, ha'⟩ := c g2 ha; ⟨g2', .iteT hc e, ha'⟩⟩
  | iteF hc _ ih =>
    intro hn
    simp only [noName, Bool.and_eq_true] at hn
    obtain ⟨f, c⟩ := ih hn.2
    exact ⟨f, fun g2 ha => let ⟨g2', e, ha'⟩ := c g2 ha; ⟨g2', .iteF hc e, ha'⟩⟩
  | whileT hc _ _ ih1 ih2 =>
    intro hn
    obtain ⟨f1, c1⟩ := ih1 (by simpa [noName] using hn)
    obtain ⟨f2, c2⟩ := ih2 hn
    refine ⟨fun x i hx => (f2 x i hx).trans (f1 x i hx), fun g2 ha => ?_⟩
    obtain ⟨ga, ea, haa⟩ := c1 g2 ha
    obtain ⟨gb, eb, hab⟩ := c2 ga haa
    exact ⟨gb, .whileT hc ea eb, hab⟩
  | whileF hc => exact fun _ => ⟨fun _ _ _ => rfl, fun g2 ha => ⟨g2, .whileF hc, ha⟩⟩
  | label => exact fun _ => ⟨fun _ _ _ => rfl, fun g2 ha => ⟨g2, .label, ha⟩⟩
  | prim => exact fun _ => ⟨fun _ _ _ => rfl, fun g2 ha => ⟨g2, .prim, ha⟩⟩
  | call _ ih =>
    intro hn
    obtain ⟨f, c⟩ := ih (by simpa [noName] using hn)
    exact ⟨f, fun g2 ha => let ⟨g2', e, ha'⟩ := c g2 ha; ⟨g2', .call e, ha'⟩⟩
  | ghost _ ih =>
    intro hn
    obtain ⟨f, c⟩ := ih (by simpa [noName] using hn)
    exact ⟨f, fun g2 ha => let ⟨g2', e, ha'⟩ := c g2 ha; ⟨g2', .ghost e, ha'⟩⟩
  | block _ ih =>
    intro hn
    obtain ⟨f, c⟩ := ih (by simpa [noName] using hn)
    exact ⟨f, fun g2 ha => let ⟨g2', e, ha'⟩ := c g2 ha; ⟨g2', .block e, ha'⟩⟩

end Seq
end Model
