-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lq
import scheduler.whole4_ln

/-!
# scheduler/whole4_ls.lean

The loop's queue code IS runqueue3's, instruction for instruction
(Linear PEB-1171): the first fact of the route by which the lists'
safety of the loop and a lender together is to stand on
scheduler/runqueue3*.lean's own theorems.

scheduler/whole4.lean writes its three enqueues as runqueue3's
`enqueue` with its locals renamed, and its pick as the pick
runqueue3 has. Here that is checked of the LISTINGS, which is what
a step is a step of: each instruction of the loop's program in one
of those four stretches is the instruction of runqueue3's program
at the matching pc, its locals renamed and its jump moved by the
same distance.

    site           the loop's pcs    runqueue3's    locals
    arrival's      40 to 74          153 to 187     enqueueLocal
    drain's        100 to 134        153 to 187     enqueueLocal
    finish's       252 to 286        153 to 187     enqueueLocal
    the pick       168 to 198        19 to 49       renP

Nothing here is about a state. What it is for, and what is still to
prove, is scheduler/whole4_lq.lean's statements.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole

/-- An instruction with its locals renamed by `f` and its jump's
target mapped by `d`. Words are kept: the two programs share the
store by name. -/
def renI (f : String → String) (d : Nat → Nat) : Instr → Instr
  | .assign x e => .assign (f x) (Scheduler.Whole.Expr.ren f e)
  | .load x r => .load (f x) (Scheduler.Whole.Ref.ren f id r)
  | .store r e => .store (Scheduler.Whole.Ref.ren f id r) (Scheduler.Whole.Expr.ren f e)
  | .fetchAdd x r e => .fetchAdd (f x) (Scheduler.Whole.Ref.ren f id r) (Scheduler.Whole.Expr.ren f e)
  | .cas x r a b => .cas (f x) (Scheduler.Whole.Ref.ren f id r) (Scheduler.Whole.Expr.ren f a) (Scheduler.Whole.Expr.ren f b)
  | .xchg x r e => .xchg (f x) (Scheduler.Whole.Ref.ren f id r) (Scheduler.Whole.Expr.ren f e)
  | .choose x b => .choose (f x) (Scheduler.Whole.Expr.ren f b)
  | .br c t => .br (Scheduler.Whole.Cond.ren f c) (d t)
  | .jmp t => .jmp (d t)
  | .label s => .label s
  | .prim s => .prim s
  | .fence => .fence
  | .switch a b => .switch (Scheduler.Whole.Expr.ren f a) (Scheduler.Whole.Expr.ren f b)
  | .ctxinit t pc => .ctxinit (Scheduler.Whole.Expr.ren f t) (d pc)

/-- The loop's instruction at `w` is runqueue3's at `r`, renamed. -/
def matchAt (f : String → String) (d : Nat → Nat) (r : Nat) : Bool :=
  match RunQueue3.prog[r]?, prog[d r]? with
  | some a, some b => renI f d a == b
  | _, _ => false

/-- The three enqueues: runqueue3's 153 to 187. -/
theorem enqueue_matches :
    (List.range 35).all (fun i =>
      matchAt enqueueLocal (fun r => r - 113) (153 + i) &&
      matchAt enqueueLocal (fun r => r - 53) (153 + i) &&
      matchAt enqueueLocal (fun r => r + 99) (153 + i)) = true := by
  decide +kernel

/-- The pick: runqueue3's 19 to 49. -/
theorem pick_matches :
    (List.range 31).all (fun i => matchAt renP (fun r => r + 149) (19 + i)) = true := by
  decide +kernel

/-! ## A renamed instruction does the same

`c` runs the renamed instruction, `c'` the original. If the locals
the text uses correspond (`c.l (f x) = c'.l x` on a set `V` on which
`f` is one-to-one, the instruction naming no other local and not
the CPU's index) and the pcs correspond by `d`, the two steps make
the same change of the store, and the locals and pcs correspond
after. -/

/-- Every local an expression names is in `V`, and it does not read
the CPU's index. -/
def exprIn (V : List String) : Expr → Bool
  | .lit _ => true
  | .var x => V.contains x
  | .add a b => exprIn V a && exprIn V b
  | .mul a b => exprIn V a && exprIn V b
  | .cpu => false
  | .sym _ _ => true
  | .mod a b => exprIn V a && exprIn V b
  | .sub a b => exprIn V a && exprIn V b

def refIn (V : List String) (r : Ref) : Bool :=
  match r.idx with
  | none => true
  | some i => exprIn V i

def condIn (V : List String) : Cond → Bool
  | .tt => true
  | .eq a b => exprIn V a && exprIn V b
  | .ne a b => exprIn V a && exprIn V b
  | .lt a b => exprIn V a && exprIn V b
  | .and a b => condIn V a && condIn V b
  | .or a b => condIn V a && condIn V b

/-- An instruction of the kind the queue code has, over the locals
`V`: no context switch among them. -/
def instrIn (V : List String) : Instr → Bool
  | .assign x e => V.contains x && exprIn V e
  | .load x r => V.contains x && refIn V r
  | .store r e => refIn V r && exprIn V e
  | .fetchAdd x r e => V.contains x && refIn V r && exprIn V e
  | .cas x r a b => V.contains x && refIn V r && exprIn V a && exprIn V b
  | .xchg x r e => V.contains x && refIn V r && exprIn V e
  | .choose x b => V.contains x && exprIn V b
  | .br c _ => condIn V c
  | .jmp _ => true
  | .label _ => true
  | .prim _ => true
  | .fence => true
  | .switch _ _ => false
  | .ctxinit _ _ => false

/-- The locals correspond on `V`. -/
def Corr (f : String → String) (V : List String) (c c' : Cpu) : Prop :=
  ∀ x, x ∈ V → c.l (f x) = c'.l x

theorem expr_ren {f : String → String} {V : List String} {c c' : Cpu} (h : Corr f V c c') :
    ∀ e : Expr, exprIn V e = true → (Scheduler.Whole.Expr.ren f e).eval c = e.eval c'
  | .lit _, _ => rfl
  | .var x, hv => h x (by simpa [exprIn] using hv)
  | .add a b, hv => by
      simp only [exprIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Expr.ren, Expr.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .mul a b, hv => by
      simp only [exprIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Expr.ren, Expr.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .cpu, hv => by simp [exprIn] at hv
  | .sym _ _, _ => rfl
  | .mod a b, hv => by
      simp only [exprIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Expr.ren, Expr.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .sub a b, hv => by
      simp only [exprIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Expr.ren, Expr.eval, expr_ren h a hv.1, expr_ren h b hv.2]

theorem ref_ren {f : String → String} {V : List String} {c c' : Cpu} (h : Corr f V c c')
    (r : Ref) (hv : refIn V r = true) :
    (Scheduler.Whole.Ref.ren f id r).eval c = r.eval c' ∧
    (Scheduler.Whole.Ref.ren f id r).name = r.name := by
  refine ⟨?_, rfl⟩
  cases r with
  | mk name idx =>
    cases idx with
    | none => rfl
    | some i =>
      simp only [refIn] at hv
      simp only [Scheduler.Whole.Ref.ren, Ref.eval, Option.map_some]
      exact expr_ren h i hv

theorem cond_ren {f : String → String} {V : List String} {c c' : Cpu} (h : Corr f V c c') :
    ∀ k : Cond, condIn V k = true → (Scheduler.Whole.Cond.ren f k).eval c = k.eval c'
  | .tt, _ => rfl
  | .eq a b, hv => by
      simp only [condIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Cond.ren, Cond.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .ne a b, hv => by
      simp only [condIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Cond.ren, Cond.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .lt a b, hv => by
      simp only [condIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Cond.ren, Cond.eval, expr_ren h a hv.1, expr_ren h b hv.2]
  | .and a b, hv => by
      simp only [condIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Cond.ren, Cond.eval, cond_ren h a hv.1, cond_ren h b hv.2]
  | .or a b, hv => by
      simp only [condIn, Bool.and_eq_true] at hv
      simp only [Scheduler.Whole.Cond.ren, Cond.eval, cond_ren h a hv.1, cond_ren h b hv.2]

/-- The correspondence after both assign the same value to
corresponding locals. -/
theorem Corr.upd {f : String → String} {V : List String} {c c' : Cpu} (h : Corr f V c c')
    (inj : ∀ x, x ∈ V → ∀ y, y ∈ V → f x = f y → x = y) {x : String} (hx : x ∈ V) (v : Nat)
    (p p' : Nat) :
    Corr f V { c with pc := p, l := upd c.l (f x) v } { c' with pc := p', l := upd c'.l x v } := by
  intro y hy
  by_cases e : y = x
  · subst e; simp
  · have : f y ≠ f x := fun he => e (inj y hy x hx he)
    simp only [upd_ne _ _ _ _ this, upd_ne _ _ _ _ e]; exact h y hy

theorem Corr.pc {f : String → String} {V : List String} {c c' : Cpu} (h : Corr f V c c')
    (p p' : Nat) : Corr f V { c with pc := p } { c' with pc := p' } := h

/-- **A renamed instruction does the same.** -/
theorem exec_ren {f : String → String} {d : Nat → Nat} {V : List String}
    (inj : ∀ x, x ∈ V → ∀ y, y ∈ V → f x = f y → x = y)
    {c c' : Cpu} (h : Corr f V c c') (hpc : c.pc = d c'.pc) (hd : d (c'.pc + 1) = d c'.pc + 1)
    (g : Store) (v : Nat) (ins : Instr) (hv : instrIn V ins = true) :
    (execInstr g c v (renI f d ins)).1 = (execInstr g c' v ins).1 ∧
    Corr f V (execInstr g c v (renI f d ins)).2 (execInstr g c' v ins).2 ∧
    (execInstr g c v (renI f d ins)).2.pc = d (execInstr g c' v ins).2.pc := by
  have mem : ∀ {x : String}, V.contains x = true → x ∈ V := fun hx => by simpa using hx
  cases ins with
  | assign x e =>
    simp only [instrIn, Bool.and_eq_true] at hv
    simp only [renI, execInstr, expr_ren h e hv.2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1) _ _ _, by rw [hpc, hd]⟩
  | load x r =>
    simp only [instrIn, Bool.and_eq_true] at hv
    obtain ⟨e1, e2⟩ := ref_ren h r hv.2
    simp only [renI, execInstr, e1, e2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1) _ _ _, by rw [hpc, hd]⟩
  | store r e =>
    simp only [instrIn, Bool.and_eq_true] at hv
    obtain ⟨e1, e2⟩ := ref_ren h r hv.1
    simp only [renI, execInstr, e1, e2, expr_ren h e hv.2]
    exact ⟨by first | trivial | rfl, h.pc _ _, by rw [hpc, hd]⟩
  | fetchAdd x r e =>
    simp only [instrIn, Bool.and_eq_true] at hv
    obtain ⟨e1, e2⟩ := ref_ren h r hv.1.2
    simp only [renI, execInstr, e1, e2, expr_ren h e hv.2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1.1) _ _ _, by rw [hpc, hd]⟩
  | cas x r a b =>
    simp only [instrIn, Bool.and_eq_true] at hv
    obtain ⟨e1, e2⟩ := ref_ren h r hv.1.1.2
    simp only [renI, execInstr, e1, e2, expr_ren h a hv.1.2, expr_ren h b hv.2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1.1.1) _ _ _, by rw [hpc, hd]⟩
  | xchg x r e =>
    simp only [instrIn, Bool.and_eq_true] at hv
    obtain ⟨e1, e2⟩ := ref_ren h r hv.1.2
    simp only [renI, execInstr, e1, e2, expr_ren h e hv.2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1.1) _ _ _, by rw [hpc, hd]⟩
  | choose x b =>
    simp only [instrIn, Bool.and_eq_true] at hv
    simp only [renI, execInstr, expr_ren h b hv.2]
    exact ⟨by first | trivial | rfl, h.upd inj (mem hv.1) _ _ _, by rw [hpc, hd]⟩
  | br k t =>
    simp only [instrIn] at hv
    simp only [renI, execInstr, cond_ren h k hv]
    refine ⟨by first | trivial | rfl, h.pc _ _, ?_⟩
    show (if k.eval c' = true then c.pc + 1 else d t) = d (if k.eval c' = true then c'.pc + 1 else t)
    split <;> simp [hpc, hd]
  | jmp t => exact ⟨by first | trivial | rfl, h.pc _ _, rfl⟩
  | label _ => exact ⟨by first | trivial | rfl, h.pc _ _, by simp only [renI, execInstr]; rw [hpc, hd]⟩
  | prim _ => exact ⟨by first | trivial | rfl, h.pc _ _, by simp only [renI, execInstr]; rw [hpc, hd]⟩
  | fence => exact ⟨by first | trivial | rfl, h.pc _ _, by simp only [renI, execInstr]; rw [hpc, hd]⟩
  | switch _ _ => simp [instrIn] at hv
  | ctxinit _ _ => simp [instrIn] at hv

/-- info: 'Scheduler.Whole4.exec_ren' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exec_ren

/-! ## In step: a stretch of the loop's text against runqueue3's

A CPU of the loop inside one of the four stretches, and a CPU of
runqueue3's program at the matching pc with corresponding locals,
on one store: a step of each makes the same store, and they
correspond after. So whatever runqueue3's theorems say of the store
after its CPU's step (`RunQueue3.inv_step` first) they say of the
store after the loop's. -/

/-- The stretch of `len` instructions from runqueue3's `lo` matches
the loop's at `d`, and names only the locals `V`. -/
def stretchOK (f : String → String) (d : Nat → Nat) (V : List String) (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    match RunQueue3.prog[lo + i]?, prog[d (lo + i)]? with
    | some a, some b => renI f d a == b && instrIn V a
    | _, _ => false

theorem instrIn_plain {V : List String} {ins : Instr} (h : instrIn V ins = true) :
    ins.plain = true := by
  cases ins <;> first | rfl | simp [instrIn] at h

theorem renI_plain (f : String → String) (d : Nat → Nat) {ins : Instr} (h : ins.plain = true) :
    (renI f d ins).plain = true := by
  cases ins <;> first | rfl | simp [Instr.plain] at h

/-- **A step in a matched stretch is the same step.** `s` is the
loop's system and `S` runqueue3's, of any sizes, on one store. -/
theorem lockstep {n N : Nat} {f : String → String} {d : Nat → Nat} {V : List String} {lo len : Nat}
    (ok : stretchOK f d V lo len = true)
    (inj : ∀ x, x ∈ V → ∀ y, y ∈ V → f x = f y → x = y)
    (hd : ∀ p, lo ≤ p → p < lo + len → d (p + 1) = d p + 1)
    (s : Sys n) (S : Sys N) (k : Fin n) (i : Fin N) (v : Nat) (hg : S.g = s.g)
    (hlo : lo ≤ (S.cpu i).pc) (hhi : (S.cpu i).pc < lo + len)
    (hpc : (s.cpu k).pc = d (S.cpu i).pc) (hc : Corr f V (s.cpu k) (S.cpu i)) :
    (step RunQueue3.prog S i v).g = (step prog s k v).g ∧
    Corr f V ((step prog s k v).cpu k) ((step RunQueue3.prog S i v).cpu i) ∧
    ((step prog s k v).cpu k).pc = d ((step RunQueue3.prog S i v).cpu i).pc := by
  have hall := List.all_eq_true.1 ok ((S.cpu i).pc - lo) (List.mem_range.2 (by omega))
  rw [show lo + ((S.cpu i).pc - lo) = (S.cpu i).pc by omega] at hall
  rcases ha : RunQueue3.prog[(S.cpu i).pc]? with _ | a
  · rw [ha] at hall; simp at hall
  rcases hb : prog[d (S.cpu i).pc]? with _ | b
  · rw [ha, hb] at hall; simp at hall
  rw [ha, hb] at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hm, hin⟩ := hall
  have pa := instrIn_plain hin
  have hb' : prog[(s.cpu k).pc]? = some (renI f d a) := by rw [hpc, hb, hm]
  have pb := renI_plain f d pa
  have e := exec_ren inj hc hpc (hd _ hlo hhi) s.g v a hin
  rw [step_plain ha pa, step_plain hb' pb]
  simp only [upd_same, hg]
  exact ⟨e.1.symm, e.2.1, e.2.2⟩

/-- The enqueue's locals in runqueue3's text. -/
def EV : List String := ["t", "q", "tk", "sv", "bs", "sq", "bk", "ln", "p", "i", "hh", "tl", "_"]
/-- The pick's. -/
def PV : List String := ["t", "q", "tk", "sv", "p", "i", "lvl", "nx", "old", "lw", "_"]

theorem enqueueLocal_inj : ∀ x, x ∈ EV → ∀ y, y ∈ EV → enqueueLocal x = enqueueLocal y → x = y := by
  decide
theorem renP_inj : ∀ x, x ∈ PV → ∀ y, y ∈ PV → renP x = renP y → x = y := by decide

theorem siteA_ok : stretchOK enqueueLocal (fun r => r - 113) EV 153 35 = true := by decide +kernel
theorem siteB_ok : stretchOK enqueueLocal (fun r => r - 53) EV 153 35 = true := by decide +kernel
theorem siteC_ok : stretchOK enqueueLocal (fun r => r + 99) EV 153 35 = true := by decide +kernel
theorem pick_ok : stretchOK renP (fun r => r + 149) PV 19 31 = true := by decide +kernel

/-- **The arrival's enqueue, in step with runqueue3's, keeps
runqueue3's invariant of the store**: a CPU of the loop at the
arrival's enqueue (40 to 74) and a CPU of runqueue3's program 113
ahead with corresponding locals, on one store on which runqueue3's
invariant holds. After the loop's step the invariant holds of
runqueue3's system stepped likewise, and that system's store is the
loop's new store. The other two sites and the pick are the same
statement with their own table. -/
theorem siteA_keeps {n N : Nat} (s : Sys n) (S : Sys N) (k : Fin n) (i : Fin N) (v : Nat)
    (hg : S.g = s.g) (inv : RunQueue3.InvL S)
    (hlo : 153 ≤ (S.cpu i).pc) (hhi : (S.cpu i).pc ≤ 187)
    (hpc : (s.cpu k).pc = (S.cpu i).pc - 113) (hc : Corr enqueueLocal EV (s.cpu k) (S.cpu i)) :
    RunQueue3.InvL (step RunQueue3.prog S i v) ∧
    (step RunQueue3.prog S i v).g = (step prog s k v).g ∧
    Corr enqueueLocal EV ((step prog s k v).cpu k) ((step RunQueue3.prog S i v).cpu i) ∧
    ((step prog s k v).cpu k).pc = ((step RunQueue3.prog S i v).cpu i).pc - 113 := by
  have h := lockstep siteA_ok enqueueLocal_inj (fun p h1 _ => by omega) s S k i v hg hlo (by omega)
    hpc hc
  exact ⟨RunQueue3.invl_step S i v inv, h.1, h.2.1, h.2.2⟩

/-- info: 'Scheduler.Whole4.siteA_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms siteA_keeps

end Scheduler.Whole4
