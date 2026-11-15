-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.kva_region_step

/-!
# vm/kva_region_count.lean

The region allocator's count of free pages, `nfree` (the C's
`kva_region_free_pages`, which the boot harness prints), over the
program of vm/kva_region.lean.

Over the C's runs. The pool-empty path's primitive,
`kva_region_bad_pool` (pc 135, `bad_pool_at`), does not return in the
C (vm/kva_region_prims.h); the model lets it fall through with the
run dropped, and the free then adds the run's pages to `nfree` all
the same, so after it the count overstates the free list by the
pages dropped (vm/kva_region_sim.py checks that on the model's runs,
and that the equation below fails on them). Those states are not the
C's. `CReach` is the model's runs from `init n` in which no CPU steps
from pc 135: every state the C reaches is one, and every one is
reachable (`CReach.reach`), so every theorem of `Reach` holds there.

What is proved, of every `CReach` state, for any number of CPUs:

* `count_is_sum`: with no CPU inside a section's body (the existing
  `critBody`), `nfree` is the sum of `np[e]` over the free extents,
  the chain from `head` (`extents_merged`'s list; there is one).
* `count_in_section`: a CPU inside a body, run alone by its
  section's own instructions, reaches its release with `nfree` the
  free list's pages again, or stops at pc 135. That is the general
  form in the shape of HACKING.md's recipe 13, a run from here to the
  release, not a difference of the two written by pc;
  `count_is_sum` is it at the release.
* `count_no_wrap`: at alloc's subtraction (pc 65, `nfree := fp -
  npages`), `npages <= fp`, so the model's natural-number subtraction
  is the C's, which does not wrap there.

How. `CInv` sits over vm/kva_region_step.lean's `Inv`, as
concurrency/adaptive_live.lean's `Live` over its `Inv`: its step
theorem assumes `Inv` of the state before the step. It says of a CPU
in a body that its run reaches `Done` (the release with the count
right, or pc 135) with `NW`, the subtraction's fact, at every state
on the way (`WpA`, `Wp` with a fact of each state), and with no CPU in
a body that the count is right now. There is no case on the pc. A
step inside a body is its run's first; a step outside every body
writes none of the allocator's words and enters a body only at the
three spins' exits, which the program text says (`shapeOK`, by
`decide +kernel`), so another CPU's run stands (`WpA.congr`); and at
an entry the section's run is computed from `Stable` and the count:
donate's and free's by the `Wp` theorems of vm/kva_region_inv.lean's
shape (their walks and checks are those theorems), carried to `WpA`
by the window their pcs stay in (`winOK`), alloc's walk re-run with
`NW` at each step. Each outcome closes by one lemma on the memory it
leaves (`count_donate`, `count_alloc_low`, `_head`, `_mid`,
`count_free_both`, `_below`, `_above`, `_head`, `_mid`), from what
`Stable` already carries: the lists as chains with no record twice,
so a written record is on one place of the free list or on none.

Assumptions beyond the model: those of vm/kva_region.lean. The
semantics is sequentially consistent. vm/kva_region_tso.lean gives
a TSO state's drained view as `Reach`-able, not as `CReach`-able, so
the count's x86-TSO form is not stated here.
Not proved: the free path's `fp + npages` below 2^64. Conservation
is now vm/kva_region_pool.lean's `area_covered` (the free extents and
the outstanding runs cover the area; with disjointness, a
partition); that the count is therefore at most KVA_PAGES is not
derived from it, still owed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- omega over a page's 4096 bytes runs deeper than the default
set_option maxRecDepth 20000

namespace VM.KvaRegion
open Model

variable {n : Nat}

/-! ## The C's runs -/

/-- The pc of the pool-empty path's primitive, which does not return
in the C. -/
def BAD_POOL : Nat := 135

theorem bad_pool_at : prog[BAD_POOL]? = some (.prim "kva_region_bad_pool") := at_135

/-- The states the C reaches: the model's runs from `init n` in which
no CPU steps from the pool-empty primitive. -/
inductive CReach : Sys n → Prop
  | refl : CReach (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) :
      CReach s → (s.cpu k).pc ≠ BAD_POOL → CReach (step prog s k v)

theorem CReach.reach {s : Sys n} (h : CReach s) : Reach prog (init n) s := by
  induction h with
  | refl => exact .refl
  | next k v _ _ ih => exact .next k v ih

/-! ## The count -/

/-- The pages of a list of extents. -/
def npSum (g : Store) (L : List Nat) : Nat := (L.map (g "np")).sum

@[simp] theorem npSum_nil (g : Store) : npSum g [] = 0 := rfl
@[simp] theorem npSum_cons (g : Store) (e : Nat) (L : List Nat) :
    npSum g (e :: L) = g "np" e + npSum g L := by simp [npSum]
@[simp] theorem npSum_append (g : Store) (A B : List Nat) :
    npSum g (A ++ B) = npSum g A + npSum g B := by simp [npSum]

theorem npSum_frame {g g' : Store} {L : List Nat} (h : ∀ a, a ∈ L → g' "np" a = g "np" a) :
    npSum g' L = npSum g L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [npSum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem le_npSum {g : Store} {L : List Nat} {e : Nat} (h : e ∈ L) : g "np" e ≤ npSum g L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp only [npSum_cons]; omega

/-- `nfree` is the pages of the free list: of the chain from `head`,
whichever it is (`Chain.unique`). -/
def Counted (g : Store) : Prop :=
  ∀ L, Chain (Nxt g) (g "head" 0) L → g "nfree" 0 = npSum g L

theorem Counted.of_chain {g : Store} {L : List Nat} (hc : Chain (Nxt g) (g "head" 0) L)
    (he : g "nfree" 0 = npSum g L) : Counted g := by
  intro L' hc'
  obtain rfl := Chain.unique (R := Nxt g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc' hc
  exact he

theorem Counted.agree {g g2 : Store} (h : Counted g) (ha : Agree g g2) : Counted g2 := by
  intro L hc
  have hc' : Chain (Nxt g) (g "head" 0) L := by
    rw [← ha "head" 0 rfl]; exact hc.frame fun a _ => (ha "next" a rfl).symm
  rw [ha "nfree" 0 rfl, h L hc']
  exact (npSum_frame fun a _ => ha "np" a rfl).symm

/-! ## Runs that check a fact of every state they pass

`WpA I m g c post` is `Wp m g c post` with `I` of the CPU at every
state of the run, the first and the last included. -/

def WpA (I : Cpu → Prop) : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => I c ∧ post g c
  | m + 1, g, c, post => I c ∧
    match exec1 g c with
    | some r => WpA I m r.1 r.2 post
    | none => False

variable {I : Cpu → Prop}

theorem WpA.now : ∀ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop},
    WpA I m g c post → I c
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, h => h.1

theorem WpA.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : WpA I (m + 1) g c post) : ∃ r, exec1 g c = some r ∧ WpA I m r.1 r.2 post := by
  unfold WpA at h
  obtain ⟨-, h⟩ := h
  cases he : exec1 g c with
  | none => simp [he] at h
  | some r => exact ⟨r, rfl, by simpa [he] using h⟩

theorem WpA.mono {post post' : Store → Cpu → Prop} (hpp : ∀ g c, post g c → post' g c) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, WpA I m g c post → WpA I m g c post'
  | 0, _, _, h => ⟨h.1, hpp _ _ h.2⟩
  | m + 1, g, c, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    unfold WpA; simp only [he]; exact ⟨h.now, WpA.mono hpp hw⟩

/-- A run into runs. -/
theorem WpA.bindE {post : Store → Cpu → Prop} :
    ∀ {j : Nat} {g : Store} {c : Cpu},
      WpA I j g c (fun g' c' => ∃ m, WpA I m g' c' post) → ∃ m, WpA I m g c post
  | 0, _, _, h => h.2
  | j + 1, g, c, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    obtain ⟨m, hm⟩ := WpA.bindE hw
    exact ⟨m + 1, by unfold WpA; simp only [he]; exact ⟨h.now, hm⟩⟩

theorem WpA.seq {post Q : Store → Cpu → Prop} {g : Store} {c : Cpu}
    (h1 : ∃ m, WpA I m g c Q) (h2 : ∀ g' c', Q g' c' → ∃ m, WpA I m g' c' post) :
    ∃ m, WpA I m g c post := by
  obtain ⟨m, hm⟩ := h1
  exact WpA.bindE (WpA.mono h2 hm)

theorem WpA.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree g g2 → WpA I m g c post → WpA I m g2 c post
  | 0, _, _, _, ha, h => ⟨h.1, hpost _ _ _ ha h.2⟩
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he
    unfold WpA; simp only [he2]; rw [hc]; exact ⟨h.now, WpA.congr hpost ha2 hw⟩

/-- A run that stays among pcs at which `I` holds of every CPU. -/
theorem WpA.ofWp {R : Nat → Prop} (hI : ∀ c, R c.pc → I c)
    (hR : ∀ g c r, R c.pc → exec1 g c = some r → R r.2.pc) {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, R c.pc → Wp m g c post → WpA I m g c post
  | 0, _, c, hc, h => ⟨hI c hc, h⟩
  | m + 1, g, c, hc, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    unfold WpA; simp only [he]; exact ⟨hI c hc, WpA.ofWp hI hR (hR g c r hc he) hw⟩

/-! ## The program's shape: where a step can go -/

/-- The pcs an instruction at `p` can go to. -/
def nextPcs (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

theorem execInstr_next (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ nextPcs c.pc ins := by
  cases ins with
  | br cd t =>
    simp only [execInstr, nextPcs]
    cases Cond.eval c cd <;> simp
  | _ => simp [execInstr, nextPcs]

theorem exec1_next {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    ∃ ins, prog[c.pc]? = some ins ∧ r.2.pc ∈ nextPcs c.pc ins := by
  unfold exec1 at h
  split at h
  · cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        exact ⟨ins, rfl, execInstr_next g c 0 ins⟩
      · simp [hs] at h
  · cases h

/-- Every instruction from `lo` to `hi` goes to a pc from `lo` to
`top`. -/
def winOK (lo hi top : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    match prog[lo + i]? with
    | some ins => (nextPcs (lo + i) ins).all fun q => decide (lo ≤ q) && decide (q ≤ top)
    | none => false

theorem win_succ {lo hi top : Nat} (hw : winOK lo hi top = true) {g : Store} {c : Cpu}
    {r : Store × Cpu} (h1 : lo ≤ c.pc) (h2 : c.pc ≤ hi) (he : exec1 g c = some r) :
    lo ≤ r.2.pc ∧ r.2.pc ≤ top := by
  obtain ⟨ins, hi', hq⟩ := exec1_next he
  unfold winOK at hw
  rw [List.all_eq_true] at hw
  have := hw (c.pc - lo) (List.mem_range.2 (by omega))
  rw [show lo + (c.pc - lo) = c.pc by omega, hi'] at this
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this _ hq

theorem winOK_donate : winOK 12 14 15 = true := by decide +kernel
theorem winOK_free : winOK 88 147 148 = true := by decide +kernel

/-- What an instruction writes, if it writes one of the allocator's
words. -/
def writesReg : Instr → Bool
  | .store r _ => regName r.name
  | .fetchAdd _ r _ => regName r.name
  | .cas _ r _ _ => regName r.name
  | .xchg _ r _ => regName r.name
  | _ => false

/-- Not a context instruction (`step` is `execInstr` on the rest). -/
def ctxFree : Instr → Bool
  | .switch _ _ => false
  | .ctxinit _ _ => false
  | _ => true

/-- Outside the sections' bodies: no write to the allocator's words,
and a body entered only at the three spins' exits. -/
def outOK (p : Nat) (ins : Instr) : Bool :=
  !writesReg ins && (nextPcs p ins).all fun q => !decide (critBody q) ||
    (p == 8 && q == 12) || (p == 33 && q == 37) || (p == 84 && q == 88)

def shapeOK : Bool :=
  (List.range prog.length).all fun p =>
    match prog[p]? with
    | some ins => ctxFree ins && (decide (critBody p) || outOK p ins)
    | none => true

theorem shapeOK_eq : shapeOK = true := by decide +kernel

theorem shape_at {p : Nat} {ins : Instr} (hi : prog[p]? = some ins) :
    ctxFree ins = true ∧ (¬ critBody p → outOK p ins = true) := by
  have hlt : p < prog.length := (List.getElem?_eq_some_iff.1 hi).1
  have h := shapeOK_eq
  unfold shapeOK at h
  rw [List.all_eq_true] at h
  have h2 := h p (List.mem_range.2 hlt)
  rw [hi] at h2
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1, fun hb => h2.2.resolve_left hb⟩

/-- A step at an instruction of the program is its `execInstr`. -/
theorem step_shape (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) :
    step prog s k v =
      { s with g := (execInstr s.g (s.cpu k) v ins).1,
               cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } := by
  have hc := (shape_at hi).1
  cases ins <;> simp [ctxFree] at hc <;> simp [step, hi]

/-- A step changes no other CPU. -/
theorem step_other (s : Sys n) (k j : Fin n) (v : Nat) (hj : j ≠ k) :
    (step prog s k v).cpu j = s.cpu j := by
  unfold step; split <;> simp [upd_apply, hj]

/-- A step from outside the bodies leaves the allocator's words
alone. -/
theorem outside_agree (s : Sys n) (k : Fin n) (v : Nat) (hb : ¬ critBody (s.cpu k).pc) :
    Agree s.g (step prog s k v).g := by
  intro x i hx
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [step, hi]
  | some ins =>
    have hw : writesReg ins = false := by
      have := (shape_at hi).2 hb
      simp only [outOK, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
    rw [step_shape s k v hi]
    cases ins with
    | store r e =>
      have hne : x ≠ r.name := fun h => by simp only [writesReg] at hw; rw [h, hw] at hx; cases hx
      simp [execInstr, Store.set_def, hne]
    | fetchAdd y r e =>
      have hne : x ≠ r.name := fun h => by simp only [writesReg] at hw; rw [h, hw] at hx; cases hx
      simp [execInstr, Store.set_def, hne]
    | cas y r a b =>
      have hne : x ≠ r.name := fun h => by simp only [writesReg] at hw; rw [h, hw] at hx; cases hx
      simp only [execInstr]; split <;> simp [Store.set_def, hne]
    | xchg y r e =>
      have hne : x ≠ r.name := fun h => by simp only [writesReg] at hw; rw [h, hw] at hx; cases hx
      simp [execInstr, Store.set_def, hne]
    | _ => simp [execInstr]

/-- A step from outside the bodies into one is a spin's exit: the
branch at 8, 33 or 84 to 12, 37 or 88, which changes the pc alone. -/
theorem enter_shape (s : Sys n) (k : Fin n) (v : Nat) (hb : ¬ critBody (s.cpu k).pc)
    (hb' : critBody ((step prog s k v).cpu k).pc) :
    ((s.cpu k).pc = 8 ∧ ((step prog s k v).cpu k).pc = 12 ∨
     (s.cpu k).pc = 33 ∧ ((step prog s k v).cpu k).pc = 37 ∨
     (s.cpu k).pc = 84 ∧ ((step prog s k v).cpu k).pc = 88) ∧
    step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := ((step prog s k v).cpu k).pc } } := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [step, hi] at hb'; exact absurd hb' hb
  | some ins =>
    have hout := (shape_at hi).2 hb
    have e := step_shape s k v hi
    have hq : ((step prog s k v).cpu k).pc ∈ nextPcs (s.cpu k).pc ins := by
      rw [e]; simpa using execInstr_next s.g (s.cpu k) v ins
    simp only [outOK, Bool.and_eq_true, List.all_eq_true] at hout
    have h3 := hout.2 _ hq
    simp only [hb', decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h3
    refine ⟨by omega, ?_⟩
    have hbr : ∃ cd t, ins = .br cd t := by
      rcases h3 with (⟨h8, -⟩ | ⟨h8, -⟩) | ⟨h8, -⟩ <;>
        · rw [h8] at hi; simp at hi; exact ⟨_, _, hi.symm⟩
    obtain ⟨cd, t, rfl⟩ := hbr
    rw [e]; simp [execInstr]

/-! ## The count after each outcome

One lemma per shape a section leaves memory in, stated on exactly the
nested `Store.set` its run produces (vm/kva_region_list.lean has the
same shapes for `Stable`). -/

/-- Frame `npSum` over a list that misses the one record written. -/
theorem npSum_miss {g g' : Store} {L : List Nat} {e : Nat} (he : e ∉ L)
    (h : ∀ a, a ≠ e → g' "np" a = g "np" a) : npSum g' L = npSum g L :=
  npSum_frame fun a ha => h a fun h' => he (h' ▸ ha)

set_option hygiene false in
/-- Close a count: the sums framed, the written words read, the old
count used. The old memory is `g`. -/
macro "count_close" hA:term:max hB:term:max h0:term:max : tactic =>
  `(tactic| (
      simp only [npSum_append, npSum_cons, List.nil_append] at $h0:term ⊢
      rw [npSum_miss (g := g) $hA (fun a ha => by simp [Store.set_def, ha]),
        npSum_miss (g := g) $hB (fun a ha => by simp [Store.set_def, ha])]
      simp only [Store.set_def, String.reduceEq, and_true, true_and, ite_true, ite_false,
        and_self, false_and, and_false] at $h0:term ⊢
      omega))

theorem count_donate {g : Store} {L P : List Nat} (hS : Struct g L P) {e : Nat} (heL : e ∉ L)
    (hC : Counted g) (pf : Nat) : Counted ((g.set "next" e pf).set "pool" 0 e) := by
  have hc : Chain (Nxt ((g.set "next" e pf).set "pool" 0 e)) (g "head" 0) L :=
    hS.chL.frame fun a ha => by
      have : a ≠ e := fun h => heL (h ▸ ha)
      simp [Store.set_def, this]
  refine Counted.of_chain (by simpa [Store.set_def] using hc) ?_
  rw [npSum_frame (g := g) fun a _ => by simp [Store.set_def]]
  simpa [Store.set_def] using hC L hS.chL

/-- `kva_alloc`, the extent is larger than the request. -/
theorem count_alloc_low {g : Store} {A B P : List Nat} {hit m : Nat}
    (hS : Struct g (A ++ hit :: B) P) (hC : Counted g) (hle : m ≤ g "np" hit) (b : Nat) :
    Counted (((g.set "base" hit b).set "np" hit (g "np" hit - m)).set "nfree" 0
      (g "nfree" 0 - m)) := by
  obtain ⟨hhA, hhB, -⟩ := nd_mid3 hS.nd
  have hS' := ((hS.set_data "base" hit b (Or.inl rfl)).set_data "np" hit (g "np" hit - m)
    (Or.inr (Or.inl rfl))).set_data "nfree" 0 (g "nfree" 0 - m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  count_close hhA hhB h0

/-- `kva_alloc`, an exact fit at the head of the list. -/
theorem count_alloc_head {g : Store} {B P : List Nat} {hit m : Nat}
    (hS : Struct g (hit :: B) P) (hC : Counted g) (hm : g "np" hit = m) {nxv pf : Nat}
    (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) :
    Counted ((((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0
      (g "nfree" 0 - m)) := by
  have hS' := (hS.unlink_head hnx hpf).set_data "nfree" 0 (g "nfree" 0 - m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  rw [npSum_frame (g := g) fun a _ => by simp [Store.set_def]]
  simp only [npSum_cons] at h0
  simp only [Store.set_def, String.reduceEq, and_true, ite_true, ite_false, false_and]
  omega

/-- `kva_alloc`, an exact fit after `prev`. -/
theorem count_alloc_mid {g : Store} {A B P : List Nat} {prev hit m : Nat}
    (hS : Struct g (A ++ prev :: hit :: B) P) (hC : Counted g) (hm : g "np" hit = m)
    {nxv pf : Nat} (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) :
    Counted ((((g.set "next" prev nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0
      (g "nfree" 0 - m)) := by
  have hS' := (hS.unlink_mid hnx hpf).set_data "nfree" 0 (g "nfree" 0 - m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  rw [npSum_frame (g := g) fun a _ => by simp [Store.set_def]]
  simp only [npSum_append, npSum_cons] at h0 ⊢
  simp only [Store.set_def, String.reduceEq, and_true, ite_true, ite_false, false_and]
  omega

/-- `kva_free`, the run touches the extent below and the one above. -/
theorem count_free_both {g : Store} {A B P : List Nat} {prev nx : Nat}
    (hS : Struct g (A ++ prev :: nx :: B) P) (hC : Counted g) {nxn pf : Nat}
    (hnx : nxn = g "next" nx) (hpf : pf = g "pool" 0) (m : Nat) :
    Counted (((((g.set "np" prev (g "np" prev + m + g "np" nx)).set "next" prev nxn).set
        "next" nx pf).set "pool" 0 nx).set "nfree" 0 (g "nfree" 0 + m)) := by
  obtain ⟨hpA, hpB', -⟩ := nd_mid3 hS.nd
  have hpB : prev ∉ B := fun h => hpB' (List.mem_cons.2 (Or.inr h))
  have hnp : nx ≠ prev := fun h => hpB' (List.mem_cons.2 (Or.inl h.symm))
  have h1 := hS.set_data "np" prev (g "np" prev + m + g "np" nx) (Or.inr (Or.inl rfl))
  have hS' := (h1.unlink_mid (nxv := nxn) (pf := pf) (by simp [Store.set_def, hnx])
    (by simp [Store.set_def, hpf])).set_data
    "nfree" 0 (g "nfree" 0 + m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  have hx : (nx = prev) = False := eq_false hnp
  simp only [npSum_append, npSum_cons, List.nil_append] at h0 ⊢
  rw [npSum_miss (g := g) hpA (fun a ha => by simp [Store.set_def, ha]),
    npSum_miss (g := g) hpB (fun a ha => by simp [Store.set_def, ha])]
  simp only [Store.set_def, String.reduceEq, and_true, true_and, ite_true, ite_false,
    and_self, false_and, and_false, hx] at h0 ⊢
  omega

/-- `kva_free`, the run touches only the extent below. -/
theorem count_free_below {g : Store} {A B P : List Nat} {prev : Nat}
    (hS : Struct g (A ++ prev :: B) P) (hC : Counted g) (m : Nat) :
    Counted ((g.set "np" prev (g "np" prev + m)).set "nfree" 0 (g "nfree" 0 + m)) := by
  obtain ⟨hpA, hpB, -⟩ := nd_mid3 hS.nd
  have hS' := (hS.set_data "np" prev (g "np" prev + m) (Or.inr (Or.inl rfl))).set_data "nfree" 0
    (g "nfree" 0 + m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  count_close hpA hpB h0

/-- `kva_free`, the run touches only the extent above. -/
theorem count_free_above {g : Store} {A B P : List Nat} {nx : Nat}
    (hS : Struct g (A ++ nx :: B) P) (hC : Counted g) (va m : Nat) :
    Counted (((g.set "base" nx va).set "np" nx (g "np" nx + m)).set "nfree" 0
      (g "nfree" 0 + m)) := by
  obtain ⟨hpA, hpB, -⟩ := nd_mid3 hS.nd
  have hS' := ((hS.set_data "base" nx va (Or.inl rfl)).set_data "np" nx (g "np" nx + m)
    (Or.inr (Or.inl rfl))).set_data "nfree" 0 (g "nfree" 0 + m) (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  count_close hpA hpB h0

/-- `kva_free`, a new extent at the head of the list. -/
theorem count_free_head {g : Store} {L P : List Nat} {e : Nat}
    (hS : Struct g L (e :: P)) (hC : Counted g) {pf nx : Nat} (hpf : pf = g "next" e)
    (hnx : nx = g "head" 0) (va m : Nat) :
    Counted ((((((g.set "pool" 0 pf).set "base" e va).set "np" e m).set "next" e nx).set
        "head" 0 e).set "nfree" 0 (g "nfree" 0 + m)) := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have hS' := (hS.link_head hpf hnx va m).set_data "nfree" 0 (g "nfree" 0 + m)
    (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  simp only [npSum_cons]
  rw [npSum_miss (g := g) nd.1 (fun a ha => by simp [Store.set_def, ha])]
  simp only [Store.set_def, String.reduceEq, and_true, true_and, ite_true, ite_false,
    and_self, false_and, and_false]
  omega

/-- `kva_free`, a new extent after `prev`. -/
theorem count_free_mid {g : Store} {A B P : List Nat} {prev e : Nat}
    (hS : Struct g (A ++ prev :: B) (e :: P)) (hC : Counted g) {pf nx : Nat}
    (hpf : pf = g "next" e) (hnx : nx = g "next" prev) (va m : Nat) :
    Counted ((((((g.set "pool" 0 pf).set "base" e va).set "np" e m).set "next" e nx).set
        "next" prev e).set "nfree" 0 (g "nfree" 0 + m)) := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have heL := nd.1
  have hS' := (hS.link_mid hpf hnx va m).set_data "nfree" 0 (g "nfree" 0 + m)
    (Or.inr (Or.inr rfl))
  refine Counted.of_chain hS'.chL ?_
  have h0 := hC _ hS.chL
  have hA : e ∉ A := fun h => heL (by simp [h])
  have hB : e ∉ B := fun h => heL (by simp [h])
  have hpe : (prev = e) = False := eq_false fun h => heL (by simp [h])
  simp only [npSum_append, npSum_cons] at h0 ⊢
  rw [npSum_miss (g := g) hA (fun a ha => by simp [Store.set_def, ha]),
    npSum_miss (g := g) hB (fun a ha => by simp [Store.set_def, ha])]
  simp only [Store.set_def, String.reduceEq, and_true, true_and, ite_true, ite_false,
    and_self, false_and, and_false, hpe] at h0 ⊢
  omega

/-! ## The sections' runs, with the count -/

/-- At alloc's subtraction, the count read is at least the request. -/
def NW (c : Cpu) : Prop := c.pc = 65 → c.l "npages" ≤ c.l "fp"

/-- Where a section's run ends: at its release with `nfree` the free
list's pages, or at the pool-empty primitive, where the C stops. -/
def Done (g : Store) (c : Cpu) : Prop := (relPc c.pc ∧ Counted g) ∨ c.pc = BAD_POOL

theorem Done.agree (g g2 : Store) (c : Cpu) (ha : Agree g g2) (h : Done g c) : Done g2 c :=
  h.imp (fun h => ⟨h.1, h.2.agree ha⟩) id

/-- Run the next steps of a section's body by computation, `NW` at
each. -/
macro "runA_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [WpA, NW, Done, relPc, BAD_POOL, exec1, critBody, deadPc, seqOK, regName,
      execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def,
      $ls,*])

/-- A run inside the window from `lo` to `top` passes no subtraction. -/
theorem WpA.ofWin {lo hi top : Nat} (hw : winOK lo hi top = true) (h65 : 65 < lo ∨ top < 65)
    (hhi : ∀ p, critBody p → lo ≤ p → p ≤ top → p ≤ hi) {post : Store → Cpu → Prop}
    {m : Nat} {g : Store} {c : Cpu} (h1 : lo ≤ c.pc) (h2 : c.pc ≤ top) (h : Wp m g c post) :
    WpA NW m g c post :=
  WpA.ofWp (R := fun p => lo ≤ p ∧ p ≤ top) (fun c hc e => by omega)
    (fun _ c _ hc he => win_succ hw hc.1 (hhi _ (exec1_body he).1 hc.1 hc.2) he) ⟨h1, h2⟩ h

/-- Donate's section: the record is a new one, on no list. -/
theorem count_donate_run {V : Fin n → View} {g : Store} {c : Cpu} (k : Fin n) (hp : c.pc = 12)
    (hS : Stable g V) (hV : V k = view c) (hmax : ∀ j, (V j).dn ≤ (V k).dn) (hid : c.id = 0)
    (he : c.l "e" = c.l "dn" + 1) (hC : Counted g) : ∃ m, WpA NW m g c Done := by
  obtain ⟨L, P, hSt, -, hR⟩ := hS
  have hd : c.l "dn" = (V k).dn := by rw [hV]; simp [view, hp, hid]
  have heL : c.l "e" ∉ L := by
    intro hm
    obtain ⟨j, hj⟩ := hR.src _ (List.mem_append.2 (Or.inl hm))
    have := hmax j
    omega
  refine ⟨3, WpA.ofWin winOK_donate (by decide)
    (fun p hp1 h1 h2 => by unfold critBody at hp1; omega) (by omega) (by omega) ?_⟩
  simp [Wp, exec1, hp, critBody, deadPc, seqOK, regName, execInstr, Expr.eval, Ref.eval,
    Ref.scalar, Ref.at, upd_apply, Done, relPc, BAD_POOL]
  exact count_donate hSt heL hC _

/-- Alloc's walk, `NW` at each state: seven steps an extent. -/
theorem alloc_walkA {g : Store} {L : List Nat} {N : Nat} {l0 : String → Nat} {i0 : Nat}
    (hN : l0 "npages" = N) :
    ∀ (rest pre : List Nat) (c : Cpu), c.pc = 41 → c.id = i0 →
      (∀ x, x ≠ "prev" → x ≠ "e" → x ≠ "en" → x ≠ "hit" → c.l x = l0 x) →
      c.l "hit" = 0 → pre ++ rest = L → Chain (Nxt g) (c.l "e") rest →
      ((pre = [] ∧ c.l "prev" = 0) ∨ ∃ A', pre = A' ++ [c.l "prev"]) →
      ∃ m, WpA NW m g c (AWalk g L N l0 i0)
  | [], pre, c, hp, hid, hfr, hhit, hL, hch, hprev => by
    have he : c.l "e" = 0 := hch.nil_inv
    refine ⟨1, ?_⟩
    runA_simp [hp, he]
    exact ⟨rfl, rfl, hid, hfr, Or.inl hhit⟩
  | a :: rest, pre, c, hp, hid, hfr, hhit, hL, hch, hprev => by
    obtain ⟨he, ha0, h', hr, hch'⟩ := hch.cons_inv
    have hr' : g "next" a = h' := hr
    have hnp : c.l "npages" = N := by
      rw [hfr "npages" (by decide) (by decide) (by decide) (by decide), hN]
    by_cases hlt : g "np" a < N
    · -- too small: on to the next
      refine WpA.bindE (j := 7) ?_
      runA_simp [hp, he, ha0, hnp, hlt, hr']
      refine alloc_walkA hN rest (pre ++ [a]) _ rfl hid (fun x h1 h2 h3 h4 => ?_) ?_
        (by simpa using hL) (by simpa [upd_apply] using hch') (Or.inr ⟨pre, by simp [upd_apply]⟩)
      · simp [upd_apply, h1, h2, h3, hfr x h1 h2 h3 h4]
      · simpa [upd_apply] using hhit
    · -- it fits
      refine ⟨7, ?_⟩
      runA_simp [hp, he, ha0, hnp, hlt]
      refine ⟨rfl, rfl, hid, fun x h1 h2 h3 h4 => ?_, Or.inr ⟨pre, rest, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [upd_apply, h1, h2, h3, h4, hfr x h1 h2 h3 h4]
      · simpa [upd_apply] using hL.symm
      · simpa [upd_apply] using ha0
      · simp [upd_apply]
      · simp [upd_apply]; omega
      · simpa [upd_apply] using hprev

/-- Alloc's section: the subtraction reads a count of at least the
request, since the extent it takes is on the list the count counts. -/
theorem count_alloc_run {V : Fin n → View} {g : Store} {c : Cpu} (hp : c.pc = 37)
    (hS : Stable g V) (hC : Counted g) : ∃ m, WpA NW m g c Done := by
  obtain ⟨L, P, hSt, -, -⟩ := hS
  refine WpA.bindE (j := 4) ?_
  runA_simp [hp]
  refine WpA.seq (Q := AWalk g L (c.l "npages") (upd c.l "va" 0) c.id)
    (alloc_walkA (by simp [upd_apply]) L [] _ rfl rfl
      (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
      (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL)
      (Or.inl ⟨rfl, by simp [upd_apply]⟩)) ?_
  rintro g' c' ⟨rfl, hp', hid', hfr', hcase⟩
  have hnp' : c'.l "npages" = c.l "npages" := by
    rw [hfr' "npages" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  rcases hcase with hno | ⟨A, B, hL, hh0, hen, hfit, hprev⟩
  · -- nothing fits
    refine ⟨1, ?_⟩
    runA_simp [hp', hno]
    exact hC
  · subst hL
    have hle : c.l "npages" ≤ g' "nfree" 0 := by
      have := le_npSum (g := g') (L := A ++ c'.l "hit" :: B) (e := c'.l "hit") (by simp)
      rw [hC _ hSt.chL]; omega
    by_cases hex : g' "np" (c'.l "hit") = c.l "npages"
    · rcases hprev with ⟨rfl, hpv⟩ | ⟨A', rfl⟩
      · simp only [List.nil_append] at hSt
        refine ⟨14, ?_⟩
        runA_simp [hp', hh0, hen, hnp', hex, hpv, hle]
        exact count_alloc_head hSt hC hex rfl rfl
      · have hpv0 : c'.l "prev" ≠ 0 := hSt.chL.mem_ne_zero (by simp)
        have e : (A' ++ [c'.l "prev"]) ++ c'.l "hit" :: B =
            A' ++ c'.l "prev" :: c'.l "hit" :: B := by simp
        rw [e] at hSt
        refine ⟨13, ?_⟩
        runA_simp [hp', hh0, hen, hnp', hex, hpv0, hle]
        exact count_alloc_mid hSt hC hex rfl rfl
    · -- the extent is larger: its low end
      refine ⟨8, ?_⟩
      runA_simp [hp', hh0, hen, hnp', hex, hle]
      exact count_alloc_low hSt hC (by omega) _

/-- Free's section: the run joins the list and the count by the same
pages, unless the pool is empty, where the run stops at the
primitive. -/
theorem count_free_run {V : Fin n → View} {g : Store} {c : Cpu} (k : Fin n)
    (hp : c.pc = 88) (hS : Stable g V) (hV : V k = view c)
    (hh : (view c).hold = some (c.l "va", c.l "npages"))
    (hend : c.l "end" = c.l "va" + c.l "npages" * 4096) (hC : Counted g) :
    ∃ m, m ≤ BODY_MAX ∧ Wp m g c Done := by
  obtain ⟨L, P, hSt, hA, hR⟩ := hS
  have hlen := hSt.length_le hR
  have hk : (V k).hold = some (c.l "va", c.l "npages") := by rw [hV]; exact hh
  refine Wp.bind (j := 3) (B := (7 * L.length + 1) + (12 + 14)) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := FWalk g L (c.l "va") c.l c.id) (Nat.le_refl _)
    (free_walk rfl L [] _ rfl rfl (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
      (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL) (by simp)
      (Or.inl ⟨rfl, by simp [upd_apply]⟩)) ?_
  rintro g' c1 ⟨rfl, hp1, hid1, hfr1, A, B, hL, hlow, hB, hAp⟩
  subst hL
  have hva1 : c1.l "va" = c.l "va" := hfr1 "va" (by decide) (by decide) (by decide) (by decide)
  have hend1 : c1.l "end" = c.l "end" := hfr1 "end" (by decide) (by decide) (by decide) (by decide)
  have hPrev : c1.l "prev" ≠ 0 → ∃ A', A = A' ++ [c1.l "prev"] := by
    intro h
    rcases hAp with ⟨-, h0⟩ | h'
    · exact absurd h0 h
    · exact h'
  have hNx : c1.l "nx" ≠ 0 → ∃ B', B = c1.l "nx" :: B' ∧ c.l "va" ≤ g' "base" (c1.l "nx") := by
    intro h
    rcases hB with ⟨-, h0⟩ | ⟨B', hB', -, hge⟩
    · exact absurd h0 h
    · exact ⟨B', hB', hge⟩
  have hple : c1.l "prev" ≠ 0 →
      g' "base" (c1.l "prev") + g' "np" (c1.l "prev") * 4096 ≤ c.l "va" := by
    intro h
    obtain ⟨A', rfl⟩ := hPrev h
    have hlo := hlow (c1.l "prev") (by simp)
    have hdj := (hA.held k _ hk).2 (ivOf g' (c1.l "prev")) (List.mem_map.2 ⟨_, by simp, rfl⟩)
    simp only [Dj, ivOf] at hdj
    omega
  have hnge : c1.l "nx" ≠ 0 → c.l "va" + c.l "npages" * 4096 ≤ g' "base" (c1.l "nx") := by
    intro h
    obtain ⟨B', rfl, hge⟩ := hNx h
    have hm : ivOf g' (c1.l "nx") ∈ imap g' (A ++ c1.l "nx" :: B') :=
      List.mem_map.2 ⟨_, by simp, rfl⟩
    have hdj := (hA.held k _ hk).2 _ hm
    have hq : 1 ≤ g' "np" (c1.l "nx") := (hA.ivs.ok _ hm).1
    simp only [Dj, ivOf] at hdj
    omega
  refine Wp.seq (Q := FMid g' c1) (B2 := 14) (Nat.le_refl _)
    (free_mid hp1 (fun h => by have := hple h; rw [hva1]; omega)
      (fun h => by have := hnge h; rw [hend1, hend]; omega)) ?_
  rintro g2 c2 ⟨rfl, hp2, hid2, hfr2, hpe0, hpe1, hnb1⟩
  have h2 : ∀ x, x ≠ "pe" → x ≠ "pb" → x ≠ "pn" → x ≠ "nb" → x ≠ "prev" → x ≠ "e" → x ≠ "eb" →
      x ≠ "nx" → c2.l x = c.l x := fun x a b c d e f g h => (hfr2 x a b c d).trans (hfr1 x e f g h)
  have h2prev : c2.l "prev" = c1.l "prev" :=
    hfr2 "prev" (by decide) (by decide) (by decide) (by decide)
  have h2nx : c2.l "nx" = c1.l "nx" := hfr2 "nx" (by decide) (by decide) (by decide) (by decide)
  have h2va : c2.l "va" = c.l "va" := h2 "va" (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h2np : c2.l "npages" = c.l "npages" := h2 "npages" (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2end : c2.l "end" = c.l "end" := h2 "end" (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hjn := junction (nx := c1.l "nx") hSt.chL (by
    rcases hB with h | ⟨B', hB', -, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨B', hB'⟩)
  by_cases hJ1 : c1.l "prev" ≠ 0 ∧ c2.l "pe" = c.l "va"
  · obtain ⟨hp0, hpeq⟩ := hJ1
    obtain ⟨A', rfl⟩ := hPrev hp0
    obtain ⟨hpn, -⟩ := hpe1 hp0
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- both neighbours
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      have e : (A' ++ [c1.l "prev"]) ++ c1.l "nx" :: B' = A' ++ c1.l "prev" :: c1.l "nx" :: B' := by
        simp
      rw [e] at hSt
      refine ⟨13, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hn0, hpeq, hnbeq, hpn, Done, relPc,
        BAD_POOL]
      exact count_free_both hSt hC rfl rfl _
    · -- the one below only
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
      rw [e] at hSt
      refine ⟨6, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hpeq, hJ2', hpn, Done, relPc, BAD_POOL]
      exact count_free_below hSt hC _
  · have hJ1' : (¬ c1.l "prev" = 0 ∧ c2.l "pe" = c.l "va") = False := eq_false hJ1
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- the one above only
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      refine ⟨8, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hn0, hnbeq, Done, relPc, BAD_POOL]
      exact count_free_above hSt hC _ _
    · -- neither: a record from the pool
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      by_cases hpool : g2 "pool" 0 = 0
      · -- the pool is empty: the run stops at the primitive
        refine ⟨4, by omega, ?_⟩
        run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hJ2', hpool, Done, BAD_POOL]
      · obtain ⟨-, P', hP, -, -⟩ := hSt.chP.uncons hpool
        subst hP
        by_cases hp0 : c1.l "prev" = 0
        · -- a new first extent
          have hA0 : A = [] := by
            rcases hAp with ⟨hA0, -⟩ | ⟨A', hA'⟩
            · exact hA0
            · exact absurd hp0 (hSt.chL.mem_ne_zero (by rw [hA']; simp))
          subst hA0
          simp only [List.nil_append] at hSt
          refine ⟨14, by omega, ?_⟩
          run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hJ2', hpool, hp0, Done, relPc,
            BAD_POOL]
          exact count_free_head hSt hC rfl (hjn.1 rfl) _ _
        · -- a new extent after `prev`
          obtain ⟨A', rfl⟩ := hPrev hp0
          have hnx := hjn.2 A' _ rfl
          have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
          rw [e] at hSt
          have hpne : ¬ c2.l "pe" = c.l "va" := fun h => hJ1 ⟨hp0, h⟩
          refine ⟨13, by omega, ?_⟩
          run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hpne, hJ2', hpool, hp0, Done, relPc,
            BAD_POOL]
          exact count_free_mid hSt hC rfl hnx _ _

/-! ## The invariant over `Inv` -/

/-- What the count adds to `Inv`: a CPU inside a section's body,
run alone, reaches its release with `nfree` the free list's pages or
stops at the pool-empty primitive, `NW` at every state on the way;
with no CPU inside a body, `nfree` is the free list's pages now. -/
structure CInv (s : Sys n) : Prop where
  run   : ∀ k, critBody (s.cpu k).pc → ∃ m, WpA NW m s.g (s.cpu k) Done
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Counted s.g

theorem cinv_init (n : Nat) : CInv (init n) where
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => Counted.of_chain (L := []) .nil rfl

/-- A step from a body's entry: one of the three sections' runs. -/
theorem CInv.enter_run {s : Sys n} (h : Inv s) (k : Fin n) (hq : ∀ j, ¬ critBody (s.cpu j).pc)
    (hC : Counted s.g) {q : Nat}
    (hpc : (s.cpu k).pc = 8 ∧ q = 12 ∨ (s.cpu k).pc = 33 ∧ q = 37 ∨
      (s.cpu k).pc = 84 ∧ q = 88) :
    ∃ m, WpA NW m s.g { s.cpu k with pc := q } Done := by
  have hst := h.quiet hq
  obtain ⟨c1, c2, -, -, -, c6, -, c8, -, -, -, c12, -⟩ := h.cpus k
  rcases hpc with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · obtain ⟨hid, -⟩ := c1 (by omega)
    exact count_donate_run k rfl hst (by simp [views, view, heldPc, hp]) (h.dn_max k hid) hid
      (c2 (by omega)) hC
  · exact count_alloc_run rfl hst hC
  · have hnb := c6 (by omega)
    have hva := c8 (by omega)
    obtain ⟨m, -, hw⟩ := count_free_run k (c := { s.cpu k with pc := 88 }) rfl hst
      (by simp [views, view, heldPc, hp]) (by simp [view, heldPc, hnb, hva]) (c12 (by omega)) hC
    exact ⟨m, WpA.ofWin winOK_free (by decide)
      (fun p hp1 h1 h2 => by unfold critBody at hp1; omega) (by simp) (by simp) hw⟩

/-- Every step of a CPU not at the pool-empty primitive keeps the
count's invariant, given the allocator's before it. -/
theorem cinv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hc : CInv s)
    (hk : (s.cpu k).pc ≠ BAD_POOL) : CInv (step prog s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · -- the next step of the run
    obtain ⟨m, hw⟩ := hc.run k hb
    have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
      fun j hj hbj => h.lock.mutex hj (critBody_inCrit hbj) (critBody_inCrit hb)
    cases m with
    | zero =>
      exfalso
      rcases hw.2 with ⟨hr, -⟩ | h135
      · exact relPc_not_body hr hb
      · exact hk h135
    | succ m =>
      obtain ⟨r, he, hw'⟩ := hw.succ
      rw [exec1_step he v]
      refine ⟨fun j hbj => ?_, fun hq => ?_⟩
      · by_cases hj : j = k
        · subst hj; simp only [upd_same] at hbj ⊢; exact ⟨m, hw'⟩
        · simp only [upd_apply, hj, ite_false] at hbj; exact absurd hbj (hothers j hj)
      · have hb' := hq k
        simp only [upd_same] at hb'
        cases m with
        | zero =>
          rcases hw'.2 with ⟨-, hC⟩ | h135
          · exact hC
          · exfalso; apply hb'; rw [h135]; simp [critBody, BAD_POOL]
        | succ m' =>
          obtain ⟨r', he', -⟩ := hw'.succ
          exact absurd (exec1_body he').1 hb'
  · have hag := outside_agree s k v hb
    by_cases hb' : critBody ((step prog s k v).cpu k).pc
    · -- entering a body: no CPU was inside one
      obtain ⟨hpc, e⟩ := enter_shape s k v hb hb'
      have h' := inv_step s k v h
      have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc := by
        intro j hj hbj
        refine h'.lock.mutex hj ?_ (critBody_inCrit hb')
        rw [step_other s k j v hj]; exact critBody_inCrit hbj
      have hq : ∀ j, ¬ critBody (s.cpu j).pc := fun j => by
        by_cases hj : j = k
        · subst hj; exact hb
        · exact hothers j hj
      refine ⟨fun j hbj => ?_, fun hq' => absurd hb' (hq' k)⟩
      by_cases hj : j = k
      · subst hj
        rw [e]; simp only [upd_same]
        exact CInv.enter_run h j hq (hc.quiet hq) hpc
      · rw [step_other s k j v hj] at hbj
        exact absurd hbj (hothers j hj)
    · -- outside every body: the allocator's words untouched
      refine ⟨fun j hbj => ?_, fun hq => ?_⟩
      · by_cases hj : j = k
        · subst hj; exact absurd hbj hb'
        · rw [step_other s k j v hj] at hbj ⊢
          obtain ⟨m, hw⟩ := hc.run j hbj
          exact ⟨m, WpA.congr Done.agree hag hw⟩
      · refine (hc.quiet fun j => ?_).agree hag
        by_cases hj : j = k
        · subst hj; exact hb
        · have := hq j; rwa [step_other s k j v hj] at this

theorem creach_inv {s : Sys n} (h : CReach s) : Inv s ∧ CInv s := by
  induction h with
  | refl => exact ⟨inv_init n, cinv_init n⟩
  | next k v _ hk ih => exact ⟨inv_step _ k v ih.1, cinv_step _ k v ih.1 ih.2 hk⟩

/-! ## The theorems -/

/-- With no CPU inside a section's body, on every state the C reaches,
`nfree` is the sum of the pages of the free extents: of the chain
from `head` (`extents_merged`'s list, the one chain there is). -/
theorem count_is_sum {s : Sys n} (h : CReach s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ L, Chain (Nxt s.g) (s.g "head" 0) L ∧ s.g "nfree" 0 = npSum s.g L ∧
      ∀ L', Chain (Nxt s.g) (s.g "head" 0) L' → L' = L := by
  obtain ⟨L, hL, -⟩ := extents_merged h.reach hq
  exact ⟨L, hL, (creach_inv h).2.quiet hq L hL,
    fun L' hL' => Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hL' hL⟩

/-- Inside a section's body, on every state the C reaches: run alone
by the section's own instructions, the CPU reaches its release with
`nfree` the free list's pages again (or stops at the pool-empty
primitive, which does not return), and at alloc's subtraction on the
way reads a count of at least its request. `count_is_sum` is this at
a release. -/
theorem count_in_section {s : Sys n} (h : CReach s) {k : Fin n} (hb : critBody (s.cpu k).pc) :
    ∃ m, WpA NW m s.g (s.cpu k) Done :=
  (creach_inv h).2.run k hb

/-- At alloc's subtraction (pc 65, `nfree := fp - npages`), on every
state the C reaches, `npages ≤ fp`: the model's natural-number
subtraction is the C's 64-bit one, which does not wrap. -/
theorem count_no_wrap {s : Sys n} (h : CReach s) {k : Fin n} (hp : (s.cpu k).pc = 65) :
    prog[(s.cpu k).pc]? = some (.store (Ref.scalar "nfree") (.sub (.var "fp") (.var "npages"))) ∧
    (s.cpu k).l "npages" ≤ (s.cpu k).l "fp" := by
  refine ⟨by rw [hp]; exact at_65, ?_⟩
  obtain ⟨m, hw⟩ := count_in_section h (k := k) (by rw [hp]; simp [critBody])
  exact hw.now hp

/-- info: 'VM.KvaRegion.count_is_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_is_sum

/-- info: 'VM.KvaRegion.count_in_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_in_section

/-- info: 'VM.KvaRegion.count_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_no_wrap

end VM.KvaRegion
