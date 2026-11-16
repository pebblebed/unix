-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtabd_lin

/-!
# files/mtabd_free.lean

The mount table's structure does not need the count.

files/mtabd_inv.lean's `Inv` has the count's equation in it (`eq`: a
vnode's count is the references kept elsewhere, the records' words
naming it and what the CPUs hold), and `Inv_step` is one theorem of
all of it. A walk on another CPU (files/walk.lean's program) takes
and puts references of its own, of which files/mtabd.lean's test
knows nothing, so `eq` is not a statement about a run in which both
programs are (PLAN.md, u1b3). What a walk needs of the table is the
rest: the lock's exclusion, the table's structure (`Tab`), and the
claimed record's one owner.

`Inv0` is `Inv` less `eq`. `Inv0_step`: every step of
files/mtabd.lean's program keeps it, from any state it holds of,
whatever the counts are: a count of zero under a mounted root, a
count below what the records hold. No instruction is argued again.
The step is `Inv_step`'s, taken of the same state with counts that
satisfy `eq` put in memory for the ones it has (`recount`): no
clause of `Inv0` reads a count, so that state has `Inv`; the
instruction does to it what it does to the real state but for the
two count words and, where it reads a count, the local the count is
read into (`step_blind`); and no clause of `Inv0` reads such a local
at the pc after such an instruction (`cnt_tab`, decided of the
program: `ok`, `ov`, `sn`, `e` and `_`, which `CpuOK` reads only at
27 and 126, after a test and after the claim's compare-and-swap).

`run_hist0`: the `covered` words of a run from an `Inv0` state are
files/mtabd_lin.lean's `Hist`.
-/

set_option warningAsError true

namespace Files.Mtabd
open Model

variable {n : Nat}

/-- `Inv` less the count's equation. -/
structure Inv0 (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  tab  : Tab s.g
  ox   : ∀ c c', c ≠ c' → own (s.cpu c) → own (s.cpu c') → (s.cpu c).l "m" ≠ (s.cpu c').l "m"
  leak : ∀ m, s.g "mstate" m ≠ 0 → s.g "mroot" m = 0 → ∃ c, own (s.cpu c) ∧ (s.cpu c).l "m" = m

theorem Inv.inv0 {s : Sys n} (h : Inv s) : Inv0 s := ⟨h.ids, h.cpu, h.tab, h.ox, h.leak⟩

/-! ## Counts that satisfy the equation -/

/-- Memory with, for each vnode's count, what the records and the
CPUs hold of it, and no reference kept elsewhere. -/
def recount (s : Sys n) : Store := fun w i =>
  if w = "vcnt" then
    countBelow s.g "mroot" i 3 + countBelow s.g "mcov" i 3 + cpuSum s.cpu (fun c => (heldV c).count i)
  else if w = "ext" then 0 else s.g w i

def recS (s : Sys n) : Sys n := { s with g := recount s }

theorem rec_read (s : Sys n) {w : String} (h1 : w ≠ "vcnt") (h2 : w ≠ "ext") (i : Nat) :
    recount s w i = s.g w i := by
  simp [recount, h1, h2]

theorem inv_rec {s : Sys n} (h : Inv0 s) : Inv (recS s) := by
  have R : ∀ (w : String), w ≠ "vcnt" → w ≠ "ext" → ∀ i, (recS s).g w i = s.g w i :=
    fun w h1 h2 i => rec_read s h1 h2 i
  exact
    { ids := h.ids
      cpu := fun c => (h.cpu c).frame (R "current" (by decide) (by decide) _)
        (fun _ => R "owner" (by decide) (by decide) _) (R "vmnt" (by decide) (by decide))
        (fun _ => ⟨R "mroot" (by decide) (by decide), R "mcov" (by decide) (by decide),
          R "vcovd" (by decide) (by decide)⟩)
        (fun _ => ⟨R "mstate" (by decide) (by decide) _, R "mroot" (by decide) (by decide) _,
          R "mcov" (by decide) (by decide) _⟩)
      tab := h.tab.frame (R "mroot" (by decide) (by decide)) (R "mcov" (by decide) (by decide))
        (R "mstate" (by decide) (by decide)) (R "vcovd" (by decide) (by decide)) (R "vmnt" (by decide) (by decide))
      eq := fun x _ => by
        show recount s "vcnt" x = recount s "ext" x + countBelow (recount s) "mroot" x 3 +
          countBelow (recount s) "mcov" x 3 + cpuSum s.cpu (fun c => (heldV c).count x)
        rw [countBelow_congr 3 (fun j _ => rec_read s (w := "mroot") (by decide) (by decide) j),
          countBelow_congr 3 (fun j _ => rec_read s (w := "mcov") (by decide) (by decide) j)]
        simp [recount]
      ox := h.ox
      leak := fun m hm hx => h.leak m (by rw [← R "mstate" (by decide) (by decide) m]; exact hm)
        (by rw [← R "mroot" (by decide) (by decide) m]; exact hx) }

/-! ## An instruction, of two memories that differ in the counts -/

/-- The local an instruction assigns. -/
def lw : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

/-- The instruction reads or writes a count word. -/
def cnt : Instr → Bool
  | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => r.name == "vcnt" || r.name == "ext"
  | _ => false

theorem set_blind {g g' : Store} (hg : ∀ w, w ≠ "vcnt" → w ≠ "ext" → g' w = g w) (r : String) (i a a' : Nat)
    (ha : r ≠ "vcnt" → r ≠ "ext" → a' = a) : ∀ w, w ≠ "vcnt" → w ≠ "ext" → g'.set r i a' w = g.set r i a w := by
  intro w h1 h2
  funext j
  simp only [Store.set_def]
  by_cases hw : w = r ∧ j = i
  · obtain ⟨rfl, rfl⟩ := hw
    simp [ha h1 h2]
  · simp only [hw, ↓reduceIte, hg w h1 h2]

/-- The same instruction from two memories that agree but for the
counts: the memories agree so after it, the CPU goes to the same pc,
and its locals are the same but for the one a count was read into. -/
theorem exec_blind {g g' : Store} (hg : ∀ w, w ≠ "vcnt" → w ≠ "ext" → g' w = g w) (c : Cpu) (v : Nat)
    (ins : Instr) :
    (∀ w, w ≠ "vcnt" → w ≠ "ext" → (execInstr g' c v ins).1 w = (execInstr g c v ins).1 w) ∧
    (execInstr g' c v ins).2.pc = (execInstr g c v ins).2.pc ∧
    (execInstr g' c v ins).2.id = (execInstr g c v ins).2.id ∧
    (cnt ins = false → (execInstr g' c v ins).2.l = (execInstr g c v ins).2.l) ∧
    (∀ y, lw ins ≠ some y → (execInstr g' c v ins).2.l y = (execInstr g c v ins).2.l y) := by
  have rd : ∀ r : Ref, (r.name == "vcnt" || r.name == "ext") = false → g' r.name (r.eval c) = g r.name (r.eval c) :=
    fun r h => by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
      rw [hg r.name h.1 h.2]
  cases ins with
  | assign x e => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | choose x b => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | br cd t => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | jmp t => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | label t => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | prim t => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | fence => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | «switch» a b => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | ctxinit a b => exact ⟨hg, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | load x r =>
    refine ⟨hg, rfl, rfl, fun h => ?_, fun y hy => ?_⟩
    · show upd c.l x (g' r.name (r.eval c)) = upd c.l x (g r.name (r.eval c))
      rw [rd r h]
    · show upd c.l x (g' r.name (r.eval c)) y = upd c.l x (g r.name (r.eval c)) y
      have hne : y ≠ x := fun e => hy (by subst e; rfl)
      rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ hne]
  | store r e =>
    exact ⟨set_blind hg _ _ _ _ (fun _ _ => rfl), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | fetchAdd x r e =>
    refine ⟨set_blind hg _ _ _ _ (fun h1 h2 => by rw [hg r.name h1 h2]), rfl, rfl, fun h => ?_, fun y hy => ?_⟩
    · show upd c.l x (g' r.name (r.eval c)) = upd c.l x (g r.name (r.eval c))
      rw [rd r h]
    · show upd c.l x (g' r.name (r.eval c)) y = upd c.l x (g r.name (r.eval c)) y
      have hne : y ≠ x := fun e => hy (by subst e; rfl)
      rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ hne]
  | xchg x r e =>
    refine ⟨set_blind hg _ _ _ _ (fun _ _ => rfl), rfl, rfl, fun h => ?_, fun y hy => ?_⟩
    · show upd c.l x (g' r.name (r.eval c)) = upd c.l x (g r.name (r.eval c))
      rw [rd r h]
    · show upd c.l x (g' r.name (r.eval c)) y = upd c.l x (g r.name (r.eval c)) y
      have hne : y ≠ x := fun e => hy (by subst e; rfl)
      rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ hne]
  | cas x r a b =>
    refine ⟨fun w h1 h2 => ?_, rfl, rfl, fun h => ?_, fun y hy => ?_⟩
    · show (if g' r.name (r.eval c) = a.eval c then g'.set r.name (r.eval c) (b.eval c) else g') w =
        (if g r.name (r.eval c) = a.eval c then g.set r.name (r.eval c) (b.eval c) else g) w
      by_cases hr : r.name = "vcnt" ∨ r.name = "ext"
      · have hw : w ≠ r.name := fun e => hr.elim (fun x => h1 (e.trans x)) (fun x => h2 (e.trans x))
        have e1 : ∀ G : Store, G.set r.name (r.eval c) (b.eval c) w = G w := fun G => by
          funext j; simp [Store.set_def, hw]
        split <;> split <;> simp only [e1, hg w h1 h2]
      · have h3 : r.name ≠ "vcnt" := fun e => hr (.inl e)
        have h4 : r.name ≠ "ext" := fun e => hr (.inr e)
        rw [hg r.name h3 h4]
        split
        · exact set_blind hg _ _ _ _ (fun _ _ => rfl) w h1 h2
        · exact hg w h1 h2
    · show upd c.l x (g' r.name (r.eval c)) = upd c.l x (g r.name (r.eval c))
      rw [rd r h]
    · show upd c.l x (g' r.name (r.eval c)) y = upd c.l x (g r.name (r.eval c)) y
      have hne : y ≠ x := fun e => hy (by subst e; rfl)
      rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ hne]

/-- Two states that differ in the counts, and in the locals of CPU
`k` a count is read into, at a pc at which `CpuOK` reads none. -/
structure Blind (k : Fin n) (a b : Sys n) : Prop where
  g : ∀ w, w ≠ "vcnt" → w ≠ "ext" → b.g w = a.g w
  oth : ∀ j, j ≠ k → b.cpu j = a.cpu j
  pc : (b.cpu k).pc = (a.cpu k).pc
  id : (b.cpu k).id = (a.cpu k).id
  l : ∀ y, y ≠ "ok" → y ≠ "ov" → y ≠ "sn" → y ≠ "e" → y ≠ "_" → (b.cpu k).l y = (a.cpu k).l y
  same : (b.cpu k).l = (a.cpu k).l ∨ ((a.cpu k).pc ≠ 27 ∧ (a.cpu k).pc ≠ 126)

/-- An instruction that reads or writes a count assigns one of the
five locals, is no jump, and is not followed by 27 or 126. -/
def cntOK (p : Nat) (ins : Instr) : Bool :=
  !cnt ins ||
    ((lw ins == some "ok" || lw ins == some "ov" || lw ins == some "sn" || lw ins == some "e" ||
        lw ins == some "_") && p + 1 != 27 && p + 1 != 126 &&
      (match ins with | .br .. | .jmp .. => false | _ => true))

set_option maxRecDepth 100000 in
theorem cnt_tab : (List.range 239).all (fun p => ((prog[p]?).map (cntOK p)).getD true) = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem plain_tab : prog.all Instr.plain = true := by
  rw [prog_eq]; decide +kernel

theorem exec_next (g : Store) (c : Cpu) (v : Nat) (ins : Instr)
    (h : (match ins with | .br .. | .jmp .. => false | _ => true) = true) :
    (execInstr g c v ins).2.pc = c.pc + 1 := by
  cases ins <;> first | rfl | cases h

/-- A step of the program from the state with the equation's counts
and from the state itself. -/
theorem step_blind (s : Sys n) (k : Fin n) (v : Nat) :
    Blind k (step prog (recS s) k v) (step prog s k v) := by
  have hg0 : ∀ w, w ≠ "vcnt" → w ≠ "ext" → s.g w = recount s w := fun w h1 h2 => by
    funext i; exact (rec_read s h1 h2 i).symm
  cases hi : prog[(s.cpu k).pc]? with
  | none =>
    rw [step_none hi, step_none (s := recS s) hi]
    exact ⟨hg0, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, .inl rfl⟩
  | some ins =>
    have hpl : ins.plain = true := List.all_eq_true.1 plain_tab ins (List.mem_of_getElem? hi)
    rw [step_plain hi hpl, step_plain (s := recS s) hi hpl]
    obtain ⟨e1, e2, e3, e4, e5⟩ := exec_blind hg0 (s.cpu k) v ins
    have hlt : (s.cpu k).pc < 239 := by
      rcases Nat.lt_or_ge (s.cpu k).pc 239 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by rw [prog_length]; exact h)] at hi; cases hi
    have ht := List.all_eq_true.1 cnt_tab _ (List.mem_range.2 hlt)
    simp only [hi, Option.map_some, Option.getD_some, cntOK, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ht
    refine ⟨e1, fun j hj => ?_, ?_, ?_, fun y h1 h2 h3 h4 h5 => ?_, ?_⟩
    · show upd s.cpu k _ j = upd (recS s).cpu k _ j
      rw [upd_ne _ _ _ _ hj, upd_ne _ _ _ _ hj]; rfl
    · show (upd s.cpu k _ k).pc = (upd (recS s).cpu k _ k).pc
      rw [upd_same, upd_same]; exact e2
    · show (upd s.cpu k _ k).id = (upd (recS s).cpu k _ k).id
      rw [upd_same, upd_same]; exact e3
    · show (upd s.cpu k _ k).l y = (upd (recS s).cpu k _ k).l y
      rw [upd_same, upd_same]
      rcases ht with hc | ⟨⟨⟨hl, _⟩, _⟩, _⟩
      · exact congrFun (e4 hc) y
      · refine e5 y (fun e => ?_)
        rw [e] at hl
        simp only [Option.some.injEq] at hl
        rcases hl with (((hl | hl) | hl) | hl) | hl
        · exact h1 hl
        · exact h2 hl
        · exact h3 hl
        · exact h4 hl
        · exact h5 hl
    · show (upd s.cpu k _ k).l = (upd (recS s).cpu k _ k).l ∨
        ((upd (recS s).cpu k _ k).pc ≠ 27 ∧ (upd (recS s).cpu k _ k).pc ≠ 126)
      rw [upd_same, upd_same]
      rcases ht with hc | ⟨⟨⟨_, h27⟩, h126⟩, hnj⟩
      · exact .inl (e4 hc)
      · right
        have : (execInstr (recS s).g ((recS s).cpu k) v ins).2.pc = (s.cpu k).pc + 1 :=
          exec_next _ _ _ _ hnj
        rw [this]; exact ⟨h27, h126⟩

/-! ## `Inv0` does not read them -/

theorem own_blind {c c' : Cpu} (hpc : c'.pc = c.pc) (hr : c'.l "r" = c.l "r")
    (hs : c'.l = c.l ∨ (c.pc ≠ 27 ∧ c.pc ≠ 126)) : own c' ↔ own c := by
  unfold own
  rw [hpc, hr]
  rcases hs with e | ⟨_, h126⟩
  · rw [e]
  · constructor <;> intro h <;> rcases h with ⟨h, _⟩ | h
    · exact absurd h h126
    · exact .inr h
    · exact absurd h h126
    · exact .inr h

/-- A CPU's clauses read none of the five locals but at 27 and 126. -/
theorem CpuOK.lframe {g : Store} {c c' : Cpu} (h : CpuOK g c) (hpc : c'.pc = c.pc) (hid : c'.id = c.id)
    (hl : ∀ y, y ≠ "ok" → y ≠ "ov" → y ≠ "sn" → y ≠ "e" → y ≠ "_" → c'.l y = c.l y)
    (hs : c'.l = c.l ∨ (c.pc ≠ 27 ∧ c.pc ≠ 126)) : CpuOK g c' := by
  have q : ∀ y, y ≠ "ok" → y ≠ "ov" → y ≠ "sn" → y ≠ "e" → y ≠ "_" → c'.l y = c.l y := hl
  have e_me := q "me" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_self := q "self" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_l := q "l" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_old := q "old" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_hv := q "hv" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_x := q "x" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_w := q "w" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_dir := q "dir" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_m := q "m" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_c0 := q "c0" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_r0 := q "r0" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_at := q "at" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_root := q "root" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_mm := q "mm" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_f := q "f" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_c := q "c" (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_r := q "r" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hown : own c' → own c := (own_blind hpc e_r hs).1
  exact
    { cur := by rw [hpc, hid]; exact h.cur
      me := by rw [hpc, hid, e_me]; exact h.me
      self := by rw [hpc, hid, e_self]; exact h.self
      lp := by rw [hpc, e_l]; exact h.lp
      holdsH := by rw [hpc, hid, e_l]; exact h.holdsH
      holdsT := by rw [hpc, hid, e_l, e_old]; exact h.holdsT
      h0 := by rw [hpc, e_hv]; exact h.h0
      hvnz := by rw [hpc, e_hv]; exact h.hvnz
      e2 := fun hp => by
        rw [hpc] at hp
        rcases hs with e | ⟨h27, _⟩
        · rw [e]; exact h.e2 hp
        · exact absurd hp h27
      x3 := by rw [hpc, e_hv, e_x]; exact h.x3
      xnz := by rw [hpc, e_x]; exact h.xnz
      wv := by rw [hpc, e_hv, e_w]; exact h.wv
      wnz := by rw [hpc, e_w]; exact h.wnz
      dv := by rw [hpc, e_hv, e_dir]; exact h.dv
      dnz := by rw [hpc, e_dir]; exact h.dnz
      x0 := by rw [hpc, e_x]; exact h.x0
      mb := by rw [hpc, e_m]; exact h.mb
      dnx := by rw [hpc, e_m, e_x]; exact h.dnx
      upx := by rw [hpc, e_m, e_x]; exact h.upx
      xn := by rw [hpc, e_x]; exact h.xn
      d1 := by rw [hpc, e_m, e_c0]; exact h.d1
      d2 := by rw [hpc, e_m, e_w]; exact h.d2
      d3 := by rw [hpc, e_m, e_w, e_x]; exact h.d3
      u1 := by rw [hpc, e_m, e_r0]; exact h.u1
      u2 := by rw [hpc, e_m, e_dir]; exact h.u2
      u3 := by rw [hpc, e_m, e_dir, e_x]; exact h.u3
      m124 := by rw [hpc, e_m]; exact h.m124
      m6 := by rw [hpc, e_m]; exact h.m6
      atnz := by rw [hpc, e_at]; exact h.atnz
      atv := by rw [hpc, e_hv, e_at]; exact h.atv
      rnz := by rw [hpc, e_root]; exact h.rnz
      ownW := fun ho => by rw [e_m]; exact h.ownW (hown ho)
      aV := by rw [hpc, e_mm, e_at]; exact h.aV
      aZ := by rw [hpc, e_r0]; exact h.aZ
      aN := by rw [hpc, e_mm]; exact h.aN
      aR := by rw [hpc, e_r0, e_at]; exact h.aR
      a1 := by rw [hpc, e_at]; exact h.a1
      a2m := by rw [hpc, e_mm, e_root]; exact h.a2m
      a2 := by rw [hpc, e_root, e_m, e_at]; exact h.a2
      a3f := by rw [hpc, e_f, e_root]; exact h.a3f
      a3 := by rw [hpc, e_root]; exact h.a3
      a4t := by rw [hpc, e_f, e_at]; exact h.a4t
      a4 := by rw [hpc, e_at]; exact h.a4
      a4f := by rw [hpc, e_at]; exact h.a4f
      a5 := by rw [hpc, e_m, e_root]; exact h.a5
      rv := by rw [hpc, e_root]; exact h.rv
      r1 := by rw [hpc, e_r0, e_m]; exact h.r1
      r2 := by rw [hpc, e_m, e_root]; exact h.r2
      r3 := by rw [hpc, e_c, e_m]; exact h.r3
      r4 := by rw [hpc, e_m, e_c]; exact h.r4
      cnz := by rw [hpc, e_r, e_c]; exact h.cnz
      r5 := by rw [hpc, e_c]; exact h.r5
      r7 := by rw [hpc, e_m]; exact h.r7
      rE := by rw [hpc, e_r]; exact h.rE
      rZ := by rw [hpc, e_r]; exact h.rZ }

theorem Inv0.blind {a b : Sys n} {k : Fin n} (h : Inv0 a) (hb : Blind k a b) : Inv0 b := by
  have hg : ∀ {w : String}, w ≠ "vcnt" → w ≠ "ext" → ∀ i, b.g w i = a.g w i := fun h1 h2 i => by
    rw [hb.g _ h1 h2]
  have e_r : (b.cpu k).l "r" = (a.cpu k).l "r" := hb.l _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have e_m : (b.cpu k).l "m" = (a.cpu k).l "m" := hb.l _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hown : ∀ c, own (b.cpu c) ↔ own (a.cpu c) := fun c => by
    by_cases hc : c = k
    · subst hc; exact own_blind hb.pc e_r hb.same
    · rw [hb.oth c hc]
  have hm : ∀ c, (b.cpu c).l "m" = (a.cpu c).l "m" := fun c => by
    by_cases hc : c = k
    · subst hc; exact e_m
    · rw [hb.oth c hc]
  have fr : ∀ c, CpuOK b.g (a.cpu c) := fun c =>
    (h.cpu c).frame (hg (by decide) (by decide) _) (fun _ => hg (by decide) (by decide) _)
      (hg (by decide) (by decide))
      (fun _ => ⟨hg (by decide) (by decide), hg (by decide) (by decide), hg (by decide) (by decide)⟩)
      (fun _ => ⟨hg (by decide) (by decide) _, hg (by decide) (by decide) _, hg (by decide) (by decide) _⟩)
  refine ⟨fun c => ?_, fun c => ?_, ?_, fun c c' hne o1 o2 => ?_, fun m hmm hx => ?_⟩
  · by_cases hc : c = k
    · subst hc; rw [hb.id]; exact h.ids c
    · rw [hb.oth c hc]; exact h.ids c
  · by_cases hc : c = k
    · subst hc; exact (fr c).lframe hb.pc hb.id hb.l hb.same
    · rw [hb.oth c hc]; exact fr c
  · exact h.tab.frame (hg (by decide) (by decide)) (hg (by decide) (by decide)) (hg (by decide) (by decide))
      (hg (by decide) (by decide)) (hg (by decide) (by decide))
  · rw [hm c, hm c']; exact h.ox c c' hne ((hown c).1 o1) ((hown c').1 o2)
  · obtain ⟨c, hc, e⟩ := h.leak m (by rw [← hg (by decide) (by decide) m]; exact hmm)
      (by rw [← hg (by decide) (by decide) m]; exact hx)
    exact ⟨c, (hown c).2 hc, by rw [hm c]; exact e⟩

/-! ## The step, and the history -/

/-- **Every step of the program keeps the table's invariant, whatever
the counts are.** -/
theorem Inv0_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv0 s) : Inv0 (step prog s k v) :=
  (Inv_step (recS s) k v (inv_rec h)).inv0.blind (step_blind s k v)

set_option maxRecDepth 100000 in
/-- `mcov_step`, of `Inv0`. -/
theorem mcov_step0 {s : Sys n} (h : Inv0 s) (k : Fin n) (v : Nat) :
    ∃ m, (∀ m', m' ≠ m → (step prog s k v).g "mcov" m' = s.g "mcov" m') ∧
      ((step prog s k v).g "mcov" m = s.g "mcov" m ∨ s.g "mcov" m = 0 ∨ (step prog s k v).g "mcov" m = 0) := by
  by_cases hp : (s.cpu k).pc = 163
  · refine ⟨(s.cpu k).l "m", fun m' hm' => ?_, .inr (.inl ((h.cpu k).a5 hp).2)⟩
    step_simp hp prog_eq
    simp [Store.set_def, hm']
  by_cases hp2 : (s.cpu k).pc = 209
  · refine ⟨(s.cpu k).l "m", fun m' hm' => ?_, .inr (.inr ?_)⟩
    · step_simp hp2 prog_eq
      simp [Store.set_def, hm']
    · step_simp hp2 prog_eq
      simp [Store.set_def]
  · have hk : ∀ x, (step prog s k v).g "mcov" x = s.g "mcov" x := fun x => by
      refine step_keepsW (fun ins hins => ?_) x
      have hlt : (s.cpu k).pc < 239 := by
        refine Classical.byContradiction fun hge => ?_
        have : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
        rw [this] at hins; cases hins
      have ht := List.all_eq_true.1 mcov_tab (s.cpu k).pc (List.mem_range.2 hlt)
      simp only [Bool.or_eq_true, beq_iff_eq, hp, hp2, false_or] at ht
      simpa [keeps, hins] using ht
    exact ⟨0, fun m' _ => hk m', .inl (hk 0)⟩

theorem run_inv0 {S : Nat → Sys n} (hr : IsRun S) (h0 : Inv0 (S 0)) : ∀ t, Inv0 (S t)
  | 0 => h0
  | t + 1 => by
    obtain ⟨k, v, e⟩ := hr t
    rw [e]; exact Inv0_step _ k v (run_inv0 hr h0 t)

/-- The `covered` words of a run of the program are a history,
whatever the counts are. -/
theorem run_hist0 {S : Nat → Sys n} (hr : IsRun S) (h0 : Inv0 (S 0)) :
    Hist (fun t m => (S t).g "mcov" m) where
  uq := fun t m1 m2 he hm => (run_inv0 hr h0 t).tab.uq m1 m2 he hm
  one := fun t => by
    obtain ⟨k, v, e⟩ := hr t
    simp only [e]
    exact mcov_step0 (run_inv0 hr h0 t) k v

/-! ## Who stores a root, and who writes a record's words -/

set_option maxRecDepth 100000 in
/-- Two instructions write a `root` word. -/
theorem mroot_tab : (List.range 239).all (fun p => p == 162 || p == 211 || keeps "mroot" p) = true := by
  unfold keeps; rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- A step after which a record's root is a vnode that it was not
before is mount_add's store of the root (pc 162): the one
instruction that makes a vnode a mount's root. -/
theorem mroot_step {s : Sys n} (k : Fin n) (v : Nat) {m2 d : Nat} (hd : d ≠ 0) (h1 : s.g "mroot" m2 ≠ d)
    (h2 : (step prog s k v).g "mroot" m2 = d) : (s.cpu k).pc = 162 := by
  refine Classical.byContradiction fun hp => ?_
  by_cases hp2 : (s.cpu k).pc = 211
  · by_cases e : m2 = (s.cpu k).l "m"
    · have : (step prog s k v).g "mroot" ((s.cpu k).l "m") = 0 := by
        step_simp hp2 prog_eq
        simp [Store.set_def]
      rw [e, this] at h2
      exact hd h2.symm
    · have : (step prog s k v).g "mroot" m2 = s.g "mroot" m2 := by
        step_simp hp2 prog_eq
        simp [Store.set_def, e]
      rw [this] at h2
      exact h1 h2
  · have hk : (step prog s k v).g "mroot" m2 = s.g "mroot" m2 := by
      refine step_keepsW (fun ins hins => ?_) m2
      have hlt : (s.cpu k).pc < 239 := by
        refine Classical.byContradiction fun hge => ?_
        have : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
        rw [this] at hins; cases hins
      have ht := List.all_eq_true.1 mroot_tab (s.cpu k).pc (List.mem_range.2 hlt)
      simp only [Bool.or_eq_true, beq_iff_eq, hp, hp2, false_or] at ht
      simpa [keeps, hins] using ht
    rw [hk] at h2
    exact h1 h2

set_option maxRecDepth 100000 in
/-- A record's two words are written only inside a section of the
mount lock. -/
theorem held_tab : (List.range 239).all (fun p => decide (heldP p) || (keeps "mroot" p && keeps "mcov" p)) = true := by
  unfold keeps; rw [prog_eq]; decide +kernel

theorem unheld_keeps {s : Sys n} (k : Fin n) (v : Nat) (h : ¬ heldP (s.cpu k).pc) :
    (step prog s k v).g "mroot" = s.g "mroot" ∧ (step prog s k v).g "mcov" = s.g "mcov" := by
  have key : ∀ w, (w = "mroot" ∨ w = "mcov") → (step prog s k v).g w = s.g w := fun w hw => by
    funext x
    refine step_keepsW (fun ins hins => ?_) x
    have hlt : (s.cpu k).pc < 239 := by
      refine Classical.byContradiction fun hge => ?_
      have : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
      rw [this] at hins; cases hins
    have ht := List.all_eq_true.1 held_tab (s.cpu k).pc (List.mem_range.2 hlt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, h, false_or, Bool.and_eq_true] at ht
    rcases hw with rfl | rfl
    · simpa [keeps, hins] using ht.1
    · simpa [keeps, hins] using ht.2
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

/-- info: 'Files.Mtabd.Inv0_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv0_step

end Files.Mtabd
