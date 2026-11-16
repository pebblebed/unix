-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRF
import devices.virtio.virtq_inv

/-!
# devices/virtio/virtq_tso.lean

The virtqueue's driver under x86-TSO (model/TSO.lean's store buffer:
a store waits in the CPU's buffer, a load reads the CPU's newest
buffered store to the word or else memory, a fence drains the
buffer, and the oldest entry reaches memory at any time). The
machine `T` is virtq.lean's with the driver's buffer; the device
reads and writes memory, never the buffer.

Two theorems, both against any device that cannot write the
driver's own words (`Hav`), so in particular a device within its
contract:

* `tso_reachH`: seen through its buffer (`view`: memory with the
  buffered stores applied), the driver's run under TSO is a run of
  the sequentially consistent machine. So the driver's accounting
  and every index it uses are as virtq_inv.lean proves them
  (`tso_pinv`, `tso_index_safe`): a buffered store changes nothing
  the driver sees, and the device cannot reach the driver's words in
  memory or in the buffer.
* `idx_last`: when the store of the available index is the next to
  reach memory, it is the only store in the buffer. The stores of
  `virtq_offer` to the descriptor's three fields and to the ring's
  slot are made before it (the listing: pcs 23, 24, 25 and 27 before
  pc 30, with the fence at pc 31 before any later store), so they
  have reached memory before it does: memory never holds an
  available index covering a descriptor whose stores are still
  buffered.

Not proved here: the areas' invariant (virtq_thm.lean, `Inv`) for
the machine `T` with a device within its contract, whose `take`
reads memory while the driver's stores to other descriptors wait:
that needs `idx_last` joined to `Inv` on the view, clause by clause
(PLAN.md, n1i, "left"). virtq_sim.py's `tso` mode checks the joined
statement on executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Virtq
open Model

/-- The machine under TSO: virtq.lean's, and the driver's buffer. -/
structure T where
  m : M
  buf : Buf

/-- What the driver sees: memory with its buffered stores applied. -/
def view (t : T) : M := { t.m with g := bufDrain t.m.g t.buf }

/-- The driver's next instruction, with its store buffer. -/
def tdrv (N : Nat) (t : T) (val : Nat) : T :=
  match (prog N)[t.m.c.pc]? with
  | none => t
  | some ins =>
    { m := { t.m with g := (execT t.m.g t.buf t.m.c val ins).1,
                      c := (execT t.m.g t.buf t.m.c val ins).2.2 },
      buf := (execT t.m.g t.buf t.m.c val ins).2.1 }

/-- The oldest buffered store reaches memory. -/
def tflush (t : T) : T :=
  match t.buf with
  | [] => t
  | e :: rest => { m := { t.m with g := t.m.g.set e.1 e.2.1 e.2.2 }, buf := rest }

inductive StepT (N : Nat) : T → T → Prop
  | drv (t : T) (val : Nat) : StepT N t (tdrv N t val)
  | flush (t : T) : StepT N t (tflush t)
  | dev {t : T} {m' : M} : Hav t.m m' → StepT N t { t with m := m' }

inductive ReachT (N : Nat) (t0 : T) : T → Prop
  | refl : ReachT N t0 t0
  | next {t t' : T} : ReachT N t0 t → StepT N t t' → ReachT N t0 t'

/-! ## The driver's run is a sequentially consistent one -/

/-- An instruction under TSO is the same instruction on the view. -/
theorem execT_view (g : Store) (b : Buf) (c : Cpu) (val : Nat) (ins : Instr) :
    bufDrain (execT g b c val ins).1 (execT g b c val ins).2.1 =
        (execInstr (bufDrain g b) c val ins).1 ∧
      (execT g b c val ins).2.2 = (execInstr (bufDrain g b) c val ins).2 := by
  cases ins <;>
    simp [execT, execInstr, bufDrain_snoc, bufRead_eq_bufDrain]

theorem view_tdrv (N : Nat) (t : T) (val : Nat) : view (tdrv N t val) = drv N (view t) val := by
  unfold tdrv drv
  show view (match (prog N)[t.m.c.pc]? with | none => t | some ins => _) =
    (match (prog N)[t.m.c.pc]? with | none => view t | some ins => _)
  cases h : (prog N)[t.m.c.pc]? with
  | none => rfl
  | some ins =>
    obtain ⟨e1, e2⟩ := execT_view t.m.g t.buf t.m.c val ins
    simp only [view]
    rw [e1, e2]

theorem view_tflush (t : T) : view (tflush t) = view t := by
  unfold tflush
  cases h : t.buf with
  | nil => simp [h]
  | cons e rest => simp [view, h, bufDrain_cons]

theorem view_dev {t : T} {m' : M} (h : Hav t.m m') : Hav (view t) (view { t with m := m' }) :=
  ⟨h.1, fun w i hw => bufDrain_agree t.buf m'.g t.m.g w i (h.2 w i hw)⟩

/-- **Under x86-TSO, seen through the driver's buffer, the machine's
run is a run of the sequentially consistent machine**, against any
device that cannot write the driver's own words. -/
theorem tso_reachH {N : Nat} {t0 t : T} (h : ReachT N t0 t) : ReachH N (view t0) (view t) := by
  induction h with
  | refl => exact .refl
  | next _ hs ih =>
    cases hs with
    | drv val => rw [view_tdrv]; exact .next ih (.drv _ val)
    | flush => rw [view_tflush]; exact ih
    | dev hd => exact .next ih (.dev (view_dev hd))

/-- The driver's accounting under TSO. -/
theorem tso_pinv {N : Nat} {t0 t : T} (h0 : PInv N (view t0)) (h : ReachT N t0 t) :
    PInv N (view t) :=
  pinv_reachH h0 (tso_reachH h)

/-- Every index inside its array under TSO. -/
theorem tso_index_safe {N : Nat} (hN : 0 < N) {t0 t : T} (h0 : PInv N (view t0))
    (h : ReachT N t0 t) {ins : Instr} {w : String} {e : Expr}
    (hi : (prog N)[t.m.c.pc]? = some ins) (hx : idxOf ins = some (w, e)) (hw : w ≠ "mem") :
    e.eval t.m.c < N :=
  index_safe hN (tso_pinv h0 h) (m := view t) hi hx hw

/-! ## The index's store reaches memory last -/

/-- The buffer's shape: no store of the available index waits; or
the driver is at the fence (pc 31) and one waits, the newest. -/
def Sh (t : T) : Prop :=
  (∀ e, e ∈ t.buf → e.1 ≠ "a_idx") ∨
    (t.m.c.pc = 31 ∧ ∃ pre v, t.buf = pre ++ [("a_idx", 0, v)] ∧ ∀ e, e ∈ pre → e.1 ≠ "a_idx")

/-- The one store of the available index is at pc 30. -/
theorem idx_store_at (N : Nat) {p : Nat} {r : Ref} {e : Expr}
    (h : (prog N)[p]? = some (.store r e)) (hr : r.name = "a_idx") : p = 30 := by
  by_cases hlt : p < 83
  · have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 ∨ p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47 ∨ p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 54 ∨ p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 ∨ p = 61 ∨ p = 62 ∨ p = 63 ∨ p = 64 ∨ p = 65 ∨ p = 66 ∨ p = 67 ∨ p = 68 ∨ p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 ∨ p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | (rw [prog_eq] at h
           simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
             Instr.store.injEq, reduceCtorEq, false_and, and_false] at h
           try (obtain ⟨rfl, -⟩ := h; simp [Ref.at, Ref.scalar] at hr))
  · have hn : (prog N)[p]? = none := by rw [List.getElem?_eq_none_iff, prog_len]; omega
    rw [hn] at h; cases h

theorem at30 (N : Nat) : (prog N)[30]? = some (.store (Ref.scalar "a_idx") (.var "a")) := by
  rw [prog_eq]; rfl

theorem at31 (N : Nat) : (prog N)[31]? = some .fence := by rw [prog_eq]; rfl

/-- What an instruction does to the buffer: nothing, a drain, or one
store appended. -/
theorem execT_buf (g : Store) (b : Buf) (c : Cpu) (val : Nat) (ins : Instr) :
    (execT g b c val ins).2.1 = b ∨ (execT g b c val ins).2.1 = [] ∨
      ∃ r e, ins = .store r e ∧ (execT g b c val ins).2.1 = b ++ [(r.name, r.eval c, e.eval c)] := by
  cases ins with
  | store r e => exact Or.inr (Or.inr ⟨r, e, rfl, rfl⟩)
  | _ => simp [execT]

theorem sh_tdrv {N : Nat} {t : T} (h : Sh t) (val : Nat) : Sh (tdrv N t val) := by
  unfold tdrv
  cases hi : (prog N)[t.m.c.pc]? with
  | none => exact h
  | some ins =>
    simp only
    rcases h with h | ⟨hp, -⟩
    · rcases execT_buf t.m.g t.buf t.m.c val ins with e | e | ⟨r, x, rfl, e⟩
      · left; simp only [e]; exact h
      · left; simp [e]
      · by_cases hr : r.name = "a_idx"
        · have hp := idx_store_at N hi hr
          rw [hp, at30] at hi
          simp only [Option.some.injEq, Instr.store.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          right
          refine ⟨by simp [execT, hp], t.buf, t.m.c.l "a", ?_, h⟩
          simp [e, Expr.eval]
        · left; simp only [e]
          intro e' he'
          rcases List.mem_append.1 he' with h1 | h1
          · exact h e' h1
          · simp at h1; rw [h1]; exact hr
    · rw [hp, at31] at hi
      simp only [Option.some.injEq] at hi
      subst hi
      left; simp [execT]

theorem sh_tflush {t : T} (h : Sh t) : Sh (tflush t) := by
  unfold tflush
  cases hb : t.buf with
  | nil => simp [Sh, hb]
  | cons e rest =>
    simp only
    rcases h with h | ⟨hp, pre, v, hpre, hn⟩
    · left; intro e' he'; exact h e' (by rw [hb]; exact List.mem_cons.2 (Or.inr he'))
    · rw [hb] at hpre
      cases pre with
      | nil =>
        simp at hpre
        left; simp [hpre.2]
      | cons a pre' =>
        simp at hpre
        right
        exact ⟨hp, pre', v, hpre.2, fun e' he' => hn e' (List.mem_cons.2 (Or.inr he'))⟩

theorem sh_reach {N : Nat} {t0 t : T} (h0 : Sh t0) (h : ReachT N t0 t) : Sh t := by
  induction h with
  | refl => exact h0
  | next _ hs ih =>
    cases hs with
    | drv val => exact sh_tdrv ih val
    | flush => exact sh_tflush ih
    | dev hd =>
      rcases ih with h | ⟨hp, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨by rw [hd.1]; exact hp, hx⟩

/-- **The available index's store reaches memory last**: under
x86-TSO, from an empty buffer, whenever the next store to reach
memory is the index's, no other store is in the driver's buffer, so
every store the driver made before it (the descriptor's fields and
the ring's slot among them) is already in memory. -/
theorem idx_last {N : Nat} {t0 t : T} (h0 : t0.buf = []) (h : ReachT N t0 t) {i v : Nat}
    {rest : Buf} (hb : t.buf = ("a_idx", i, v) :: rest) : rest = [] := by
  have hs : Sh t := sh_reach (Or.inl (by simp [h0])) h
  rcases hs with hn | ⟨-, pre, v', hpre, hn⟩
  · exact absurd rfl (hn _ (by rw [hb]; exact List.mem_cons.2 (Or.inl rfl)))
  · rw [hb] at hpre
    cases pre with
    | nil => simp at hpre; exact hpre.2
    | cons a pre' =>
      simp at hpre
      exact absurd (congrArg Prod.fst hpre.1).symm (hn a (List.mem_cons.2 (Or.inl rfl)))

/-- info: 'Devices.Virtq.tso_reachH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tso_reachH

/-- info: 'Devices.Virtq.idx_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idx_last

end Devices.Virtq
