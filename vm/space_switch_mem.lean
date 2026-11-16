-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Cut
import vm.space_switch_inv

/-!
# vm/space_switch_mem.lean

What the step theorem of vm/space_switch.lean's program is made of
(PLAN.md, v7c, step 2): the frames, the closers, and the eighteen
instructions that write memory, a theorem each (`mem9` to `mem116`).
The windows of the other instructions and `inv_step` are
vm/space_switch_step.lean.

A step that writes no memory changes one level of one CPU, so the
invariant is carried by `Inv.thr_local` or `Inv.stub_local` from that
level's own clauses at its new pc, each closed by the cut of
model/Cut.lean (`thr_fin`, `stub_fin`). A step that writes memory is
argued by name. The frame for the other CPUs is that a CPU's column
of the masks, its ccb.space and its CR3 are written by its own two
levels alone (`n ≤ 4096`, so no two CPUs' cells are one word:
`Inv.thr_col`, `Inv.stub_col`), and for an eviction that no cell of
its space's row is set while its initiator is inside the put
(`Ev.frame`; `Holds`: the space's thread is the initiator's, so no
other thread level's `T` is that space, and a handler's `T` is the
kernel space). The acknowledgement (`mem116`) is where the mask
matters: the stub is outside every switch of its CPU, so `Out` holds
of the column, and the handler has left ccb.space other than the
request's space, so the CPU's bit is out of that space's mask before
it stops owing.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VM.Switch
open Model

variable {n : Nat}

theorem step_other {m : Nat} (s : Sys m) (k j : Fin m) (v : Nat) (hjk : j ≠ k) :
    (Model.step prog s k v).cpu j = s.cpu j := by
  unfold Model.step
  split
  · rfl
  · simp [upd_apply, hjk]
  · simp [upd_apply, hjk]
  · simp [upd_apply, hjk]

theorem set_ne (g : Store) (nm : String) {i j : Nat} (v : Nat) (h : j ≠ i) : g.set nm i v nm j = g nm j := by
  simp [Store.set_def, h]

theorem swAt_out (g : Store) (c k T old : Nat) (hk : k < 2 ∨ 7 < k) : SwAt g c k T old :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem SwAt.mk2 {g : Store} {c T old : Nat} (h : old = g "space" c) : SwAt g c 2 T old :=
  ⟨fun _ => h, by omega, by omega, by omega, by omega⟩
theorem SwAt.to3 {g : Store} {c T old : Nat} (h : SwAt g c 2 T old) : SwAt g c 3 T old :=
  ⟨fun _ => h.o23 (Or.inl rfl), by omega, by omega, by omega, by omega⟩
theorem SwAt.to7 {g : Store} {c T old : Nat} (h : SwAt g c 6 T old) (h0 : old ≠ 0) (hT : old ≠ T) :
    SwAt g c 7 T old :=
  ⟨by omega, by omega, by omega, fun _ => h.o67 (Or.inl rfl), fun _ => ⟨h0, hT⟩⟩
/-- The switch whose old space was none or the target: after the
root load the column is the target's bit alone. -/
theorem SwAt.out6 {g : Store} {c T old : Nat} (h : SwAt g c 6 T old) (ho : old = 0 ∨ old = T) : Out g c := by
  obtain ⟨hs, hc, h2⟩ := h.o67 (Or.inl rfl)
  refine ⟨hc.trans hs.symm, fun X hX => ?_⟩
  rw [h2 X hX, hs]
  rcases ho with ho | ho
  · have : X ≠ old := by omega
    simp [this]
  · simp [ho]

theorem Out.cell_zero {g : Store} {c X : Nat} (h : Out g c) (hX : 1 ≤ X) (hne : g "space" c ≠ X) :
    g "cpus" (X * 4096 + c) = 0 := by
  rw [h.2 X hX]; simp [Ne.symm hne]

theorem upd_tt {β : Type} (f : Fin (n + n) → β) {c k : Fin n} (x : β) (h : c ≠ k) :
    upd f (thr k) x (thr c) = f (thr c) := upd_ne _ _ _ _ (fun e => h (thr_inj e))
theorem upd_ts {β : Type} (f : Fin (n + n) → β) (c k : Fin n) (x : β) :
    upd f (thr k) x (stub c) = f (stub c) := upd_ne _ _ _ _ (fun e => thr_ne_stub k c e.symm)
theorem upd_st {β : Type} (f : Fin (n + n) → β) (c k : Fin n) (x : β) :
    upd f (stub k) x (thr c) = f (thr c) := upd_ne _ _ _ _ (thr_ne_stub c k)
theorem upd_ss {β : Type} (f : Fin (n + n) → β) {c k : Fin n} (x : β) (h : c ≠ k) :
    upd f (stub k) x (stub c) = f (stub c) := upd_ne _ _ _ _ (fun e => h (stub_inj e))

/-- A step of thread level `k` that writes no memory. -/
theorem Inv.thr_local {s : Sys (n + n)} (h : Inv s) (k : Fin n) (A' : Cpu)
    (hT : Thr s.g k.val A') (hP : Pair s.g k.val A' (s.cpu (stub k))) (hE : Ev n s.g k.val A')
    (hO : ∀ d val, d < n → val = s.g "owe" (k.val * 4096 + d) → val ≠ 0 →
      ORng (s.cpu (thr k)) d val → ORng A' d val) :
    Inv { g := s.g, cpu := upd s.cpu (thr k) A', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, h.zc, h.zm⟩
  · by_cases hc : c = k
    · subst hc; show Thr s.g c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hT
    · show Thr s.g c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]; exact h.thrs c
  · show Stub s.g c.val (upd s.cpu (thr k) A' (stub c)); rw [upd_ts]; exact h.stubs c
  · show Pair s.g c.val (upd s.cpu (thr k) A' (thr c)) (upd s.cpu (thr k) A' (stub c))
    rw [upd_ts]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_tt _ _ hc]; exact h.pairs c
  · by_cases hc : c = k
    · subst hc; show Ev n s.g c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hE
    · show Ev n s.g c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]; exact h.evs c
  · intro i hi
    obtain ⟨q, d, e, hqd, h2, hr⟩ := h.owes i hi
    refine ⟨q, d, e, hqd, h2, ?_⟩
    show ORng (upd s.cpu (thr k) A' (thr q)) d.val (s.g "owe" i)
    by_cases hq : q = k
    · subst hq
      rw [upd_same]
      exact hO d.val _ d.isLt (by rw [e]) hi hr
    · rw [upd_tt _ _ hq]; exact hr

/-- A step of interrupt level `k` that writes no memory. -/
theorem Inv.stub_local {s : Sys (n + n)} (h : Inv s) (k : Fin n) (B' : Cpu)
    (hS : Stub s.g k.val B') (hP : Pair s.g k.val (s.cpu (thr k)) B') :
    Inv { g := s.g, cpu := upd s.cpu (stub k) B', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, h.zc, h.zm⟩
  · show Thr s.g c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]; exact h.thrs c
  · by_cases hc : c = k
    · subst hc; show Stub s.g c.val (upd s.cpu (stub c) B' (stub c)); rw [upd_same]; exact hS
    · show Stub s.g c.val (upd s.cpu (stub k) B' (stub c)); rw [upd_ss _ _ hc]; exact h.stubs c
  · show Pair s.g c.val (upd s.cpu (stub k) B' (thr c)) (upd s.cpu (stub k) B' (stub c))
    rw [upd_st]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_ss _ _ hc]; exact h.pairs c
  · show Ev n s.g c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]; exact h.evs c
  · intro i hi
    obtain ⟨q, d, e, hqd, h2, hr⟩ := h.owes i hi
    refine ⟨q, d, e, hqd, h2, ?_⟩
    show ORng (upd s.cpu (stub k) B' (thr q)) d.val (s.g "owe" i)
    rw [upd_st]; exact hr

/-! ## Frames: who reads what -/

theorem SwAt.frame {g g' : Store} {c k T old : Nat} (h : SwAt g c k T old)
    (hsp : g' "space" c = g "space" c) (hcr : g' "cr3" c = g "cr3" c)
    (hce : ∀ X, g' "cpus" (X * 4096 + c) = g "cpus" (X * 4096 + c)) : SwAt g' c k T old := by
  have h2 : Two g c T old → Two g' c T old := fun t X hX => by rw [hce]; exact t X hX
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, h.o7⟩
  · rw [hsp]; exact h.o23 hk
  · rw [hsp, hcr]; exact ⟨(h.o4 hk).1, (h.o4 hk).2.1, h2 (h.o4 hk).2.2⟩
  · rw [hsp, hcr]; exact ⟨(h.o5 hk).1, (h.o5 hk).2.1, h2 (h.o5 hk).2.2⟩
  · rw [hsp, hcr]; exact ⟨(h.o67 hk).1, (h.o67 hk).2.1, h2 (h.o67 hk).2.2⟩

theorem Out.frame {g g' : Store} {c : Nat} (h : Out g c)
    (hsp : g' "space" c = g "space" c) (hcr : g' "cr3" c = g "cr3" c)
    (hce : ∀ X, g' "cpus" (X * 4096 + c) = g "cpus" (X * 4096 + c)) : Out g' c := by
  refine ⟨by rw [hsp, hcr]; exact h.1, fun X hX => ?_⟩
  rw [hce, hsp]; exact h.2 X hX

/-- A thread level reads `own` where it holds, and its own column. -/
theorem Thr.frame {g g' : Store} {c : Nat} {A : Cpu} (h : Thr g c A)
    (hown : ∀ X, Holds A X → g' "own" X = g "own" X)
    (hsp : g' "space" c = g "space" c) (hcr : g' "cr3" c = g "cr3" c)
    (hce : ∀ X, g' "cpus" (X * 4096 + c) = g "cpus" (X * 4096 + c)) : Thr g' c A :=
  { h with
    hold := fun X hX => by rw [hown X hX]; exact h.hold X hX
    okE := h.okE.frame hsp hcr hce
    okS := h.okS.frame hsp hcr hce
    curS := fun a b => by rw [hsp]; exact h.curS a b
    postS := fun a b => by rw [hsp]; exact h.postS a b }

/-- An interrupt level reads its own column, and what its CPU owes. -/
theorem Stub.frame {g g' : Store} {c : Nat} {B : Cpu} (h : Stub g c B)
    (hsp : g' "space" c = g "space" c) (hcr : g' "cr3" c = g "cr3" c)
    (hce : ∀ X, g' "cpus" (X * 4096 + c) = g "cpus" (X * 4096 + c))
    (howe : 101 ≤ B.pc → B.pc ≤ 116 → B.l "arg" ≠ 0 →
      g' "owe" (B.l "q" * 4096 + c) = g "owe" (B.l "q" * 4096 + c)) : Stub g' c B :=
  { h with
    okI := h.okI.frame hsp hcr hce
    argI := fun a b d => by rw [howe a b d]; exact h.argI a b d
    curI := fun a => by rw [hsp]; exact h.curI a
    postI := fun a b => by rw [hsp]; exact h.postI a b }

/-- An idle interrupt level has no clause in force. -/
theorem Stub.idle (g : Store) (c : Nat) {B : Cpu} (hB : B.pc = 0) : Stub g c B := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, by omega, by omega, by omega⟩
  rw [hB]; exact swAt_out _ _ _ _ _ (by omega)

theorem Pair.frame {g g' : Store} {c : Nat} {A B : Cpu} (h : Pair g c A B)
    (hsp : g' "space" c = g "space" c) (hcr : g' "cr3" c = g "cr3" c)
    (hce : ∀ X, g' "cpus" (X * 4096 + c) = g "cpus" (X * 4096 + c)) : Pair g' c A B :=
  ⟨h.disc, fun a b d => (h.okO a b d).frame hsp hcr hce⟩

/-- An eviction reads its copy, what its targets owe, and its space's
row of the masks, of which it needs only that no bit is newly set;
and a target may stop owing once its bit is out of the row. -/
theorem Ev.frame {g g' : Store} {c : Nat} {A : Cpu} (h : Ev n g c A)
    (hmem : ∀ d, d < 4096 → g' "members" (c * 4096 + d) = g "members" (c * 4096 + d))
    (howe : ∀ d, d < 4096 → g' "owe" (c * 4096 + d) = g "owe" (c * 4096 + d) ∨
      (g' "owe" (c * 4096 + d) = 0 ∧ (46 ≤ A.pc → A.pc ≤ 94 → g' "cpus" (A.l "S" * 4096 + d) = 0)))
    (hcell : 46 ≤ A.pc → A.pc ≤ 94 → ∀ d, d < 4096 →
      g' "cpus" (A.l "S" * 4096 + d) = g "cpus" (A.l "S" * 4096 + d) ∨ g' "cpus" (A.l "S" * 4096 + d) = 0)
    (hn : n ≤ 4096) (hcn : c < n) : Ev n g' c A := by
  refine { h with rd := ?_, rdx := ?_, pu := ?_, pux := ?_, sx := ?_, sf := ?_, wt := ?_, wd := ?_ }
  · intro a b d hd hc
    rw [hmem d (by omega)]
    refine h.rd a b d hd (fun e => hc ?_)
    rcases hcell a b d (by omega) with e' | e'
    · rw [e', e]
    · exact e'
  · intro a hc
    refine h.rdx a (fun e => hc ?_)
    rcases hcell (by omega) (by omega) _ (h.tlt (Or.inl ⟨by omega, by omega⟩)) with e' | e'
    · rw [e', e]
    · exact e'
  · intro a b d hd hc
    have hc0 : g "cpus" (A.l "S" * 4096 + d) ≠ 0 := fun e => hc (by
      rcases hcell (by omega) b d (by omega) with e' | e'
      · rw [e', e]
      · exact e')
    rcases howe d (by omega) with e' | ⟨_, e'⟩
    · rw [e']; exact h.pu a b d hd hc0
    · exact absurd (e' (by omega) b) hc
  · intro a; rw [hmem _ (h.tlt (by omega))]; exact h.pux a
  · intro a; rw [hmem _ (by omega)]; exact h.sx a
  · intro a b
    rcases hcell (by omega) b c (by omega) with e' | e'
    · rw [e']; exact h.sf a b
    · exact e'
  · intro a b d hd hw
    rcases howe d (by omega) with e' | ⟨e', _⟩
    · rw [e']; exact h.wt a b d hd hw
    · exact e'
  · intro a b
    rcases howe _ (h.tlt (by omega)) with e' | ⟨e', _⟩
    · rw [e']; exact h.wd a b
    · exact e'

/-! ## A column's writes -/

theorem SwAt.join {g : Store} {c T old : Nat} (ho : Out g c) (hold : old = g "space" c) :
    SwAt (g.set "cpus" (T * 4096 + c) 1) c 4 T old := by
  refine ⟨by omega, fun _ => ⟨?_, ?_, fun X hX => ?_⟩, by omega, by omega, by omega⟩
  · simp [Store.set_def, hold]
  · simp [Store.set_def, hold, ho.1]
  · by_cases hXT : X = T
    · subst hXT; simp [Store.set_def]
    · have : X * 4096 + c ≠ T * 4096 + c := by omega
      simp only [Store.set_def, this, and_false, ite_false]
      rw [ho.2 X hX, hold]; simp [hXT]

theorem SwAt.store {g : Store} {c T old : Nat} (h : SwAt g c 4 T old) :
    SwAt (g.set "space" c T) c 5 T old := by
  obtain ⟨_, hc, h2⟩ := h.o4 rfl
  refine ⟨by omega, by omega, fun _ => ⟨by simp [Store.set_def], by simpa [Store.set_def] using hc,
    fun X hX => by simpa [Store.set_def] using h2 X hX⟩, by omega, by omega⟩

theorem SwAt.load {g : Store} {c T old : Nat} (h : SwAt g c 5 T old) :
    SwAt (g.set "cr3" c T) c 6 T old := by
  obtain ⟨hs, _, h2⟩ := h.o5 rfl
  refine ⟨by omega, by omega, by omega, fun _ => ⟨by simpa [Store.set_def] using hs, by simp [Store.set_def],
    fun X hX => by simpa [Store.set_def] using h2 X hX⟩, by omega⟩

/-- The leave's exchange: the column is the target's bit alone. -/
theorem SwAt.leave {g : Store} {c T old : Nat} (h : SwAt g c 7 T old) :
    Out (g.set "cpus" (old * 4096 + c) 0) c := by
  obtain ⟨hs, hc, h2⟩ := h.o67 (Or.inr rfl)
  obtain ⟨h0, hT⟩ := h.o7 rfl
  refine ⟨by simp [Store.set_def, hs, hc], fun X hX => ?_⟩
  by_cases hXo : X = old
  · subst hXo; simp [Store.set_def, hs, hT]
  · have : X * 4096 + c ≠ old * 4096 + c := by omega
    simp only [Store.set_def, this, and_false, ite_false]
    rw [h2 X hX]; simp [hXo, hs, Store.set_def]

/-- Thread level `k` writes a word of its own column: its ccb.space,
its CR3, a cell of its column of the masks. A cell it sets is of no
space under eviction by another CPU. -/
theorem Inv.thr_col {s : Sys (n + n)} (hn : n ≤ 4096) (h : Inv s) (k : Fin n)
    (hidle : (s.cpu (stub k)).pc = 0) (g' : Store) (A' : Cpu)
    (hown : ∀ X, g' "own" X = s.g "own" X) (hmem : ∀ i, g' "members" i = s.g "members" i)
    (howe : ∀ i, g' "owe" i = s.g "owe" i)
    (hsp : ∀ c, c ≠ k.val → g' "space" c = s.g "space" c) (hcr : ∀ c, c ≠ k.val → g' "cr3" c = s.g "cr3" c)
    (hce : ∀ X c, c < 4096 → c ≠ k.val → g' "cpus" (X * 4096 + c) = s.g "cpus" (X * 4096 + c))
    (hdn : ∀ X, g' "cpus" (X * 4096 + k.val) = s.g "cpus" (X * 4096 + k.val) ∨
      g' "cpus" (X * 4096 + k.val) = 0 ∨
      ∀ c : Fin n, c ≠ k → 46 ≤ (s.cpu (thr c)).pc → (s.cpu (thr c)).pc ≤ 94 → (s.cpu (thr c)).l "S" ≠ X)
    (hT : Thr g' k.val A') (hP : Pair g' k.val A' (s.cpu (stub k))) (hE : Ev n g' k.val A')
    (hO : ∀ d val, d < n → val = s.g "owe" (k.val * 4096 + d) → val ≠ 0 →
      ORng (s.cpu (thr k)) d val → ORng A' d val) :
    Inv { g := g', cpu := upd s.cpu (thr k) A', ctx := s.ctx } := by
  have hne : ∀ c : Fin n, c ≠ k → c.val ≠ k.val := fun c hc e => hc (Fin.ext e)
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hc : c = k
    · subst hc; show Thr g' c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hT
    · show Thr g' c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]
      exact (h.thrs c).frame (fun X _ => hown X) (hsp _ (hne c hc)) (hcr _ (hne c hc))
        (fun X => hce X _ (by omega) (hne c hc))
  · show Stub g' c.val (upd s.cpu (thr k) A' (stub c)); rw [upd_ts]
    by_cases hc : c = k
    · subst hc; exact Stub.idle _ _ hidle
    · exact (h.stubs c).frame (hsp _ (hne c hc)) (hcr _ (hne c hc)) (fun X => hce X _ (by omega) (hne c hc))
        (fun _ _ _ => howe _)
  · show Pair g' c.val (upd s.cpu (thr k) A' (thr c)) (upd s.cpu (thr k) A' (stub c))
    rw [upd_ts]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_tt _ _ hc]
      exact (h.pairs c).frame (hsp _ (hne c hc)) (hcr _ (hne c hc)) (fun X => hce X _ (by omega) (hne c hc))
  · by_cases hc : c = k
    · subst hc; show Ev n g' c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hE
    · show Ev n g' c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]
      refine (h.evs c).frame (fun d _ => hmem _) (fun d _ => Or.inl (howe _)) (fun a b d hd => ?_) hn c.isLt
      by_cases hdk : d = k.val
      · subst hdk
        rcases hdn ((s.cpu (thr c)).l "S") with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd rfl (e c hc a b)
      · exact Or.inl (hce _ d hd hdk)
  · intro i hi
    have hi0 : s.g "owe" i ≠ 0 := by rw [← howe]; exact hi
    obtain ⟨q, d, e, hqd, h2, hr⟩ := h.owes i hi0
    refine ⟨q, d, e, hqd, ?_, ?_⟩
    · show 2 ≤ g' "owe" i; rw [howe]; exact h2
    · show ORng (upd s.cpu (thr k) A' (thr q)) d.val (g' "owe" i)
      rw [howe]
      by_cases hq : q = k
      · subst hq; rw [upd_same]; exact hO d.val _ d.isLt (by rw [e]) hi0 hr
      · rw [upd_tt _ _ hq]; exact hr
  · intro X d hd1 hd2
    show g' "cpus" (X * 4096 + d) = 0
    rw [hce X d hd2 (by omega)]; exact h.zc X d hd1 hd2
  · intro r d hd1 hd2
    show g' "members" (r * 4096 + d) = 0
    rw [hmem]; exact h.zm r d hd1 hd2

/-- Interrupt level `k` writes a word of its CPU's column. Its thread
level stands at an unmasked pc, and what that level's clauses read of
the column is given (`hTk`, `hEk`). -/
theorem Inv.stub_col {s : Sys (n + n)} (hn : n ≤ 4096) (h : Inv s) (k : Fin n) (g' : Store) (B' : Cpu)
    (hown : ∀ X, g' "own" X = s.g "own" X) (hmem : ∀ i, g' "members" i = s.g "members" i)
    (howe : ∀ i, g' "owe" i = s.g "owe" i)
    (hsp : ∀ c, c ≠ k.val → g' "space" c = s.g "space" c) (hcr : ∀ c, c ≠ k.val → g' "cr3" c = s.g "cr3" c)
    (hce : ∀ X c, c < 4096 → c ≠ k.val → g' "cpus" (X * 4096 + c) = s.g "cpus" (X * 4096 + c))
    (hdn : ∀ X, g' "cpus" (X * 4096 + k.val) = s.g "cpus" (X * 4096 + k.val) ∨
      g' "cpus" (X * 4096 + k.val) = 0 ∨
      ∀ c : Fin n, c ≠ k → 46 ≤ (s.cpu (thr c)).pc → (s.cpu (thr c)).pc ≤ 94 → (s.cpu (thr c)).l "S" ≠ X)
    (hTk : Thr g' k.val (s.cpu (thr k))) (hEk : Ev n g' k.val (s.cpu (thr k)))
    (hS : Stub g' k.val B') (hP : Pair g' k.val (s.cpu (thr k)) B') :
    Inv { g := g', cpu := upd s.cpu (stub k) B', ctx := s.ctx } := by
  have hne : ∀ c : Fin n, c ≠ k → c.val ≠ k.val := fun c hc e => hc (Fin.ext e)
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · show Thr g' c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]
    by_cases hc : c = k
    · subst hc; exact hTk
    · exact (h.thrs c).frame (fun X _ => hown X) (hsp _ (hne c hc)) (hcr _ (hne c hc))
        (fun X => hce X _ (by omega) (hne c hc))
  · by_cases hc : c = k
    · subst hc; show Stub g' c.val (upd s.cpu (stub c) B' (stub c)); rw [upd_same]; exact hS
    · show Stub g' c.val (upd s.cpu (stub k) B' (stub c)); rw [upd_ss _ _ hc]
      exact (h.stubs c).frame (hsp _ (hne c hc)) (hcr _ (hne c hc)) (fun X => hce X _ (by omega) (hne c hc))
        (fun _ _ _ => howe _)
  · show Pair g' c.val (upd s.cpu (stub k) B' (thr c)) (upd s.cpu (stub k) B' (stub c))
    rw [upd_st]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_ss _ _ hc]
      exact (h.pairs c).frame (hsp _ (hne c hc)) (hcr _ (hne c hc)) (fun X => hce X _ (by omega) (hne c hc))
  · show Ev n g' c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]
    by_cases hc : c = k
    · subst hc; exact hEk
    · refine (h.evs c).frame (fun d _ => hmem _) (fun d _ => Or.inl (howe _)) (fun a b d hd => ?_) hn c.isLt
      by_cases hdk : d = k.val
      · subst hdk
        rcases hdn ((s.cpu (thr c)).l "S") with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd rfl (e c hc a b)
      · exact Or.inl (hce _ d hd hdk)
  · intro i hi
    have hi0 : s.g "owe" i ≠ 0 := by rw [← howe]; exact hi
    obtain ⟨q, d, e, hqd, h2, hr⟩ := h.owes i hi0
    refine ⟨q, d, e, hqd, ?_, ?_⟩
    · show 2 ≤ g' "owe" i; rw [howe]; exact h2
    · show ORng (upd s.cpu (stub k) B' (thr q)) d.val (g' "owe" i)
      rw [howe, upd_st]; exact hr
  · intro X d hd1 hd2
    show g' "cpus" (X * 4096 + d) = 0
    rw [hce X d hd2 (by omega)]; exact h.zc X d hd1 hd2
  · intro r d hd1 hd2
    show g' "members" (r * 4096 + d) = 0
    rw [hmem]; exact h.zm r d hd1 hd2

/-- A thread level at an unmasked pc while its stub writes the
column: it reads `own`, and of ccb.space only that it is not the
space of its own eviction, which the kernel space is not. -/
theorem Thr.unmasked {g g' : Store} {c : Nat} {A : Cpu} (h : Thr g c A) (hm : ¬ masked A.pc)
    (hown : ∀ X, g' "own" X = g "own" X)
    (hsp : g' "space" c = g "space" c ∨ g' "space" c = 1) : Thr g' c A := by
  simp only [masked] at hm
  have hS2 : 43 ≤ A.pc → A.pc ≤ 94 → 2 ≤ A.l "S" := fun a b =>
    (h.hold _ ⟨h.sN a b, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))⟩).2
  refine { h with hold := ?_, okE := ?_, okS := ?_, curS := ?_, postS := ?_ }
  · intro X hX; rw [hown]; exact h.hold X hX
  · exact swAt_out _ _ _ _ _ (by omega)
  · exact swAt_out _ _ _ _ _ (by omega)
  · intro a b
    rcases hsp with e | e
    · rw [e]; exact h.curS a b
    · rw [e, h.argS (by omega) (by omega)]; have := hS2 (by omega) (by omega); omega
  · intro a b
    rcases hsp with e | e
    · rw [e]; exact h.postS a b
    · rw [e]; have := hS2 (by omega) (by omega); omega

/-- A step of thread level `k`, each part given. -/
theorem Inv.thr_mem {s : Sys (n + n)} (h : Inv s) (k : Fin n) (g' : Store) (A' : Cpu)
    (hT : Thr g' k.val A') (hP : Pair g' k.val A' (s.cpu (stub k))) (hE : Ev n g' k.val A')
    (fT : ∀ c : Fin n, c ≠ k → Thr g' c.val (s.cpu (thr c)))
    (fS : ∀ c : Fin n, Stub g' c.val (s.cpu (stub c)))
    (fP : ∀ c : Fin n, c ≠ k → Pair g' c.val (s.cpu (thr c)) (s.cpu (stub c)))
    (fE : ∀ c : Fin n, c ≠ k → Ev n g' c.val (s.cpu (thr c)))
    (hO : Owes { g := g', cpu := upd s.cpu (thr k) A', ctx := s.ctx })
    (hzc : Zc n g') (hzm : Zm n g') :
    Inv { g := g', cpu := upd s.cpu (thr k) A', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, hO, hzc, hzm⟩
  · by_cases hc : c = k
    · subst hc; show Thr g' c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hT
    · show Thr g' c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]; exact fT c hc
  · show Stub g' c.val (upd s.cpu (thr k) A' (stub c)); rw [upd_ts]; exact fS c
  · show Pair g' c.val (upd s.cpu (thr k) A' (thr c)) (upd s.cpu (thr k) A' (stub c))
    rw [upd_ts]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_tt _ _ hc]; exact fP c hc
  · by_cases hc : c = k
    · subst hc; show Ev n g' c.val (upd s.cpu (thr c) A' (thr c)); rw [upd_same]; exact hE
    · show Ev n g' c.val (upd s.cpu (thr k) A' (thr c)); rw [upd_tt _ _ hc]; exact fE c hc

/-- A step of interrupt level `k`, each part given. -/
theorem Inv.stub_mem {s : Sys (n + n)} (h : Inv s) (k : Fin n) (g' : Store) (B' : Cpu)
    (hS : Stub g' k.val B') (hP : Pair g' k.val (s.cpu (thr k)) B')
    (fT : ∀ c : Fin n, Thr g' c.val (s.cpu (thr c)))
    (fS : ∀ c : Fin n, c ≠ k → Stub g' c.val (s.cpu (stub c)))
    (fP : ∀ c : Fin n, c ≠ k → Pair g' c.val (s.cpu (thr c)) (s.cpu (stub c)))
    (fE : ∀ c : Fin n, Ev n g' c.val (s.cpu (thr c)))
    (hO : Owes { g := g', cpu := upd s.cpu (stub k) B', ctx := s.ctx })
    (hzc : Zc n g') (hzm : Zm n g') :
    Inv { g := g', cpu := upd s.cpu (stub k) B', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, hO, hzc, hzm⟩
  · show Thr g' c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]; exact fT c
  · by_cases hc : c = k
    · subst hc; show Stub g' c.val (upd s.cpu (stub c) B' (stub c)); rw [upd_same]; exact hS
    · show Stub g' c.val (upd s.cpu (stub k) B' (stub c)); rw [upd_ss _ _ hc]; exact fS c hc
  · show Pair g' c.val (upd s.cpu (stub k) B' (thr c)) (upd s.cpu (stub k) B' (stub c))
    rw [upd_st]
    by_cases hc : c = k
    · subst hc; rw [upd_same]; exact hP
    · rw [upd_ss _ _ hc]; exact fP c hc
  · show Ev n g' c.val (upd s.cpu (stub k) B' (thr c)); rw [upd_st]; exact fE c

/-- The words of the columns and the eviction as they were: a store
to another word (`own`, `gone`) changes none of them. -/
structure Same (g g' : Store) : Prop where
  sp : ∀ i, g' "space" i = g "space" i
  cr : ∀ i, g' "cr3" i = g "cr3" i
  ce : ∀ i, g' "cpus" i = g "cpus" i
  me : ∀ i, g' "members" i = g "members" i
  ow : ∀ i, g' "owe" i = g "owe" i

theorem Same.stub {g g' : Store} (e : Same g g') {c : Nat} {B : Cpu} (h : Stub g c B) : Stub g' c B :=
  h.frame (e.sp _) (e.cr _) (fun _ => e.ce _) (fun _ _ _ => e.ow _)
theorem Same.pair {g g' : Store} (e : Same g g') {c : Nat} {A B : Cpu} (h : Pair g c A B) : Pair g' c A B :=
  h.frame (e.sp _) (e.cr _) (fun _ => e.ce _)
theorem Same.ev {g g' : Store} (e : Same g g') {c : Nat} {A : Cpu} (h : Ev n g c A) (hn : n ≤ 4096)
    (hc : c < n) : Ev n g' c A :=
  h.frame (fun _ _ => e.me _) (fun _ _ => Or.inl (e.ow _)) (fun _ _ _ _ => Or.inl (e.ce _)) hn hc
theorem Same.zc {g g' : Store} (e : Same g g') (h : Zc n g) : Zc n g' := fun X d a b => by
  show g' "cpus" (X * 4096 + d) = 0; rw [e.ce]; exact h X d a b
theorem Same.zm {g g' : Store} (e : Same g g') (h : Zm n g) : Zm n g' := fun r d a b => by
  show g' "members" (r * 4096 + d) = 0; rw [e.me]; exact h r d a b

/-- `Owes` when one thread level moved and `owe` did not change. -/
theorem Owes.thr_same {s : Sys (n + n)} (h : Owes s) (k : Fin n) (g' : Store) (A' : Cpu)
    (howe : ∀ i, g' "owe" i = s.g "owe" i)
    (hO : ∀ d val, d < n → val = s.g "owe" (k.val * 4096 + d) → val ≠ 0 →
      ORng (s.cpu (thr k)) d val → ORng A' d val) :
    Owes { g := g', cpu := upd s.cpu (thr k) A', ctx := s.ctx } := by
  intro i hi
  have hi0 : s.g "owe" i ≠ 0 := by rw [← howe]; exact hi
  obtain ⟨q, d, e, hqd, h2, hr⟩ := h i hi0
  refine ⟨q, d, e, hqd, ?_, ?_⟩
  · show 2 ≤ g' "owe" i; rw [howe]; exact h2
  · show ORng (upd s.cpu (thr k) A' (thr q)) d.val (g' "owe" i)
    rw [howe]
    by_cases hq : q = k
    · subst hq; rw [upd_same]; exact hO d.val _ d.isLt (by rw [e]) hi0 hr
    · rw [upd_tt _ _ hq]; exact hr

/-! ## The closers -/

open Lean.Parser.Tactic in
/-- The cut's `simp only`, with this module's definitions. -/
syntax "sw_cut " "[" simpLemma,* "]" (location)? : tactic
macro_rules
  | `(tactic| sw_cut [$ls,*] $[$loc]?) =>
    `(tactic| cut_simp [$ls,*, upd_apply, Store.set_def, String.reduceEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT,
        Nat.reduceGT, Nat.reduceLeDiff, Nat.lt_irrefl, Nat.le_refl, ne_eq, rdF, pf, wf, masked, Nat.not_lt,
        Nat.not_le, reduceCtorEq, Nat.reduceEqDiff, Nat.add_one_ne_zero, not_false_eq_true] $[$loc]?)

open Lean.Parser.Tactic in
/-- A branch's pc decided by the facts given. -/
syntax "br_simp " "[" simpLemma,* "]" : tactic
macro_rules
  | `(tactic| br_simp [$ls,*]) =>
    `(tactic| simp only [$ls,*, beq_self_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
        Bool.and_eq_true, Bool.or_eq_true, not_true_eq_false, not_false_eq_true, and_self, and_true, true_and,
        and_false, false_and, or_true, true_or, or_false, false_or, ↓reduceIte, Nat.lt_irrefl, Nat.reduceBEq,
        Nat.reduceBNe, Nat.reduceEqDiff, Nat.reduceLT, Decidable.not_not, Bool.true_eq_false, Bool.false_eq_true,
        decide_true, decide_false, bne_self_eq_false, Bool.not_eq_true])

set_option hygiene false in
/-- The thread level's clauses at its new pc, each closed by the cut
or by `t`. -/
macro "thr_T " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨kat, kidc, kdo, kme, ktE, kattN, ktS, kx2, kh18, kh19, ks42, ksN, khold, kokE, kokS, kargS,
                     kcurS, kpostS⟩ := h.thrs k
             (sw_cut [$hp:ident] at kat kdo kme ktE kattN ktS kx2 kh18 kh19 ks42 ksN kokE kokS kargS kcurS kpostS) <;>
             (constructor <;> (try sw_cut [$hp:ident]) <;> (try simp only [kme]) <;> intros <;>
               first | omega | assumption | (apply swAt_out; omega)
                     | (apply khold; sw_cut [$hp:ident, Holds] at *; omega) | $t)))

set_option hygiene false in
macro "thr_P " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨kdisc, kokO⟩ := h.pairs k
             (sw_cut [$hp:ident, hidle] at kdisc kokO) <;>
             (constructor <;> (try sw_cut [$hp:ident, hidle]) <;> intros <;>
               first | omega | assumption | $t)))

set_option hygiene false in
macro "thr_Eof " e:term:max hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨krd, krdx, krdn, ktlt, kpu, kpux, kpu55, ksx, ksf, kwt, kwd, kdx, kdead⟩ := $e
             have kme := (h.thrs k).me
             (sw_cut [$hp:ident] at kme krd krdx krdn ktlt kpu kpux kpu55 ksx ksf kwt kwd kdx kdead) <;>
             (constructor <;> (try sw_cut [$hp:ident]) <;> (try simp only [kme]) <;> intros <;>
               first | omega | assumption
                     | (rename_i d hd hc
                        first
                        | (have q1 := krd d hd hc; have q2 := kpu d hd hc; omega)
                        | (have q1 := krd d hd hc; omega)
                        | (have q2 := kpu d hd hc; omega)
                        | (have q3 := kwt d hd; omega))
                     | $t)))

set_option hygiene false in
macro "thr_E " hp:ident " with " t:tacticSeq : tactic => `(tactic| thr_Eof (h.evs k) $hp with $t)

set_option hygiene false in
macro "thr_O " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (intro d val hd hval hne hr
             obtain ⟨rlo, rhi, rval, rpu, rwa⟩ := hr
             (sw_cut [$hp:ident] at rlo rhi rval rpu rwa) <;>
             (first | omega | (constructor <;> (try sw_cut [$hp:ident]) <;> intros <;>
                first | omega | assumption | $t))))

set_option hygiene false in
/-- A thread level's step that writes no memory, whole; `t` closes
what the cut leaves. -/
macro "thr_fin " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (refine Inv.thr_local h k _ ?_ ?_ ?_ ?_
             · thr_T $hp with $t
             · thr_P $hp with $t
             · thr_E $hp with $t
             · thr_O $hp with $t))

macro "thr_fin " hp:ident : tactic => `(tactic| thr_fin $hp with skip)

set_option hygiene false in
/-- The interrupt level's clauses at its new pc. -/
macro "stub_S " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨kat, kdo, kme, ktI, kokI, kargI, kargN, kcurI, kpostI⟩ := h.stubs k
             (sw_cut [$hp:ident] at kat kdo kme ktI kokI kargI kargN kcurI kpostI) <;>
             (constructor <;> (try sw_cut [$hp:ident]) <;> (try simp only [kme]) <;> intros <;>
               first | omega | assumption | (apply swAt_out; omega) | $t)))

set_option hygiene false in
macro "stub_P " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (obtain ⟨kdisc, kokO⟩ := h.pairs k
             (sw_cut [$hp:ident] at kdisc kokO) <;>
             (constructor <;> (try sw_cut [$hp:ident]) <;> intros <;>
               first | omega | assumption | (apply kokO <;> assumption)
                     | (have hm := hst $hp; simp only [masked] at hm; omega) | $t)))

set_option hygiene false in
/-- An interrupt level's step that writes no memory, whole. -/
macro "stub_fin " hp:ident " with " t:tacticSeq : tactic =>
  `(tactic| (refine Inv.stub_local h k _ ?_ ?_
             · stub_S $hp with $t
             · stub_P $hp with $t))

macro "stub_fin " hp:ident : tactic => `(tactic| stub_fin $hp with skip)

/-! ## The eighteen stores -/

/-- pc 30: the join's exchange, the copy's switch. -/
theorem mem30 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 30) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okE; simp only [hp, Nat.reduceSub] at hsw
  have ktE' := kT.tE (by omega) (by omega)
  have katt := kT.attN (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hk := kT.hold _ ⟨katt, Or.inl rfl⟩
  have hout := (h.pairs k).okO (Or.inl (by omega)) (by omega) (by omega)
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (thr k)).l "T"
    · right; right
      intro c hc a b e
      have hS := (h.thrs c).sN (by omega) b
      have hc' := (h.thrs c).hold _ ⟨hS, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, b, rfl⟩)))⟩
      rw [e, hX, ktE', hk.1] at hc'
      exact hc (Fin.ext (by omega))
    · exact Or.inl (set_ne _ _ _ (by omega))
  · thr_T hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)
  · thr_P hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)
  · thr_E hp with skip
  · thr_O hp with skip

/-- pc 31: the store of ccb.space, the copy's switch. -/
theorem mem31 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 31) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okE; simp only [hp, Nat.reduceSub] at hsw
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · thr_T hp with (first | exact SwAt.store hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.store hsw | omega | skip)
  · thr_E hp with skip
  · thr_O hp with skip

/-- pc 32: the root load, the copy's switch. -/
theorem mem32 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 32) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okE; simp only [hp, Nat.reduceSub] at hsw
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · thr_T hp with (first | exact SwAt.load hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.load hsw | omega | skip)
  · thr_E hp with skip
  · thr_O hp with skip

/-- pc 34: the leave's exchange, the copy's switch. -/
theorem mem34 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 34) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okE; simp only [hp, Nat.reduceSub] at hsw
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (thr k)).l "old"
    · subst hX; exact Or.inr (Or.inl (by simp [Store.set_def]))
    · exact Or.inl (set_ne _ _ _ (by omega))
  · thr_T hp with (first | exact SwAt.leave hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.leave hsw | omega | skip)
  · thr_E hp with skip
  · thr_O hp with skip

/-- pc 68: the join's exchange, the initiator's own handler's. -/
theorem mem68 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 68) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okS; simp only [hp, Nat.reduceSub] at hsw
  have ktS' := kT.tS (by omega) (by omega)
  have hS0 := kT.sN (by omega) (by omega)
  have hS2 := (kT.hold _ ⟨hS0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))⟩).2
  have hout := (h.pairs k).okO (Or.inl (by omega)) (by omega) (by omega)
  have hE0 : Ev n (s.g.set "cpus" ((s.cpu (thr k)).l "T" * 4096 + k.val) 1) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (set_ne _ _ _ (by omega))) hn k.isLt
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (thr k)).l "T"
    · right; right
      intro c hc a b e
      have hS := (h.thrs c).sN (by omega) b
      have hc' := (h.thrs c).hold _ ⟨hS, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, b, rfl⟩)))⟩
      omega
    · exact Or.inl (set_ne _ _ _ (by omega))
  · thr_T hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)
  · thr_P hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)
  · thr_Eof hE0 hp with skip
  · thr_O hp with skip

/-- pc 69: the store of ccb.space, the initiator's own handler's. -/
theorem mem69 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 69) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okS; simp only [hp, Nat.reduceSub] at hsw
  have ktS' := kT.tS (by omega) (by omega)
  have hS0 := kT.sN (by omega) (by omega)
  have hS2 := (kT.hold _ ⟨hS0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "space" k.val ((s.cpu (thr k)).l "T")) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (by simp [Store.set_def])) hn k.isLt
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · thr_T hp with (first | exact SwAt.store hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.store hsw | omega | skip)
  · thr_Eof hE0 hp with skip
  · thr_O hp with skip

/-- pc 70: the root load, the initiator's own handler's. -/
theorem mem70 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 70) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okS; simp only [hp, Nat.reduceSub] at hsw
  have ktS' := kT.tS (by omega) (by omega)
  have hS0 := kT.sN (by omega) (by omega)
  have hS2 := (kT.hold _ ⟨hS0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "cr3" k.val ((s.cpu (thr k)).l "T")) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (by simp [Store.set_def])) hn k.isLt
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · thr_T hp with (first | exact SwAt.load hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.load hsw | omega | skip)
  · thr_Eof hE0 hp with skip
  · thr_O hp with skip

/-- pc 72: the leave's exchange, the initiator's own handler's. -/
theorem mem72 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 72) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have hsw := kT.okS; simp only [hp, Nat.reduceSub] at hsw
  have ktS' := kT.tS (by omega) (by omega)
  have hS0 := kT.sN (by omega) (by omega)
  have hS2 := (kT.hold _ ⟨hS0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "cpus" ((s.cpu (thr k)).l "old" * 4096 + k.val) 0) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => by
      by_cases e : (s.cpu (thr k)).l "S" * 4096 + d = (s.cpu (thr k)).l "old" * 4096 + k.val
      · exact Or.inr (by rw [e]; simp [Store.set_def])
      · exact Or.inl (set_ne _ _ _ e)) hn k.isLt
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_col hn h k hidle _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (thr k)).l "old"
    · subst hX; exact Or.inr (Or.inl (by simp [Store.set_def]))
    · exact Or.inl (set_ne _ _ _ (by omega))
  · thr_T hp with (first | exact SwAt.leave hsw | omega | skip)
  · thr_P hp with (first | exact SwAt.leave hsw | omega | skip)
  · thr_Eof hE0 hp with skip
  · thr_O hp with skip

/-- pc 108: the join's exchange, the stub's. -/
theorem mem108 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu (stub k)).pc = 108) :
    Inv (Model.step prog s (stub k) v) := by
  have kS := h.stubs k
  have kT := h.thrs k
  have kme' : (s.cpu (stub k)).l "me" = k.val := kS.me (by omega) (by omega)
  have hsw := kS.okI; simp only [hp, Nat.reduceSub] at hsw
  have hdisc := (h.pairs k).disc (by omega)
  have ktI' := kS.tI (by omega) (by omega)
  have hS2 : 43 ≤ (s.cpu (thr k)).pc → (s.cpu (thr k)).pc ≤ 94 → 2 ≤ (s.cpu (thr k)).l "S" := fun a b =>
    (kT.hold _ ⟨kT.sN a b, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))⟩).2
  simp only [masked] at hdisc
  have hout := (h.pairs k).okO (Or.inl (by omega)) (by omega) (by omega)
  have hE0 : Ev n (s.g.set "cpus" ((s.cpu (stub k)).l "T" * 4096 + k.val) 1) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (set_ne _ _ _ (by have := hS2 (by omega) b; omega))) hn k.isLt
  have hT0 : Thr (s.g.set "cpus" ((s.cpu (stub k)).l "T" * 4096 + k.val) 1) k.val (s.cpu (thr k)) :=
    kT.unmasked hdisc (fun X => by simp [Store.set_def]) (Or.inl (by simp [Store.set_def]))
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.stub_col hn h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT0 hE0 ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (stub k)).l "T"
    · right; right
      intro c hc a b e
      have hS := (h.thrs c).sN (by omega) b
      have hc' := (h.thrs c).hold _ ⟨hS, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, b, rfl⟩)))⟩
      omega
    · exact Or.inl (set_ne _ _ _ (by omega))
  · stub_S hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)
  · stub_P hp with (first | exact SwAt.join hout (hsw.o23 (Or.inr rfl)) | omega | skip)

/-- pc 109: the store of ccb.space, the stub's. -/
theorem mem109 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu (stub k)).pc = 109) :
    Inv (Model.step prog s (stub k) v) := by
  have kS := h.stubs k
  have kT := h.thrs k
  have kme' : (s.cpu (stub k)).l "me" = k.val := kS.me (by omega) (by omega)
  have hsw := kS.okI; simp only [hp, Nat.reduceSub] at hsw
  have hdisc := (h.pairs k).disc (by omega)
  have ktI' := kS.tI (by omega) (by omega)
  have hS2 : 43 ≤ (s.cpu (thr k)).pc → (s.cpu (thr k)).pc ≤ 94 → 2 ≤ (s.cpu (thr k)).l "S" := fun a b =>
    (kT.hold _ ⟨kT.sN a b, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "space" k.val ((s.cpu (stub k)).l "T")) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (by simp [Store.set_def])) hn k.isLt
  have hT0 : Thr (s.g.set "space" k.val ((s.cpu (stub k)).l "T")) k.val (s.cpu (thr k)) :=
    kT.unmasked hdisc (fun X => by simp [Store.set_def]) (Or.inr (by simp [Store.set_def, ktI']))
  have harg := kS.argI (by omega) (by omega) (kS.argN (by omega) (by omega))
  have hown := h.owes _ (by rw [← harg]; exact kS.argN (by omega) (by omega))
  obtain ⟨_, _, _, _, h2arg, _⟩ := hown
  rw [← harg] at h2arg
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.stub_col hn h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT0 hE0 ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · stub_S hp with (first | exact SwAt.store hsw | omega | skip)
  · stub_P hp with (first | exact SwAt.store hsw | omega | skip)

/-- pc 110: the root load, the stub's. -/
theorem mem110 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu (stub k)).pc = 110) :
    Inv (Model.step prog s (stub k) v) := by
  have kS := h.stubs k
  have kT := h.thrs k
  have kme' : (s.cpu (stub k)).l "me" = k.val := kS.me (by omega) (by omega)
  have hsw := kS.okI; simp only [hp, Nat.reduceSub] at hsw
  have hdisc := (h.pairs k).disc (by omega)
  have ktI' := kS.tI (by omega) (by omega)
  have hS2 : 43 ≤ (s.cpu (thr k)).pc → (s.cpu (thr k)).pc ≤ 94 → 2 ≤ (s.cpu (thr k)).l "S" := fun a b =>
    (kT.hold _ ⟨kT.sN a b, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "cr3" k.val ((s.cpu (stub k)).l "T")) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => Or.inl (by simp [Store.set_def])) hn k.isLt
  have hT0 : Thr (s.g.set "cr3" k.val ((s.cpu (stub k)).l "T")) k.val (s.cpu (thr k)) :=
    kT.unmasked hdisc (fun X => by simp [Store.set_def]) (Or.inl (by simp [Store.set_def]))
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.stub_col hn h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT0 hE0 ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; exact set_ne _ _ _ hc
  · intro X c hc1 hc2; simp [Store.set_def]
  · intro X; exact Or.inl (by simp [Store.set_def])
  · stub_S hp with (first | exact SwAt.load hsw | omega | skip)
  · stub_P hp with (first | exact SwAt.load hsw | omega | skip)

/-- pc 112: the leave's exchange, the stub's. -/
theorem mem112 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu (stub k)).pc = 112) :
    Inv (Model.step prog s (stub k) v) := by
  have kS := h.stubs k
  have kT := h.thrs k
  have kme' : (s.cpu (stub k)).l "me" = k.val := kS.me (by omega) (by omega)
  have hsw := kS.okI; simp only [hp, Nat.reduceSub] at hsw
  have hdisc := (h.pairs k).disc (by omega)
  have ktI' := kS.tI (by omega) (by omega)
  have hS2 : 43 ≤ (s.cpu (thr k)).pc → (s.cpu (thr k)).pc ≤ 94 → 2 ≤ (s.cpu (thr k)).l "S" := fun a b =>
    (kT.hold _ ⟨kT.sN a b, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))⟩).2
  have hE0 : Ev n (s.g.set "cpus" ((s.cpu (stub k)).l "old" * 4096 + k.val) 0) k.val (s.cpu (thr k)) :=
    (h.evs k).frame (fun d _ => by simp [Store.set_def]) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun a b d hd => by
      by_cases e : (s.cpu (thr k)).l "S" * 4096 + d = (s.cpu (stub k)).l "old" * 4096 + k.val
      · exact Or.inr (by rw [e]; simp [Store.set_def])
      · exact Or.inl (set_ne _ _ _ e)) hn k.isLt
  have hT0 : Thr (s.g.set "cpus" ((s.cpu (stub k)).l "old" * 4096 + k.val) 0) k.val (s.cpu (thr k)) :=
    kT.unmasked hdisc (fun X => by simp [Store.set_def]) (Or.inl (by simp [Store.set_def]))
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.stub_col hn h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT0 hE0 ?_ ?_
  · intro X; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro i; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro c hc; simp [Store.set_def]
  · intro X c hc1 hc2; exact set_ne _ _ _ (by omega)
  · intro X
    by_cases hX : X = (s.cpu (stub k)).l "old"
    · subst hX; exact Or.inr (Or.inl (by simp [Store.set_def]))
    · exact Or.inl (set_ne _ _ _ (by omega))
  · stub_S hp with (first | exact SwAt.leave hsw | omega | skip)
  · stub_P hp with (first | exact SwAt.leave hsw | omega | skip)

theorem same_own (g : Store) (X v : Nat) : Same g (g.set "own" X v) :=
  ⟨fun i => by simp [Store.set_def], fun i => by simp [Store.set_def], fun i => by simp [Store.set_def],
   fun i => by simp [Store.set_def], fun i => by simp [Store.set_def]⟩

/-- pc 9: the thread's token taken, or not. -/
theorem mem9 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 9) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have kx2' := kT.x2 (by omega) (by omega)
  by_cases h0 : s.g "own" ((s.cpu (thr k)).l "X") = 0
  · have hsame := same_own s.g ((s.cpu (thr k)).l "X") (k.val + 1)
    step_simp hp prog_eq
    simp only [h0, ↓reduceIte, kme']
    refine Inv.thr_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hsame.zc h.zc) (hsame.zm h.zm)
    · thr_T hp with
        (rename_i Y hY
         sw_cut [hp, Holds] at hY
         by_cases hYX : Y = (s.cpu (thr k)).l "X"
         · simp only [hYX, ↓reduceIte, true_and]; exact kx2'
         · simp only [hYX, ↓reduceIte]; exact khold Y ⟨hY.1, Or.inl (by omega)⟩)
    · thr_P hp with skip
    · thr_E hp with skip
    · intro c hc
      refine (h.thrs c).frame (fun Y hY => set_ne _ _ _ (fun e => ?_)) (hsame.sp _) (hsame.cr _) (fun _ => hsame.ce _)
      have := ((h.thrs c).hold Y hY).1
      rw [e, h0] at this; omega
    · intro c; exact hsame.stub (h.stubs c)
    · intro c hc; exact hsame.pair (h.pairs c)
    · intro c hc; exact hsame.ev (h.evs c) hn c.isLt
    · exact h.owes.thr_same k _ _ hsame.ow (by thr_O hp with skip)
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    thr_fin hp with skip

theorem same_gone (g : Store) (X v : Nat) : Same g (g.set "gone" X v) :=
  ⟨fun i => by simp [Store.set_def], fun i => by simp [Store.set_def], fun i => by simp [Store.set_def],
   fun i => by simp [Store.set_def], fun i => by simp [Store.set_def]⟩

/-- pc 19: the thread's token given back. -/
theorem mem19 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 19) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  obtain ⟨hh0, hatt0⟩ := kT.h19 hp
  have hk := kT.hold _ ⟨hh0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩)))⟩
  have hsame := same_own s.g ((s.cpu (thr k)).l "h") 0
  step_simp hp prog_eq
  refine Inv.thr_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hsame.zc h.zc) (hsame.zm h.zm)
  · thr_T hp with
      (rename_i Y hY
       sw_cut [hp, Holds] at hY
       omega)
  · thr_P hp with skip
  · thr_E hp with skip
  · intro c hc
    refine (h.thrs c).frame (fun Y hY => set_ne _ _ _ (fun e => ?_)) (hsame.sp _) (hsame.cr _) (fun _ => hsame.ce _)
    have := ((h.thrs c).hold Y hY).1
    rw [e, hk.1] at this
    exact hc (Fin.ext (by omega))
  · intro c; exact hsame.stub (h.stubs c)
  · intro c hc; exact hsame.pair (h.pairs c)
  · intro c hc; exact hsame.ev (h.evs c) hn c.isLt
  · exact h.owes.thr_same k _ _ hsame.ow (by thr_O hp with skip)

/-- pc 94: the ghost mark of the destroy. -/
theorem mem94 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 94) :
    Inv (Model.step prog s (thr k) v) := by
  have hsame := same_gone s.g ((s.cpu (thr k)).l "S") 1
  step_simp hp prog_eq
  refine Inv.thr_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hsame.zc h.zc) (hsame.zm h.zm)
  · thr_T hp with skip
  · thr_P hp with (exact kokO.frame (hsame.sp _) (hsame.cr _) (fun _ => hsame.ce _))
  · thr_E hp with skip
  · intro c hc
    exact (h.thrs c).frame (fun _ _ => by simp [Store.set_def]) (hsame.sp _) (hsame.cr _) (fun _ => hsame.ce _)
  · intro c; exact hsame.stub (h.stubs c)
  · intro c hc; exact hsame.pair (h.pairs c)
  · intro c hc; exact hsame.ev (h.evs c) hn c.isLt
  · exact h.owes.thr_same k _ _ hsame.ow (by thr_O hp with skip)

/-- pc 48: a cell of the mask into the request's copy. -/
theorem mem48 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 48) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kE := h.evs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have htl := kE.tlt (Or.inl ⟨by omega, by omega⟩)
  have hrdx := kE.rdx hp
  have hrdn := kE.rdn hp
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · thr_T hp with skip
  · thr_P hp with
      (exact kokO.frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]))
  · thr_E hp with
      (rename_i d hd hc
       have q1 := krd d hd hc
       by_cases hdt : d = (s.cpu (thr k)).l "t"
       · subst hdt; simp only [↓reduceIte]; exact Or.inr (hrdx hc)
       · split <;> omega)
  · intro c hc
    exact (h.thrs c).frame (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
  · intro c
    exact (h.stubs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ _ _ => by simp [Store.set_def])
  · intro c hc
    exact (h.pairs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro c hc
    have hck : c.val ≠ k.val := fun e => hc (Fin.ext e)
    exact (h.evs c).frame (fun d hd => set_ne _ _ _ (by omega)) (fun d _ => Or.inl (by simp [Store.set_def]))
      (fun _ _ _ _ => Or.inl (by simp [Store.set_def])) hn c.isLt
  · exact h.owes.thr_same k _ _ (fun i => by simp [Store.set_def]) (by thr_O hp with skip)
  · intro X d a b; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.zc X d a b
  · intro r d a b
    by_cases e : r * 4096 + d = k.val * 4096 + (s.cpu (thr k)).l "t"
    · rw [e]
      simp only [Store.set_def, and_self, ite_true]
      refine Decidable.byContradiction (fun hx => ?_)
      have := hrdn hx; omega
    · rw [set_ne _ _ _ e]; exact h.zm r d a b

/-- pc 55: the push: a target owes. -/
theorem mem55 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hp : (s.cpu (thr k)).pc = 55) :
    Inv (Model.step prog s (thr k) v) := by
  have kT := h.thrs k
  have kE := h.evs k
  have kme' : (s.cpu (thr k)).l "me" = k.val := kT.me (by omega) (by omega)
  have htl := kE.tlt (Or.inr (Or.inl ⟨by omega, by omega⟩))
  obtain ⟨htk, hx0⟩ := kE.pu55 hp
  have hpux := kE.pux (Or.inr hp)
  have htn : (s.cpu (thr k)).l "t" < n := by
    refine Decidable.byContradiction (fun hc => ?_)
    have := h.zm k.val _ (by omega) htl; omega
  have hS0 := kT.sN (by omega) (by omega)
  have hS2 := (kT.hold _ ⟨hS0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))⟩).2
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.thr_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · thr_T hp with skip
  · thr_P hp with
      (exact kokO.frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]))
  · thr_E hp with
      (rename_i d hd hc
       have q2 := kpu d hd hc
       by_cases hdt : d = (s.cpu (thr k)).l "t"
       · subst hdt; simp
       · split <;> omega)
  · intro c hc
    exact (h.thrs c).frame (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
  · intro c
    refine (h.stubs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun a b d => set_ne _ _ _ (fun e => ?_))
    have harg := (h.stubs c).argI a b d
    obtain ⟨q', d', e', _, _, hr⟩ := h.owes _ (by rw [← harg]; exact d)
    have hq : q' = k := Fin.ext (by omega)
    subst hq
    have := hr.pushed (by omega)
    simp [pf, hp] at this; omega
  · intro c hc
    exact (h.pairs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro c hc
    have hck : c.val ≠ k.val := fun e => hc (Fin.ext e)
    exact (h.evs c).frame (fun d hd => by simp [Store.set_def]) (fun d _ => Or.inl (set_ne _ _ _ (by omega)))
      (fun _ _ _ _ => Or.inl (by simp [Store.set_def])) hn c.isLt
  · intro i hi
    by_cases e : i = k.val * 4096 + (s.cpu (thr k)).l "t"
    · subst e
      refine ⟨k, ⟨_, htn⟩, rfl, fun e => htk e.symm, ?_, ?_⟩
      · simp only [Store.set_def, and_self, ite_true]; exact hS2
      · show ORng (upd s.cpu (thr k) _ (thr k)) _ _
        rw [upd_same]
        refine ⟨by simp, by simp, by simp [Store.set_def], fun _ => by simp [pf], fun a => by simp at a⟩
    · have hi0 : s.g "owe" i ≠ 0 := by
        have := hi; rw [show (_ : Sys (n + n)).g "owe" i = s.g "owe" i from set_ne _ _ _ e] at this; exact this
      obtain ⟨q, d, e', hqd, h2, hr⟩ := h.owes i hi0
      refine ⟨q, d, e', hqd, ?_, ?_⟩
      · show 2 ≤ (s.g.set _ _ _) "owe" i; rw [set_ne _ _ _ e]; exact h2
      · show ORng (upd s.cpu (thr k) _ (thr q)) _ ((s.g.set _ _ _) "owe" i)
        rw [set_ne _ _ _ e]
        by_cases hq : q = k
        · subst hq; rw [upd_same]
          obtain ⟨rlo, rhi, rval, rpu, rwa⟩ := hr
          have := rpu (by omega)
          simp [pf, hp] at this
          refine ⟨by simp, by simp, rval, fun _ => by simp [pf]; omega, fun a => by simp at a⟩
        · rw [upd_tt _ _ hq]; exact hr
  · intro X d a b; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.zc X d a b
  · intro r d a b; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.zm r d a b

/-- pc 116: the acknowledgement: the target owes no more, its bit out
of the request's space's mask. -/
theorem mem116 (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu (stub k)).pc = 116) :
    Inv (Model.step prog s (stub k) v) := by
  have kS := h.stubs k
  have kme' : (s.cpu (stub k)).l "me" = k.val := kS.me (by omega) (by omega)
  have hargN := kS.argN (by omega) (by omega)
  have harg := kS.argI (by omega) (by omega) hargN
  have hpost := kS.postI (by omega) (by omega)
  have hdisc := (h.pairs k).disc (by omega)
  simp only [masked] at hdisc
  have hout := (h.pairs k).okO (Or.inr (by omega)) (by omega) (by omega)
  obtain ⟨q', d', e', hqd, h2, hr⟩ := h.owes _ (by rw [← harg]; exact hargN)
  have hd' : d'.val = k.val := by omega
  have hq' : (s.cpu (stub k)).l "q" = q'.val := by omega
  have hcell : s.g "cpus" ((s.cpu (stub k)).l "arg" * 4096 + k.val) = 0 :=
    hout.cell_zero (by rw [← harg] at h2; omega) hpost
  step_simp hp prog_eq
  simp only [kme']
  refine Inv.stub_mem h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · stub_S hp with skip
  · stub_P hp with
      (exact Out.frame (kokO ‹_› ‹_›) (by simp [Store.set_def]) (by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]))
  · intro c
    exact (h.thrs c).frame (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
  · intro c hc
    have hck : c.val ≠ k.val := fun e => hc (Fin.ext e)
    exact (h.stubs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ _ _ => set_ne _ _ _ (by omega))
  · intro c hc
    exact (h.pairs c).frame (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro c
    refine (h.evs c).frame (fun _ _ => by simp [Store.set_def]) (fun d hd => ?_)
      (fun _ _ _ _ => Or.inl (by simp [Store.set_def])) hn c.isLt
    by_cases e : c.val * 4096 + d = (s.cpu (stub k)).l "q" * 4096 + k.val
    · refine Or.inr ⟨by rw [e]; simp [Store.set_def], fun a b => ?_⟩
      have hcq : c = q' := Fin.ext (by omega)
      subst hcq
      have hdk : d = k.val := by omega
      subst hdk
      have hv := hr.val
      rw [← harg] at hv
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      rw [← hv]; exact hcell
    · exact Or.inl (set_ne _ _ _ e)
  · intro i hi
    by_cases e : i = (s.cpu (stub k)).l "q" * 4096 + k.val
    · subst e; exact absurd (by simp [Store.set_def]) hi
    · have hi0 : s.g "owe" i ≠ 0 := by
        have := hi; rw [show (_ : Sys (n + n)).g "owe" i = s.g "owe" i from set_ne _ _ _ e] at this; exact this
      obtain ⟨q, d, e'', hqd', h2', hr'⟩ := h.owes i hi0
      refine ⟨q, d, e'', hqd', ?_, ?_⟩
      · show 2 ≤ (s.g.set _ _ _) "owe" i; rw [set_ne _ _ _ e]; exact h2'
      · show ORng (upd s.cpu (stub k) _ (thr q)) _ ((s.g.set _ _ _) "owe" i)
        rw [set_ne _ _ _ e, upd_st]; exact hr'
  · intro X d a b; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.zc X d a b
  · intro r d a b; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.zm r d a b

/-- At the end of the initiator's own leave its bit is out of the
space's mask: it is outside a switch, and ccb.space is not the
space. -/
theorem sf76 {s : Sys (n + n)} (h : Inv s) (k : Fin n) (hidle : (s.cpu (stub k)).pc = 0)
    (hp : (s.cpu (thr k)).pc = 76) : s.g "cpus" ((s.cpu (thr k)).l "S" * 4096 + k.val) = 0 := by
  have kT := h.thrs k
  have hS0 := kT.sN (by omega) (by omega)
  have hout := (h.pairs k).okO (Or.inl (by omega)) (by omega) (by omega)
  exact hout.cell_zero (by omega) (kT.postS (by omega) (by omega))

end VM.Switch
