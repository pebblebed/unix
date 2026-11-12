-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_thm
import vm.tlb
import model.DRF
import vm.space_prot

/-!
# vm/cow_tlb.lean

The link of vm/cow.lean's program to the TLB machine of vm/tlb.lean:
a program state read as a machine state (`Abs`), each step of the
program a run of the machine's steps (`sim`).

The machine's pages form a forest, one parent a page, and a frame
that copy-on-write shares has several mappings. So the leaf of the
machine here is a mapping, not a frame: `leaf e` is entry `e` of its
space's table, reachable while the entry is not empty, whatever frame
the entry names. A cached pair is then a CPU's memory of a mapping,
and what the machine's invariant says of it is what the brief asks:
a pair cached for a mapping is granted by the entry as it stands, or
is stale under an operation of the entry's space that still owes its
CPU a flush. The frame an entry names is the program's business
(vm/cow_thm.lean).

The spaces are 0 (no user half used; every CPU starts in it), 1 and
2, each a root with one table at index 0; the split is 1, so page
`va` of space `S` is the path `[0, va]`, entry `S * 2 + va`. A CPU
joins and loads its space at the step that fixes its `S` (pc 3) and
never leaves.

The steps: the store of a frame into an empty entry is the machine's
`map`; the clear of an entry (the fault's copying path, the unmap) is
`unmap`; the share's write-protect is `narrow`; each of the three
cross-calls is `snapshot`, every member's `ack` and `done`; the sole
holder's store is `widen`, with no operation; the store of a
permission into an empty entry, and every other step, is a stutter
(by a check of the program's text, `st_check`). `sim` is the
simulation, `CReach` the program and the hardware stepping together
(the hardware fills and evicts as the machine allows), and along
every such trace the machine's invariant holds (`creach_inv`). From
it:

  `cached_write`  a cached pair that allows writing is of an entry
                  mapped writable now, or its CPU's space has an
                  operation in flight;
  `share_clean`   when the share is about to count its reference,
                  after the write-protect and its cross-call, no CPU
                  holds a pair for the entry that allows writing: no
                  write through a stale entry once the protect has
                  returned;
  `fault_clean`   between the fault's cross-call and the store of the
                  fresh frame no CPU remembers the entry's mapping;
  `unmap_clean`   after the unmap's cross-call (pc 184) no CPU
                  remembers the cleared entry's mapping, so none
                  reaches the frame the unmap then drops through it.

The cross-call is one step here, as in vm/space.lean (`.prim`, the
trusted primitive's contract: every member of the space's set has
flushed the page when it returns). SC, the lock its specification.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

inductive CPage where
  | kroot
  | uroot (S : Nat)
  | utab (S : Nat)
  | leaf (e : Nat)

/-- An entry of the test: space 1 or 2, page below 2. -/
def entOK (e : Nat) : Prop := 2 ≤ e ∧ e < 6

noncomputable def memOf (s : Sys n) : CPage → Nat → Option CPage
  | .uroot S, i => if i = 0 ∧ S ≤ 2 then some (.utab S) else none
  | .utab S, v => if 1 ≤ S ∧ S ≤ 2 ∧ v < 2 ∧ s.g "pte" (S * 2 + v) ≠ 0 then some (.leaf (S * 2 + v)) else none
  | _, _ => none

/-- The CPU has cleared its entry and not yet flushed: the fault's
copying path and the unmap. -/
def inDet (c : Cpu) : Prop := c.pc = 148 ∨ c.pc = 149 ∨ c.pc = 182 ∨ c.pc = 183

/-- The CPU has an operation in flight: those, and the share's
narrowing between its store and its flush. -/
def inOp (c : Cpu) : Prop := c.pc = 66 ∨ c.pc = 67 ∨ inDet c

/-- Some CPU has cleared entry `e` and not yet flushed. -/
def detOf (s : Sys n) (e : Nat) : Prop :=
  ∃ c : Fin n, inDet (s.cpu c) ∧ (s.cpu c).l "S" * 2 + (s.cpu c).l "va" = e

noncomputable def statusOf (s : Sys n) : CPage → Status Nat
  | .leaf e => if entOK e ∧ s.g "pte" e ≠ 0 then .reachable
               else if detOf s e then .detached (.user (e / 2)) else .free
  | .uroot S => if S ≤ 2 then .reachable else .free
  | .utab S => if S ≤ 2 then .reachable else .free
  | .kroot => .reachable

/-- The space a CPU has loaded: its own once `S` is fixed. -/
def cr3Of (c : Cpu) : Nat := if 4 ≤ c.pc then c.l "S" else 0

/-- `st` is the program state `s` with some TLB contents. -/
structure Abs (s : Sys n) (st : St CPage Nat (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot S
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  cr3 : ∀ c, st.cr3 c = cr3Of (s.cpu c)
  joined : ∀ c, st.joined c = none
  cpuset : ∀ S c, st.cpuset S c ↔ st.cr3 c = S
  status : st.status = statusOf s
  opsKern : st.ops .kern = none
  opsUser : ∀ c : Fin n, inOp (s.cpu c) →
    st.ops (.user ((s.cpu c).l "S")) = some { paths := [[0, (s.cpu c).l "va"]], phase := .written }
  opsNone : ∀ S, (∀ c : Fin n, inOp (s.cpu c) → (s.cpu c).l "S" ≠ S) → st.ops (.user S) = none
  live : ∀ S, st.live S ↔ S ≤ 2
  /-- The permission of a mapped entry is its `prm` word's, read by
  the HAL's encoding. -/
  perm : ∀ S v, 1 ≤ S → S ≤ 2 → v < 2 → s.g "pte" (S * 2 + v) ≠ 0 →
    st.perm (.utab S) v = permOfProt (s.g "prm" (S * 2 + v))

/-- The machine's state for `s` with TLB contents `t`, no operation in
flight. -/
noncomputable def absOf (s : Sys n) (t : Fin n → Path → CPage → Perm → Prop) : St CPage Nat (Fin n) :=
  { split := 1, root := fun S => .uroot S, kroot := .kroot, mem := memOf s,
    cr3 := fun c => cr3Of (s.cpu c), joined := fun _ => none, cache := t,
    perm := fun P v => match P with | .utab S => permOfProt (s.g "prm" (S * 2 + v)) | _ => Perm.ro,
    cpuset := fun S c => cr3Of (s.cpu c) = S,
    status := statusOf s, ops := fun _ => none, live := fun S => S ≤ 2 }

theorem absOf_abs (hno : ∀ c, ¬ inOp (s.cpu c)) (t : Fin n → Path → CPage → Perm → Prop) : Abs s (absOf s t) where
  split := rfl
  root := fun _ => rfl
  kroot := rfl
  mem := rfl
  cr3 := fun _ => rfl
  joined := fun _ => rfl
  cpuset := fun _ _ => Iff.rfl
  status := rfl
  opsKern := rfl
  opsUser := fun c h => absurd h (hno c)
  opsNone := fun _ _ => rfl
  live := fun _ => Iff.rfl
  perm := fun _ _ _ _ _ _ => rfl

/-- The machine's invariant holds of the initial program state with
empty TLBs: three spaces, each root naming its empty table, every CPU
in space 0, every mapping free. -/
theorem abs_init_inv : VM.Inv (absOf (init n) (fun _ _ _ _ => False)) := by
  have hmt : ∀ S v, memOf (init n) (.utab S) v = none := fun S v => by simp [memOf, init]
  have hmo : ∀ P i x, memOf (init n) P i = some x → ∃ S, P = .uroot S ∧ i = 0 ∧ S ≤ 2 ∧ x = .utab S := by
    intro P i x hP
    cases P with
    | uroot S =>
      simp only [memOf] at hP
      split at hP
      · cases hP; rename_i hc; exact ⟨S, rfl, hc.1, hc.2, rfl⟩
      · cases hP
    | utab S => rw [hmt] at hP; cases hP
    | kroot => simp [memOf] at hP
    | leaf e => simp [memOf] at hP
  have hdet : ∀ e, ¬ detOf (init n) e := fun e ⟨c, h, _⟩ => by simp [inDet, init] at h
  have hlf : ∀ e, statusOf (init n) (.leaf e) = .free := fun e => by
    have h0 : (init n).g "pte" e = 0 := rfl
    simp only [statusOf, h0, ne_eq, not_true_eq_false, and_false, ite_false, hdet e]
  have hnd : ∀ P o, statusOf (init n) P ≠ .detached o := by
    intro P o hP
    cases P with
    | leaf e => rw [hlf] at hP; cases hP
    | kroot => simp [statusOf] at hP
    | uroot S => simp only [statusOf] at hP; split at hP <;> cases hP
    | utab S => simp only [statusOf] at hP; split at hP <;> cases hP
  exact
    { tlbOK := fun c p x h => absurd h (fun ⟨_, hw⟩ => hw)
      member := fun c => rfl
      joinedOK := fun c S' h => by simp [absOf] at h
      setLive := fun S c h => by
        have : cr3Of ((init n).cpu c) = S := h
        simp [cr3Of, init] at this
        show S ≤ 2; omega
      rootReach := fun S hl => by
        have : S ≤ 2 := hl
        show statusOf (init n) (.uroot S) = _; simp [statusOf, this]
      krootReach := rfl
      childReach := fun P i x hP hx => by
        obtain ⟨S, rfl, -, hS, rfl⟩ := hmo P i x hx
        show statusOf (init n) (.utab S) = _; simp [statusOf, hS]
      childDet := fun P i x o hP hx => absurd hP (hnd P o)
      parentDet := fun P i x o hx ho => absurd ho (hnd x o)
      freeNoParent := fun x hx P i hP => by
        obtain ⟨S, rfl, -, hS, rfl⟩ := hmo P i x hP
        change statusOf (init n) (.utab S) = _ at hx
        simp [statusOf, hS] at hx
      freeEmpty := fun x hx i => by
        cases x with
        | kroot => simp [absOf, statusOf] at hx
        | uroot S =>
          change statusOf (init n) (.uroot S) = _ at hx
          simp only [statusOf] at hx
          split at hx
          · cases hx
          · rename_i hS; show memOf (init n) (.uroot S) i = none; simp [memOf, hS]
        | utab S => exact hmt S i
        | leaf e => rfl
      uniqParent := fun P i P' i' x hP hP' => by
        obtain ⟨S, rfl, rfl, hS, rfl⟩ := hmo P i x hP
        obtain ⟨S', hP'1, rfl, hS', hx⟩ := hmo P' i' _ hP'
        cases hx; exact ⟨hP'1.symm, rfl⟩
      rootNoParent := fun S _ P i hP => by obtain ⟨S', -, -, -, hx⟩ := hmo P i _ hP; cases hx
      krootNoParent := fun P i hP => by obtain ⟨S', -, -, -, hx⟩ := hmo P i _ hP; cases hx
      rootInj := fun S S' _ _ h => by simp only [absOf, CPage.uroot.injEq] at h; exact h
      rootNeKroot := fun S _ => by simp [absOf]
      opKern := fun op h => by simp [absOf] at h
      opUser := fun S op h => by simp [absOf] at h
      opLive := fun S op h => by simp [absOf] at h
      permOK := fun c p x w h => h.elim
      cacheR := fun c p x w h => h.elim }

/-! ## Stutters

A step that writes no entry and no permission, and leaves its CPU's
loaded space and its operation as they were, does not move the
machine. Which steps those are is a check of the program's text. -/

theorem memOf_congr {s s' : Sys n} (h : ∀ v, s'.g "pte" v = s.g "pte" v) : memOf s' = memOf s := by
  funext P i; cases P <;> simp [memOf, h]

theorem statusOf_congr {s s' : Sys n} (h : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hd : ∀ e, detOf s' e ↔ detOf s e) : statusOf s' = statusOf s := by
  funext P; cases P <;> simp [statusOf, h, hd]

theorem detOf_congr {s s' : Sys n} (hdet : ∀ c, inDet (s'.cpu c) ↔ inDet (s.cpu c))
    (hSv : ∀ c, inDet (s.cpu c) → (s'.cpu c).l "S" = (s.cpu c).l "S" ∧ (s'.cpu c).l "va" = (s.cpu c).l "va")
    (e : Nat) : detOf s' e ↔ detOf s e := by
  constructor
  · rintro ⟨c, h1, h2⟩
    have h3 := (hdet c).1 h1
    exact ⟨c, h3, by rw [← (hSv c h3).1, ← (hSv c h3).2]; exact h2⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, (hdet c).2 h1, by rw [(hSv c h1).1, (hSv c h1).2]; exact h2⟩

theorem Abs.stutter {s s' : Sys n} {st : St CPage Nat (Fin n)} (hA : Abs s st)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s.g "pte" v ≠ 0 → s'.g "prm" v = s.g "prm" v)
    (hcr : ∀ c, cr3Of (s'.cpu c) = cr3Of (s.cpu c))
    (hdet : ∀ c, inDet (s'.cpu c) ↔ inDet (s.cpu c))
    (hop : ∀ c, inOp (s'.cpu c) ↔ inOp (s.cpu c))
    (hSv : ∀ c, inOp (s.cpu c) → (s'.cpu c).l "S" = (s.cpu c).l "S" ∧ (s'.cpu c).l "va" = (s.cpu c).l "va") :
    Abs s' st where
  split := hA.split
  root := hA.root
  kroot := hA.kroot
  mem := hA.mem.trans (memOf_congr hpte).symm
  cr3 := fun c => (hA.cr3 c).trans (hcr c).symm
  joined := hA.joined
  cpuset := hA.cpuset
  status := hA.status.trans
    (statusOf_congr hpte (detOf_congr hdet (fun c h => hSv c (Or.inr (Or.inr h))))).symm
  opsKern := hA.opsKern
  opsUser := fun c h => by
    have h' := (hop c).1 h
    rw [(hSv c h').1, (hSv c h').2]; exact hA.opsUser c h'
  opsNone := fun S hS => hA.opsNone S (fun c h => by rw [← (hSv c h).1]; exact hS c ((hop c).2 h))
  live := hA.live
  perm := fun S v h1 h2 h3 h4 => by
    rw [hpte] at h4
    rw [hprm _ h4]; exact hA.perm S v h1 h2 h3 h4

/-- The steps that move the machine, or write a permission. -/
def moving : List Nat := [3, 29, 30, 65, 67, 99, 100, 136, 147, 149, 151, 152, 181, 183]

def inDetB (pc : Nat) : Bool := pc == 148 || pc == 149 || pc == 182 || pc == 183
def inOpB (pc : Nat) : Bool := pc == 66 || pc == 67 || inDetB pc

theorem inDetB_iff (c : Cpu) : inDetB c.pc = true ↔ inDet c := by
  simp only [inDetB, inDet, Bool.or_eq_true, beq_iff_eq]; omega

theorem inOpB_iff (c : Cpu) : inOpB c.pc = true ↔ inOp c := by
  simp only [inOpB, inOp, inDetB, inDet, Bool.or_eq_true, beq_iff_eq]; omega

/-- The check: off the moving pcs, a successor is on the same side of
pc 4 and of the operations; `S` is assigned before pc 4 only, and
neither `S` nor `va` inside an operation; no context switch. -/
def stCheck : Bool :=
  (List.range progA.length).all fun pc =>
    match progA[pc]? with
    | none => true
    | some ins =>
      moving.contains pc ||
        ((ins.nextPcs pc).all (fun q => decide (4 ≤ q) == decide (4 ≤ pc) && inDetB q == inDetB pc &&
            inOpB q == inOpB pc) &&
         (!(decide (4 ≤ pc) || inOpB pc) || ins.def? != some "S") &&
         (!inOpB pc || ins.def? != some "va") &&
         (match ins with | .switch .. => false | .ctxinit .. => false | _ => true))

set_option maxRecDepth 100000 in
theorem st_check : stCheck = true := by decide +kernel

theorem st_key {pc : Nat} {ins : Instr} (hins : progA[pc]? = some ins) (hm : pc ∉ moving) :
    (∀ q ∈ ins.nextPcs pc, (4 ≤ q ↔ 4 ≤ pc) ∧ inDetB q = inDetB pc ∧ inOpB q = inOpB pc) ∧
    ((4 ≤ pc ∨ inOpB pc = true) → ins.def? ≠ some "S") ∧ (inOpB pc = true → ins.def? ≠ some "va") ∧
    (∀ a b, ins ≠ Instr.switch a b) := by
  have hlt : pc < progA.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 st_check pc (List.mem_range.2 hlt)
  simp only [hins, Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact absurd (by simpa using h) hm
  · refine ⟨fun q hq => ?_, fun h => ?_, fun h => ?_, fun a b e => ?_⟩
    · have := List.all_eq_true.1 h1 q hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
        Bool.decide_eq_false] at h2
      rcases h2 with h2 | h2
      · rcases h with h | h
        · simp [h] at h2
        · simp [h] at h2
      · exact h2
    · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h3
      rcases h3 with h3 | h3
      · simp [h] at h3
      · exact h3
    · subst e; simp at h4

/-- Every step off the moving pcs is a stutter of the machine. -/
theorem stutter_step (k : Fin n) (v : Nat) {st : St CPage Nat (Fin n)} (hA : Abs s st)
    (hm : (s.cpu k).pc ∉ moving) : Abs (step progA s k v) st := by
  rcases hins : progA[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact hA
  obtain ⟨hnext, hS, hva, hsw⟩ := st_key hins hm
  have hpc := hnext _ (step_pc_mem s k v hins hsw)
  have hw : ∀ w, w = "pte" ∨ w = "prm" → ∀ i, (step progA s k v).g w i = s.g w i := fun w hw' =>
    step_g_name progA s k v w (fun ins' r hins' hr hn => by
      have hmem := entry_write hins' hr (hn ▸ hw')
      refine hm ?_
      simp only [entryStores, List.mem_cons, List.mem_nil_iff, or_false] at hmem
      simp only [moving, List.mem_cons, List.mem_nil_iff, or_false]
      omega)
  have hoth : ∀ c, c ≠ k → (step progA s k v).cpu c = s.cpu c := fun c hc => step_cpu_ne s k c v hc
  have hopk : inOp ((step progA s k v).cpu k) ↔ inOp (s.cpu k) := by
    rw [← inOpB_iff, ← inOpB_iff, hpc.2.2]
  have hdetk : inDet ((step progA s k v).cpu k) ↔ inDet (s.cpu k) := by
    rw [← inDetB_iff, ← inDetB_iff, hpc.2.1]
  refine hA.stutter (hw _ (Or.inl rfl)) (fun v _ => hw _ (Or.inr rfl) v) (fun c => ?_) (fun c => ?_)
    (fun c => ?_) (fun c h => ?_)
  · by_cases hc : c = k
    · subst hc
      unfold cr3Of
      by_cases h4 : 4 ≤ (s.cpu c).pc
      · simp only [h4, hpc.1.2 h4, ite_true]
        exact step_keeps_local progA s c v hins hsw (hS (Or.inl h4))
      · have h4' : ¬ 4 ≤ ((step progA s c v).cpu c).pc := fun h => h4 (hpc.1.1 h)
        simp only [h4, h4', ite_false]
    · rw [hoth c hc]
  · by_cases hc : c = k
    · subst hc; exact hdetk
    · rw [hoth c hc]
  · by_cases hc : c = k
    · subst hc; exact hopk
    · rw [hoth c hc]
  · by_cases hc : c = k
    · subst hc
      have hb := (inOpB_iff _).2 h
      exact ⟨step_keeps_local progA s c v hins hsw (hS (Or.inr hb)),
             step_keeps_local progA s c v hins hsw (hva hb)⟩
    · rw [hoth c hc]; exact ⟨rfl, rfl⟩

/-! ## The tables and statuses after each write

Stated on any `s'` whose words and CPUs are what the step leaves. -/

/-- Entry `S * 2 + va` decomposes one way. -/
theorem ent_inj {S S' va va' : Nat} (hva : va < 2) (hva' : va' < 2) (h : S * 2 + va = S' * 2 + va') :
    S = S' ∧ va = va' := by omega

theorem memOf_set {s s' : Sys n} (S va u : Nat) (hS1 : 1 ≤ S) (hS2 : S ≤ 2) (hva : va < 2)
    (hg : ∀ v, s'.g "pte" v = if v = S * 2 + va then u else s.g "pte" v) :
    memOf s' = fun P i => if P = .utab S ∧ i = va then (if u ≠ 0 then some (.leaf (S * 2 + va)) else none)
                          else memOf s P i := by
  funext P i
  cases P with
  | kroot => simp [memOf]
  | leaf e => simp [memOf]
  | uroot S' => simp [memOf]
  | utab S' =>
    by_cases hc : S' = S ∧ i = va
    · obtain ⟨rfl, rfl⟩ := hc
      simp [memOf, hg, hS1, hS2, hva]
    · have hne : CPage.utab S' = CPage.utab S ∧ i = va ↔ False :=
        ⟨fun hh => hc ⟨CPage.utab.inj hh.1, hh.2⟩, False.elim⟩
      simp only [hne, ite_false, memOf, hg]
      by_cases hi : i < 2
      · have : S' * 2 + i ≠ S * 2 + va := fun e => hc (ent_inj hi hva e)
        simp [this]
      · simp [hi]

/-- A mapping's subtree is itself. -/
theorem inSub_leaf (m : CPage → Nat → Option CPage) (hm : ∀ e i, m (.leaf e) i = none) (e : Nat) (y : CPage) :
    inSub m (.leaf e) y ↔ y = .leaf e := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' => simp [walkFrom, hm] at hr
  · rintro rfl; exact ⟨[], rfl⟩

theorem parent_utab {st : St CPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) (hl : S ≤ 2) :
    st.parent S [0] j = some (.utab S) := by
  simp [St.parent, VM.hd, St.base, hA.split, hA.root, hA.mem, walkFrom, memOf, hl]

theorem ownerOf_user {st : St CPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) :
    st.ownerOf S [0, j] = .user S := by
  simp [St.ownerOf, hA.split]

/-- An entry newly mapped: its mapping is reachable. -/
theorem statusOf_map {s s' : Sys n} (e u : Nat) (he : entOK e) (hu : u ≠ 0)
    (hg : ∀ v, s'.g "pte" v = if v = e then u else s.g "pte" v)
    (hd : ∀ e', detOf s' e' ↔ detOf s e') :
    statusOf s' = fun y => if y = .leaf e then .reachable else statusOf s y := by
  funext y
  cases y with
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf]
  | utab S => simp [statusOf]
  | leaf e' =>
    by_cases hc : e' = e
    · subst hc; simp [statusOf, hg, he, hu]
    · have hne : CPage.leaf e' = CPage.leaf e ↔ False := ⟨fun hh => hc (CPage.leaf.inj hh), False.elim⟩
      simp only [hne, ite_false, statusOf, hg, hc, hd]

/-- An entry cleared by a CPU now in an operation: its mapping is
detached, the space's. -/
theorem statusOf_unmap {s s' : Sys n} (e : Nat)
    (hg : ∀ v, s'.g "pte" v = if v = e then 0 else s.g "pte" v)
    (hde : detOf s' e)
    (hd : ∀ e', e' ≠ e → (detOf s' e' ↔ detOf s e')) :
    statusOf s' = fun y => if y = .leaf e then .detached (.user (e / 2)) else statusOf s y := by
  funext y
  cases y with
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf]
  | utab S => simp [statusOf]
  | leaf e' =>
    by_cases hc : e' = e
    · subst hc; simp [statusOf, hg, hde]
    · have hne : CPage.leaf e' = CPage.leaf e ↔ False := ⟨fun hh => hc (CPage.leaf.inj hh), False.elim⟩
      simp only [hne, ite_false, statusOf, hg, hc, hd e' hc]

/-- An operation of space `S` done: what it detached is free, and
nothing else of that space's was detached. -/
theorem statusOf_done {s s' : Sys n} (S : Nat)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hS : ∀ e', e' / 2 = S → ¬ detOf s' e')
    (hd : ∀ e', e' / 2 ≠ S → (detOf s' e' ↔ detOf s e')) :
    statusOf s' = fun y => if statusOf s y = .detached (.user S) then .free else statusOf s y := by
  funext y
  cases y with
  | kroot => simp [statusOf]
  | uroot S' => simp only [statusOf]; split <;> simp
  | utab S' => simp only [statusOf]; split <;> simp
  | leaf e' =>
    simp only [statusOf, hg]
    by_cases hm : entOK e' ∧ s.g "pte" e' ≠ 0
    · simp [hm]
    · simp only [hm, ite_false]
      by_cases hS' : e' / 2 = S
      · have h1 := hS e' hS'
        simp only [h1, ite_false]
        by_cases h2 : detOf s e'
        · simp [h2, hS']
        · simp [h2]
      · rw [hd e' hS']
        by_cases h2 : detOf s e'
        · have hne : (Status.detached (Owner.user (e' / 2)) : Status Nat) ≠ .detached (.user S) := fun hh => by
            cases hh; exact hS' rfl
          simp [h2, hne]
        · simp [h2]

/-! ## The machine's steps

Each stated of a state `s'` that a step of CPU `k` leaves (`KStep`:
the other CPUs as they were, `k`'s space and page as they were, `k`
past pc 4), so that one lemma serves each pc of its kind. -/

structure KStep (s s' : Sys n) (k : Fin n) : Prop where
  oth : ∀ c, c ≠ k → s'.cpu c = s.cpu c
  S : (s'.cpu k).l "S" = (s.cpu k).l "S"
  va : (s'.cpu k).l "va" = (s.cpu k).l "va"
  pc4 : 4 ≤ (s.cpu k).pc ∧ 4 ≤ (s'.cpu k).pc

theorem KStep.cr {s s' : Sys n} {k : Fin n} (hK : KStep s s' k) (c : Fin n) :
    cr3Of (s'.cpu c) = cr3Of (s.cpu c) := by
  by_cases hc : c = k
  · subst hc; simp [cr3Of, hK.pc4.1, hK.pc4.2, hK.S]
  · rw [hK.oth c hc]

theorem inOp.holds {c : Cpu} (h : inOp c) : holdsL c := by
  unfold inOp inDet at h; unfold holdsL; omega

theorem inOp.pc7 {c : Cpu} (h : inOp c) : 7 ≤ c.pc := by
  unfold inOp inDet at h; omega

/-- A CPU with an operation in the space whose lock `k` holds is `k`. -/
theorem Inv.op_excl (hI : Inv s) {c k : Fin n} (hc : inOp (s.cpu c)) (hk : holdsL (s.cpu k))
    (hS : (s.cpu c).l "S" = (s.cpu k).l "S") : c = k :=
  hI.lock_excl hc.holds hk hS

/-- No other CPU has detached an entry of the space whose lock `k`
holds. -/
theorem Inv.det_own (hI : Inv s) {k : Fin n} (hk : holdsL (s.cpu k)) (hva : (s.cpu k).l "va" < 2) {e' : Nat}
    (h : detOf s e') (he : e' / 2 = (s.cpu k).l "S") : inDet (s.cpu k) ∧ e' = (s.cpu k).l "S" * 2 + (s.cpu k).l "va" := by
  obtain ⟨c, hc, hce⟩ := h
  have hvc := (hI.cpu c).vaR (inOp.pc7 (Or.inr (Or.inr hc)))
  have hSc : (s.cpu c).l "S" = (s.cpu k).l "S" := by omega
  have := hI.op_excl (Or.inr (Or.inr hc)) hk hSc
  subst this
  exact ⟨hc, hce.symm⟩

/-- The operations of the machine and of the program agree after a
step of a CPU that had none and has none, if the machine's are
untouched. -/
theorem ops_keep {s s' : Sys n} {k : Fin n} {st st' : St CPage Nat (Fin n)} (hA : Abs s st)
    (hoth : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hnk : ¬ inOp (s.cpu k)) (hnk' : ¬ inOp (s'.cpu k)) (ho : st'.ops = st.ops) :
    (∀ c : Fin n, inOp (s'.cpu c) →
      st'.ops (.user ((s'.cpu c).l "S")) = some { paths := [[0, (s'.cpu c).l "va"]], phase := .written }) ∧
    (∀ S, (∀ c : Fin n, inOp (s'.cpu c) → (s'.cpu c).l "S" ≠ S) → st'.ops (.user S) = none) := by
  refine ⟨fun c h => ?_, fun S' hS' => ?_⟩
  · have hck : c ≠ k := fun e => hnk' (e ▸ h)
    rw [hoth c hck] at h ⊢; rw [ho]; exact hA.opsUser c h
  · rw [ho]
    refine hA.opsNone S' (fun c h => ?_)
    have hck : c ≠ k := fun e => hnk (e ▸ h)
    have := hS' c (by rw [hoth c hck]; exact h)
    rwa [hoth c hck] at this

theorem detOf_keep {s s' : Sys n} {k : Fin n} (hK : KStep s s' k)
    (hd : inDet (s'.cpu k) ↔ inDet (s.cpu k)) (e : Nat) : detOf s' e ↔ detOf s e :=
  detOf_congr (fun c => by
      by_cases hc : c = k
      · subst hc; exact hd
      · rw [hK.oth c hc])
    (fun c _ => by
      by_cases hc : c = k
      · subst hc; exact ⟨hK.S, hK.va⟩
      · rw [hK.oth c hc]; exact ⟨rfl, rfl⟩) e

/-- The store of a frame into an empty entry: the machine's `map` of
the entry's mapping, with the permission its word has. -/
theorem abs_map (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hK : KStep s s' k) (u : Nat) (hlk : holdsL (s.cpu k)) (hva : (s.cpu k).l "va" < 2)
    (hS1 : 1 ≤ (s.cpu k).l "S") (hS2 : (s.cpu k).l "S" ≤ 2)
    (hnk : ¬ inOp (s.cpu k)) (hnk' : ¬ inOp (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = if v = (s.cpu k).l "S" * 2 + (s.cpu k).l "va" then u else s.g "pte" v)
    (hu : u ≠ 0) (he : s.g "pte" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") = 0)
    (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) :
    ∃ st', VM.Step st st' ∧ Abs s' st' := by
  have hent : entOK ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") := by unfold entOK; omega
  have hdk : inDet (s'.cpu k) ↔ inDet (s.cpu k) :=
    ⟨fun h => absurd (Or.inr (Or.inr h)) hnk', fun h => absurd (Or.inr (Or.inr h)) hnk⟩
  have hfree : st.status (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) = .free := by
    have hnd : ¬ detOf s ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") := fun h =>
      hnk (Or.inr (Or.inr (hI.det_own hlk hva h (by omega)).1))
    rw [hA.status]; simp only [statusOf, he, ne_eq, not_true_eq_false, and_false, ite_false, hnd]
  have hops := ops_keep (st' := { st with
      mem := fun pg i => if pg = CPage.utab ((s.cpu k).l "S") ∧ i = (s.cpu k).l "va"
        then some (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) else st.mem pg i,
      perm := fun pg i => if pg = CPage.utab ((s.cpu k).l "S") ∧ i = (s.cpu k).l "va"
        then permOfProt (s.g "prm" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) else st.perm pg i,
      status := fun y => if y = CPage.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") then .reachable
        else st.status y }) hA hK.oth hnk hnk' rfl
  refine ⟨_, VM.Step.map ((s.cpu k).l "S") [0] ((s.cpu k).l "va") (.utab ((s.cpu k).l "S"))
            (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va"))
            (permOfProt (s.g "prm" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")))
            (parent_utab hA _ _ hS2) ?_ hfree (fun h => by cases h) ((hA.live _).2 hS2), ?_⟩
  · rw [hA.mem]; simp [memOf, he]
  · exact
      { split := hA.split, root := hA.root, kroot := hA.kroot
        mem := by
          show _ = memOf s'
          rw [memOf_set _ _ u hS1 hS2 hva hg, hA.mem]
          funext P i; simp [hu]
        cr3 := fun c => (hA.cr3 c).trans (hK.cr c).symm
        joined := hA.joined, cpuset := hA.cpuset
        status := by
          show _ = statusOf s'
          rw [statusOf_map _ u hent hu hg (detOf_keep hK hdk), hA.status]
        opsKern := hA.opsKern, opsUser := hops.1, opsNone := hops.2, live := hA.live
        perm := fun S' v h1 h2 h3 h4 => by
          by_cases hc : S' = (s.cpu k).l "S" ∧ v = (s.cpu k).l "va"
          · obtain ⟨rfl, rfl⟩ := hc
            simp [hprm]
          · have hne : CPage.utab S' = CPage.utab ((s.cpu k).l "S") ∧ v = (s.cpu k).l "va" ↔ False :=
              ⟨fun hh => hc ⟨CPage.utab.inj hh.1, hh.2⟩, False.elim⟩
            have hne2 : S' * 2 + v ≠ (s.cpu k).l "S" * 2 + (s.cpu k).l "va" := fun e => hc (ent_inj h3 hva e)
            rw [hg, ite_eq_right (fun e => absurd e hne2)] at h4
            simp only [hne, ite_false, hprm]; exact hA.perm S' v h1 h2 h3 h4 }

/-- The store that makes a sole holder's entry writable again: the
machine's `widen`. No operation and no flush. -/
theorem abs_widen (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hK : KStep s s' k) (hva : (s.cpu k).l "va" < 2)
    (hS1 : 1 ≤ (s.cpu k).l "S") (hS2 : (s.cpu k).l "S" ≤ 2)
    (hnk : ¬ inOp (s.cpu k)) (hnk' : ¬ inOp (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (he : s.g "pte" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") ≠ 0)
    (h8 : s.g "prm" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") = 8)
    (hprm : ∀ v, s'.g "prm" v = if v = (s.cpu k).l "S" * 2 + (s.cpu k).l "va" then 1 else s.g "prm" v) :
    ∃ st', VM.Step st st' ∧ Abs s' st' := by
  have _ := hI
  have hdk : inDet (s'.cpu k) ↔ inDet (s.cpu k) :=
    ⟨fun h => absurd (Or.inr (Or.inr h)) hnk', fun h => absurd (Or.inr (Or.inr h)) hnk⟩
  have hmem : st.mem (.utab ((s.cpu k).l "S")) ((s.cpu k).l "va") =
      some (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) := by
    rw [hA.mem]; simp [memOf, he, hS1, hS2, hva]
  have hle : Perm.le (st.perm (.utab ((s.cpu k).l "S")) ((s.cpu k).l "va")) (permOfProt 1) := by
    rw [hA.perm _ _ hS1 hS2 hva he, h8]
    exact ⟨fun h => by simp [permOfProt] at h, fun h => by simp [permOfProt] at h, fun _ => by simp [permOfProt]⟩
  have hops := ops_keep (st' := { st with
      perm := fun pg i => if pg = CPage.utab ((s.cpu k).l "S") ∧ i = (s.cpu k).l "va"
        then permOfProt 1 else st.perm pg i }) hA hK.oth hnk hnk' rfl
  refine ⟨_, VM.Step.widen (.utab ((s.cpu k).l "S")) (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va"))
            ((s.cpu k).l "va") (permOfProt 1) hmem hle, ?_⟩
  exact
    { split := hA.split, root := hA.root, kroot := hA.kroot
      mem := hA.mem.trans (memOf_congr hg).symm
      cr3 := fun c => (hA.cr3 c).trans (hK.cr c).symm
      joined := hA.joined, cpuset := hA.cpuset
      status := hA.status.trans (statusOf_congr hg (detOf_keep hK hdk)).symm
      opsKern := hA.opsKern, opsUser := hops.1, opsNone := hops.2, live := hA.live
      perm := fun S' v h1 h2 h3 h4 => by
        by_cases hc : S' = (s.cpu k).l "S" ∧ v = (s.cpu k).l "va"
        · obtain ⟨rfl, rfl⟩ := hc
          simp [hprm]
        · have hne : CPage.utab S' = CPage.utab ((s.cpu k).l "S") ∧ v = (s.cpu k).l "va" ↔ False :=
            ⟨fun hh => hc ⟨CPage.utab.inj hh.1, hh.2⟩, False.elim⟩
          have hne2 : S' * 2 + v ≠ (s.cpu k).l "S" * 2 + (s.cpu k).l "va" := fun e => hc (ent_inj h3 hva e)
          rw [hg] at h4
          simp only [hne, ite_false, hprm, hne2]; exact hA.perm S' v h1 h2 h3 h4 }

/-- The operations after a step that opens one: `k`'s, on its page. -/
theorem ops_open (hI : Inv s) {s' : Sys n} {k : Fin n} {st st' : St CPage Nat (Fin n)} (hA : Abs s st)
    (hK : KStep s s' k) (hlk : holdsL (s.cpu k)) (hnk : ¬ inOp (s.cpu k)) (hok' : inOp (s'.cpu k))
    (ho : st'.ops = fun o => if o = .user ((s.cpu k).l "S")
      then some { paths := [[0, (s.cpu k).l "va"]], phase := .written } else st.ops o) :
    (∀ c : Fin n, inOp (s'.cpu c) →
      st'.ops (.user ((s'.cpu c).l "S")) = some { paths := [[0, (s'.cpu c).l "va"]], phase := .written }) ∧
    (∀ S, (∀ c : Fin n, inOp (s'.cpu c) → (s'.cpu c).l "S" ≠ S) → st'.ops (.user S) = none) := by
  refine ⟨fun c h => ?_, fun S' hS' => ?_⟩
  · by_cases hck : c = k
    · subst hck; rw [ho, hK.S, hK.va]; simp
    · rw [hK.oth c hck] at h ⊢
      have hne : (s.cpu c).l "S" ≠ (s.cpu k).l "S" := fun e => hck (hI.op_excl h hlk e)
      have hne' : (Owner.user ((s.cpu c).l "S") : Owner Nat) ≠ .user ((s.cpu k).l "S") := fun e => hne (Owner.user.inj e)
      rw [ho]; simp only [hne', ite_false]; exact hA.opsUser c h
  · have hSk := hS' k hok'
    rw [hK.S] at hSk
    have hne' : (Owner.user S' : Owner Nat) ≠ .user ((s.cpu k).l "S") := fun e => hSk (Owner.user.inj e).symm
    rw [ho]; simp only [hne', ite_false]
    refine hA.opsNone S' (fun c h => ?_)
    have hck : c ≠ k := fun e => hnk (e ▸ h)
    have := hS' c (by rw [hK.oth c hck]; exact h)
    rwa [hK.oth c hck] at this

/-- No operation of the space whose lock `k` holds is in flight when
`k` has none. -/
theorem ops_none (hI : Inv s) {k : Fin n} {st : St CPage Nat (Fin n)} (hA : Abs s st)
    (hlk : holdsL (s.cpu k)) (hnk : ¬ inOp (s.cpu k)) : st.ops (.user ((s.cpu k).l "S")) = none :=
  hA.opsNone _ (fun c h hS => hnk (by have := hI.op_excl h hlk hS; subst this; exact h))

/-- The clear of an entry: the machine's `unmap`, which opens the
space's operation and detaches the entry's mapping. -/
theorem abs_unmap (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hK : KStep s s' k) (hlk : holdsL (s.cpu k)) (hva : (s.cpu k).l "va" < 2)
    (hS1 : 1 ≤ (s.cpu k).l "S") (hS2 : (s.cpu k).l "S" ≤ 2)
    (hnk : ¬ inOp (s.cpu k)) (hdk' : inDet (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = if v = (s.cpu k).l "S" * 2 + (s.cpu k).l "va" then 0 else s.g "pte" v)
    (he : s.g "pte" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") ≠ 0)
    (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) :
    ∃ st', VM.Step st st' ∧ Abs s' st' := by
  have hmem : st.mem (.utab ((s.cpu k).l "S")) ((s.cpu k).l "va") =
      some (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) := by
    rw [hA.mem]; simp [memOf, he, hS1, hS2, hva]
  have hown : st.ownerOf ((s.cpu k).l "S") ([0] ++ [(s.cpu k).l "va"]) = .user ((s.cpu k).l "S") :=
    ownerOf_user hA _ _
  have hleaf : ∀ e i, st.mem (.leaf e) i = none := fun e i => by rw [hA.mem]; rfl
  have hde : detOf s' ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") := ⟨k, hdk', by rw [hK.S, hK.va]⟩
  have hd : ∀ e', e' ≠ (s.cpu k).l "S" * 2 + (s.cpu k).l "va" → (detOf s' e' ↔ detOf s e') := by
    intro e' hne
    constructor
    · rintro ⟨c, hc, hce⟩
      by_cases hck : c = k
      · subst hck; rw [hK.S, hK.va] at hce; exact absurd hce.symm hne
      · rw [hK.oth c hck] at hc hce; exact ⟨c, hc, hce⟩
    · rintro ⟨c, hc, hce⟩
      have hck : c ≠ k := fun e => hnk (e ▸ Or.inr (Or.inr hc))
      exact ⟨c, by rw [hK.oth c hck]; exact hc, by rw [hK.oth c hck]; exact hce⟩
  have hdiv : ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") / 2 = (s.cpu k).l "S" := by omega
  refine ⟨_, VM.Step.unmap ((s.cpu k).l "S") [0] ((s.cpu k).l "va") (.utab ((s.cpu k).l "S"))
            (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) [] (parent_utab hA _ _ hS2) hmem
            (Or.inl ⟨by rw [hown]; exact ops_none hI hA hlk hnk, rfl⟩) (fun h => by cases h)
            ((hA.live _).2 hS2), ?_⟩
  have hops := ops_open (st' := { st with
      mem := fun pg i => if pg = CPage.utab ((s.cpu k).l "S") ∧ i = (s.cpu k).l "va" then none else st.mem pg i,
      status := fun y => if inSub st.mem (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) y
        then .detached (st.ownerOf ((s.cpu k).l "S") ([0] ++ [(s.cpu k).l "va"])) else st.status y,
      ops := fun o => if o = st.ownerOf ((s.cpu k).l "S") ([0] ++ [(s.cpu k).l "va"])
        then some { paths := [] ++ [[0] ++ [(s.cpu k).l "va"]], phase := .written } else st.ops o })
    hI hA hK hlk hnk (Or.inr (Or.inr hdk')) (by funext o; show (if o = _ then _ else _) = _; rw [hown]; rfl)
  exact
    { split := hA.split, root := hA.root, kroot := hA.kroot
      mem := by
        show _ = memOf s'
        rw [memOf_set _ _ 0 hS1 hS2 hva hg, hA.mem]
        funext P i; simp
      cr3 := fun c => (hA.cr3 c).trans (hK.cr c).symm
      joined := hA.joined, cpuset := hA.cpuset
      status := by
        show _ = statusOf s'
        rw [statusOf_unmap _ hg hde hd]
        funext y
        simp only [inSub_leaf st.mem hleaf, hown, hdiv, hA.status]
      opsKern := by
        show (if Owner.kern = st.ownerOf _ _ then _ else st.ops .kern) = none
        rw [hown]; simp [hA.opsKern]
      opsUser := hops.1, opsNone := hops.2, live := hA.live
      perm := fun S' v h1 h2 h3 h4 => by
        have hne2 : S' * 2 + v ≠ (s.cpu k).l "S" * 2 + (s.cpu k).l "va" := fun e => by
          rw [hg, e] at h4; simp at h4
        rw [hg, ite_eq_right (fun e => absurd e hne2)] at h4
        rw [hprm]; exact hA.perm S' v h1 h2 h3 h4 }

/-- The write-protect of a share: the machine's `narrow` to
read-only, which opens the space's operation; the mapping stays. -/
theorem abs_narrow (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hK : KStep s s' k) (hlk : holdsL (s.cpu k)) (hva : (s.cpu k).l "va" < 2)
    (hS1 : 1 ≤ (s.cpu k).l "S") (hS2 : (s.cpu k).l "S" ≤ 2)
    (hnk : ¬ inOp (s.cpu k)) (hok' : inOp (s'.cpu k)) (hndk' : ¬ inDet (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (he : s.g "pte" ((s.cpu k).l "S" * 2 + (s.cpu k).l "va") ≠ 0)
    (hprm : ∀ v, s'.g "prm" v = if v = (s.cpu k).l "S" * 2 + (s.cpu k).l "va" then 8 else s.g "prm" v) :
    ∃ st', VM.Step st st' ∧ Abs s' st' := by
  have hmem : st.mem (.utab ((s.cpu k).l "S")) ((s.cpu k).l "va") =
      some (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) := by
    rw [hA.mem]; simp [memOf, he, hS1, hS2, hva]
  have hown : st.ownerOf ((s.cpu k).l "S") ([0] ++ [(s.cpu k).l "va"]) = .user ((s.cpu k).l "S") :=
    ownerOf_user hA _ _
  have hdk : inDet (s'.cpu k) ↔ inDet (s.cpu k) :=
    ⟨fun h => absurd h hndk', fun h => absurd (Or.inr (Or.inr h)) hnk⟩
  have hle : Perm.le (permOfProt 8) (st.perm (.utab ((s.cpu k).l "S")) ((s.cpu k).l "va")) := by
    rw [hA.perm _ _ hS1 hS2 hva he]
    have hc := (hI.prmC ((s.cpu k).l "S" * 2 + (s.cpu k).l "va"))
    refine ⟨fun h => by simp [permOfProt] at h, fun h => by simp [permOfProt] at h, fun _ => ?_⟩
    rcases hc with h0 | h0 | h0 <;> rw [h0] <;> simp [permOfProt]
  refine ⟨_, VM.Step.narrow ((s.cpu k).l "S") [0] ((s.cpu k).l "va") (.utab ((s.cpu k).l "S"))
            (.leaf ((s.cpu k).l "S" * 2 + (s.cpu k).l "va")) (permOfProt 8) [] (parent_utab hA _ _ hS2) hmem hle
            (Or.inl ⟨by rw [hown]; exact ops_none hI hA hlk hnk, rfl⟩) (fun h => by cases h)
            ((hA.live _).2 hS2), ?_⟩
  have hops := ops_open (st' := { st with
      perm := fun pg i => if pg = CPage.utab ((s.cpu k).l "S") ∧ i = (s.cpu k).l "va"
        then permOfProt 8 else st.perm pg i,
      ops := fun o => if o = st.ownerOf ((s.cpu k).l "S") ([0] ++ [(s.cpu k).l "va"])
        then some { paths := [] ++ [[0] ++ [(s.cpu k).l "va"]], phase := .written } else st.ops o })
    hI hA hK hlk hnk hok' (by funext o; show (if o = _ then _ else _) = _; rw [hown]; rfl)
  exact
    { split := hA.split, root := hA.root, kroot := hA.kroot
      mem := hA.mem.trans (memOf_congr hg).symm
      cr3 := fun c => (hA.cr3 c).trans (hK.cr c).symm
      joined := hA.joined, cpuset := hA.cpuset
      status := hA.status.trans (statusOf_congr hg (detOf_keep hK hdk)).symm
      opsKern := by
        show (if Owner.kern = st.ownerOf _ _ then _ else st.ops .kern) = none
        rw [hown]; simp [hA.opsKern]
      opsUser := hops.1, opsNone := hops.2, live := hA.live
      perm := fun S' v h1 h2 h3 h4 => by
        by_cases hc : S' = (s.cpu k).l "S" ∧ v = (s.cpu k).l "va"
        · obtain ⟨rfl, rfl⟩ := hc
          simp [hprm]
        · have hne : CPage.utab S' = CPage.utab ((s.cpu k).l "S") ∧ v = (s.cpu k).l "va" ↔ False :=
            ⟨fun hh => hc ⟨CPage.utab.inj hh.1, hh.2⟩, False.elim⟩
          have hne2 : S' * 2 + v ≠ (s.cpu k).l "S" * 2 + (s.cpu k).l "va" := fun e => hc (ent_inj h3 hva e)
          rw [hg] at h4
          simp only [hne, ite_false, hprm, hne2]; exact hA.perm S' v h1 h2 h3 h4 }

theorem reach_trans {a b c : St CPage Nat (Fin n)} (h1 : VM.Reach a b) (h2 : VM.Reach b c) : VM.Reach a c := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Every CPU of a list acknowledges an owner's operation in turn: the
operation's pending set loses the list, and nothing but the TLBs and
that operation changes. (vm/space_sim.lean's, over this module's
pages.) -/
theorem acks (o : Owner Nat) (st : St CPage Nat (Fin n)) (paths : List Path) (r : Fin n → Prop)
    (hop : st.ops o = some { paths := paths, phase := .flushing r }) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, r c) →
    ∃ st', VM.Reach st st' ∧ st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.cr3 = st.cr3 ∧ st'.joined = st.joined ∧ st'.cpuset = st.cpuset ∧
      st'.status = st.status ∧ (∀ o', o' ≠ o → st'.ops o' = st.ops o') ∧
      st'.ops o = some { paths := paths, phase := .flushing (fun c => r c ∧ c ∉ L) } ∧
      st'.live = st.live ∧ st'.perm = st.perm := by
  intro L
  induction L generalizing st r with
  | nil =>
    intro _ _
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, rfl, rfl⟩
    rw [hop]
    have : (fun c => r c ∧ c ∉ ([] : List (Fin n))) = r :=
      funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    rw [this]
  | cons c L' ih =>
    intro hnd hr
    have hc : r c := hr c (List.mem_cons.2 (Or.inl rfl))
    have hnd' : L'.Nodup := (List.nodup_cons.1 hnd).2
    have hcL : c ∉ L' := (List.nodup_cons.1 hnd).1
    let st1 : St CPage Nat (Fin n) :=
      { st with cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ Op.touches { paths := paths, phase := .flushing r } p),
                ops := fun o' => if o' = o
                  then some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                  else st.ops o' }
    have hs1 : VM.Step st st1 := VM.Step.ack o { paths := paths, phase := .flushing r } r c hop rfl hc
    have hop1 : st1.ops o = some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) } := by
      simp [st1]
    obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ih st1 (fun c' => r c' ∧ c' ≠ c) hop1 hnd'
        (fun c' hc' => ⟨hr c' (List.mem_cons.2 (Or.inr hc')), fun e => hcL (e ▸ hc')⟩)
    refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre,
            h1, h2, h3, h4, h5, h6, h7, h8, fun o' ho' => (h9 o' ho').trans (by simp [st1, ho']), ?_, h11, h12⟩
    rw [h10]
    have hfun : (fun c' => (r c' ∧ c' ≠ c) ∧ c' ∉ L') = fun c' => r c' ∧ c' ∉ c :: L' := by
      funext c'
      apply propext
      constructor
      · rintro ⟨⟨hr', hne⟩, hnm⟩
        refine ⟨hr', fun hm => ?_⟩
        rcases List.mem_cons.1 hm with e | e
        · exact hne e
        · exact hnm e
      · rintro ⟨hr', hnm⟩
        exact ⟨⟨hr', fun e => hnm (List.mem_cons.2 (Or.inl e))⟩, fun hm => hnm (List.mem_cons.2 (Or.inr hm))⟩
    rw [hfun]

/-- The cross-call: the machine's `snapshot` of the space's set, every
member's `ack`, and `done`. What the operation detached is free, and
the space has no operation. -/
theorem abs_flush (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hK : KStep s s' k) (hva : (s.cpu k).l "va" < 2)
    (hok : inOp (s.cpu k)) (hnk' : ¬ inOp (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) :
    ∃ st', VM.Reach st st' ∧ Abs s' st' := by
  have hlk := hok.holds
  have ho := hA.opsUser k hok
  let S := (s.cpu k).l "S"
  let paths : List Path := [[0, (s.cpu k).l "va"]]
  -- the snapshot
  let st1 : St CPage Nat (Fin n) :=
    { st with ops := fun o' => if o' = .user S
                      then some { paths := paths, phase := .flushing (st.members (.user S)) } else st.ops o' }
  have hs1 : VM.Step st st1 := VM.Step.snapshot (.user S) _ ho rfl
  have hop1 : st1.ops (.user S) = some { paths := paths, phase := .flushing (st.members (.user S)) } := by
    simp [st1]
  -- the members acknowledge
  let L : List (Fin n) := (List.finRange n).filter (fun c => decide (st.cpuset S c))
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have hmemL : ∀ c, c ∈ L ↔ st.cpuset S c := by
    intro c
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  obtain ⟨st2, hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    acks (.user S) st1 paths (st.members (.user S)) hop1 L hLnd (fun c hc => (hmemL c).1 hc)
  -- done
  have hnone : ∀ c, ¬ (st.members (.user S) c ∧ c ∉ L) := fun c hc => hc.2 ((hmemL c).2 hc.1)
  have hs3 := VM.Step.done (st := st2) (.user S) _ _ h10 rfl hnone
  refine ⟨_, VM.Reach.step (reach_trans (VM.Reach.step VM.Reach.refl hs1) hre) hs3, ?_⟩
  have hmem2 : st2.mem = memOf s := by rw [h4]; exact hA.mem
  have hst2 : st2.status = statusOf s := by rw [h8]; exact hA.status
  have hS' : ∀ e', e' / 2 = S → ¬ detOf s' e' := by
    rintro e' he' ⟨c, hc, hce⟩
    by_cases hck : c = k
    · subst hck; exact hnk' (Or.inr (Or.inr hc))
    · rw [hK.oth c hck] at hc hce
      have hvc := (hI.cpu c).vaR (inOp.pc7 (Or.inr (Or.inr hc)))
      exact hck (hI.op_excl (Or.inr (Or.inr hc)) hlk (by omega))
  have hd : ∀ e', e' / 2 ≠ S → (detOf s' e' ↔ detOf s e') := by
    intro e' hne
    constructor
    · rintro ⟨c, hc, hce⟩
      have hck : c ≠ k := fun e => hnk' (e ▸ Or.inr (Or.inr hc))
      rw [hK.oth c hck] at hc hce; exact ⟨c, hc, hce⟩
    · rintro ⟨c, hc, hce⟩
      have hck : c ≠ k := fun e => by subst e; exact hne (by omega)
      exact ⟨c, by rw [hK.oth c hck]; exact hc, by rw [hK.oth c hck]; exact hce⟩
  exact
    { split := h1.trans hA.split
      root := fun S' => (congrFun h2 S').trans (hA.root S')
      kroot := h3.trans hA.kroot
      mem := by
        show (fun pg i => if st2.status pg = .detached (.user S) then none else st2.mem pg i) = memOf s'
        rw [hmem2, hst2, memOf_congr hg]
        funext pg i
        cases pg with
        | kroot => simp [memOf]
        | leaf e => simp [memOf]
        | uroot S' => simp only [statusOf]; split <;> simp
        | utab S' => simp only [statusOf]; split <;> simp
      cr3 := fun c => (congrFun h5 c).trans ((hA.cr3 c).trans (hK.cr c).symm)
      joined := fun c => (congrFun h6 c).trans (hA.joined c)
      cpuset := fun S' c => by
        show st2.cpuset S' c ↔ st2.cr3 c = S'
        rw [h7, h5]; exact hA.cpuset S' c
      status := by
        show (fun y => if st2.status y = .detached (.user S) then .free else st2.status y) = statusOf s'
        rw [hst2, statusOf_done S hg hS' hd]
      opsKern := by
        show (if Owner.kern = Owner.user S then none else st2.ops .kern) = none
        rw [h9 .kern (by simp)]; simp [st1, hA.opsKern]
      opsUser := fun c h => by
        have hck : c ≠ k := fun e => hnk' (e ▸ h)
        rw [hK.oth c hck] at h ⊢
        have hne : (s.cpu c).l "S" ≠ S := fun e => hck (hI.op_excl h hlk e)
        have hne' : (Owner.user ((s.cpu c).l "S") : Owner Nat) ≠ .user S := fun e => hne (Owner.user.inj e)
        show (if Owner.user ((s.cpu c).l "S") = Owner.user S then none else st2.ops _) = _
        rw [ite_eq_right (fun e => absurd e hne'), h9 _ hne']
        simp only [st1, hne', ite_false]; exact hA.opsUser c h
      opsNone := fun S' hS'' => by
        show (if Owner.user S' = Owner.user S then none else st2.ops (.user S')) = none
        by_cases hc : S' = S
        · subst hc; simp
        · have hne' : (Owner.user S' : Owner Nat) ≠ .user S := fun e => hc (Owner.user.inj e)
          rw [ite_eq_right (fun e => absurd e hne'), h9 _ hne']
          simp only [st1, hne', ite_false]
          refine hA.opsNone S' (fun c h => ?_)
          by_cases hck : c = k
          · subst hck; exact fun e => hc e.symm
          · have := hS'' c (by rw [hK.oth c hck]; exact h)
            rwa [hK.oth c hck] at this
      live := fun S' => by
        show st2.live S' ↔ S' ≤ 2
        rw [h11]; exact hA.live S'
      perm := fun S' v a1 a2 a3 a4 => by
        show st2.perm (.utab S') v = _
        rw [hg] at a4
        rw [h12, hprm]; exact hA.perm S' v a1 a2 a3 a4 }

/-- The step that fixes a CPU's space: the machine's `join` and
`load`. The CPU enters its space's set before its root is loaded and
never leaves. -/
theorem abs_join {st : St CPage Nat (Fin n)} (hA : Abs s st) {s' : Sys n} (k : Fin n)
    (hoth : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hpc' : 4 ≤ (s'.cpu k).pc) (hS' : (s'.cpu k).l "S" ≤ 2)
    (hnk : ¬ inOp (s.cpu k)) (hnk' : ¬ inOp (s'.cpu k))
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) :
    ∃ st', VM.Reach st st' ∧ Abs s' st' := by
  have hs1 := VM.Step.join (st := st) k ((s'.cpu k).l "S") (hA.joined k) ((hA.live _).2 hS')
  refine ⟨_, VM.Reach.step (VM.Reach.step VM.Reach.refl hs1) (VM.Step.load k ((s'.cpu k).l "S") ?_), ?_⟩
  · simp
  have hdet : ∀ e, detOf s' e ↔ detOf s e := by
    intro e
    constructor
    · rintro ⟨c, hc, hce⟩
      have hck : c ≠ k := fun e => hnk' (e ▸ Or.inr (Or.inr hc))
      rw [hoth c hck] at hc hce; exact ⟨c, hc, hce⟩
    · rintro ⟨c, hc, hce⟩
      have hck : c ≠ k := fun e => hnk (e ▸ Or.inr (Or.inr hc))
      exact ⟨c, by rw [hoth c hck]; exact hc, by rw [hoth c hck]; exact hce⟩
  have hops := ops_keep (st' := st) hA hoth hnk hnk' rfl
  exact
    { split := hA.split, root := hA.root, kroot := hA.kroot
      mem := hA.mem.trans (memOf_congr hg).symm
      cr3 := fun c => by
        dsimp only
        by_cases hc : c = k
        · subst hc; simp [cr3Of, hpc']
        · simp only [hc, ↓reduceIte, hoth c hc]; exact hA.cr3 c
      joined := fun c => by
        dsimp only
        by_cases hc : c = k
        · simp [hc]
        · simp only [hc, ↓reduceIte]; exact hA.joined c
      cpuset := fun S c => by
        dsimp only
        have h0 := hA.cpuset S c
        by_cases hc : c = k
        · subst hc
          simp only [true_and, and_true, ↓reduceIte]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Classical.byContradiction fun hne => h2 ⟨(h0.1 h1).symm, fun e => hne e.symm⟩
            · exact h1.symm
          · intro e; exact ⟨Or.inr e.symm, fun hh => hh.2 e.symm⟩
        · simp only [hc, and_false, or_false, false_and, not_false_eq_true, and_true, ↓reduceIte]
          exact h0
      status := hA.status.trans (statusOf_congr hg hdet).symm
      opsKern := hA.opsKern, opsUser := hops.1, opsNone := hops.2, live := hA.live
      perm := fun S'' v a1 a2 a3 a4 => by
        rw [hg] at a4
        rw [hprm]; exact hA.perm S'' v a1 a2 a3 a4 }

/-! ## The simulation -/

theorem kstep_mk (k : Fin n) (c' : Cpu) (g' : Store) (hS : c'.l "S" = (s.cpu k).l "S")
    (hva : c'.l "va" = (s.cpu k).l "va") (h4 : 4 ≤ (s.cpu k).pc) (h4' : 4 ≤ c'.pc) :
    KStep s { g := g', cpu := upd s.cpu k c', ctx := s.ctx } k :=
  ⟨fun c hc => upd_ne _ _ _ _ hc, by simpa using hS, by simpa using hva, ⟨h4, by simpa using h4'⟩⟩

/-- A stutter, of a step of `k` given by its new CPU state. -/
theorem stutter_k {st : St CPage Nat (Fin n)} (hA : Abs s st) (k : Fin n) (c' : Cpu) (g' : Store)
    (hpte : ∀ v, g' "pte" v = s.g "pte" v) (hprm : ∀ v, s.g "pte" v ≠ 0 → g' "prm" v = s.g "prm" v)
    (hcr : cr3Of c' = cr3Of (s.cpu k)) (hdet : inDet c' ↔ inDet (s.cpu k)) (hop : inOp c' ↔ inOp (s.cpu k))
    (hSv : inOp (s.cpu k) → c'.l "S" = (s.cpu k).l "S" ∧ c'.l "va" = (s.cpu k).l "va") :
    Abs { g := g', cpu := upd s.cpu k c', ctx := s.ctx } st := by
  refine hA.stutter hpte hprm (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c h => ?_)
  all_goals
    by_cases hc : c = k
    · subst hc; simp only [upd_same]; first | exact hcr | exact hdet | exact hop | exact hSv h
    · simp [upd_ne _ _ _ _ hc]

/-- One step of the machine is a run of it. -/
theorem of_step {st : St CPage Nat (Fin n)} {s' : Sys n} (h : ∃ st', VM.Step st st' ∧ Abs s' st') :
    ∃ st', VM.Reach st st' ∧ Abs s' st' :=
  let ⟨st', hs, ha⟩ := h
  ⟨st', VM.Reach.step VM.Reach.refl hs, ha⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Every step of the program is a run of the machine. -/
theorem sim (k : Fin n) (v : Nat) (hI : Inv s) {st : St CPage Nat (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  by_cases hm' : (s.cpu k).pc ∉ moving
  · exact ⟨st, VM.Reach.refl, stutter_step k v hA hm'⟩
  have hm := Classical.not_not.1 hm'
  simp only [moving, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- 3: the CPU's space is fixed
    have hk := hI.cpu k
    have hs0 := hk.sR0 hp
    step_simp hp progA_eq
    exact abs_join hA k (fun c hc => upd_ne _ _ _ _ hc) (by simp) (by simp [upd_apply]; omega)
      (by unfold inOp inDet; omega) (by simp [inOp, inDet]) (fun v => rfl) (fun v => rfl)
  · -- 29: the permission of an empty entry
    have hk := hI.cpu k
    have hem := hk.empty (by omega)
    step_simp hp progA_eq
    refine ⟨st, VM.Reach.refl, stutter_k hA k _ _ (fun v => by simp [Store.set_def]) (fun v hv => ?_)
      (by simp [cr3Of, hp]) (by simp [inDet, hp]) (by simp [inOp, inDet, hp]) (fun _ => ⟨rfl, rfl⟩)⟩
    have hne : v ≠ (s.cpu k).l "e" := fun e => hv (e ▸ hem)
    simp [Store.set_def, hne]
  · -- 30: the entry's frame
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hem := hk.empty (by omega)
    have hu := hk.nNe (by omega)
    step_simp hp progA_eq
    exact of_step (abs_map hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) ((s.cpu k).l "n") (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inOp, inDet])
      (fun v => by simp [Store.set_def, hE]) hu (by rw [← hE]; exact hem) (fun v => by simp [Store.set_def]))
  · -- 65: the write-protect of a share
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hsf := hk.shF (by omega)
    have hw := hk.shWord hp
    step_simp hp progA_eq
    exact of_step (abs_narrow hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inOp]) (by simp [inDet])
      (fun v => by simp [Store.set_def]) (by rw [← hE, hsf.1]; exact hsf.2)
      (fun v => by simp [Store.set_def, hE, hw]))
  · -- 67: the cross-call
    have hk := hI.cpu k
    step_simp hp progA_eq
    exact abs_flush hI hA k (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (hk.vaR (by omega))
      (by unfold inOp inDet; omega) (by simp [inOp, inDet]) (fun v => rfl) (fun v => rfl)
  · -- 99: the permission of an empty entry
    have hk := hI.cpu k
    have hem := hk.empty (by omega)
    step_simp hp progA_eq
    refine ⟨st, VM.Reach.refl, stutter_k hA k _ _ (fun v => by simp [Store.set_def]) (fun v hv => ?_)
      (by simp [cr3Of, hp]) (by simp [inDet, hp]) (by simp [inOp, inDet, hp]) (fun _ => ⟨rfl, rfl⟩)⟩
    have hne : v ≠ (s.cpu k).l "e" := fun e => hv (e ▸ hem)
    simp [Store.set_def, hne]
  · -- 100: the entry's frame
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hem := hk.empty (by omega)
    have hu := hk.nNe (by omega)
    step_simp hp progA_eq
    exact of_step (abs_map hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) ((s.cpu k).l "n") (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inOp, inDet])
      (fun v => by simp [Store.set_def, hE]) hu (by rw [← hE]; exact hem) (fun v => by simp [Store.set_def]))
  · -- 136: the sole holder's entry writable again
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hx := hk.cwX (by omega)
    have h8 := hk.cwCow (by omega)
    have hw := hk.cwW1 hp
    step_simp hp progA_eq
    exact of_step (abs_widen hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inOp, inDet])
      (fun v => by simp [Store.set_def]) (by rw [← hE, hx.1]; exact hx.2) (by rw [← hE]; exact h8)
      (fun v => by simp [Store.set_def, hE, hw]))
  · -- 147: the entry cleared
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hx := hk.cwX (by omega)
    step_simp hp progA_eq
    exact of_step (abs_unmap hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inDet])
      (fun v => by simp [Store.set_def, hE]) (by rw [← hE, hx.1]; exact hx.2) (fun v => by simp [Store.set_def]))
  · -- 149: the cross-call
    have hk := hI.cpu k
    step_simp hp progA_eq
    exact abs_flush hI hA k (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (hk.vaR (by omega))
      (by unfold inOp inDet; omega) (by simp [inOp, inDet]) (fun v => rfl) (fun v => rfl)
  · -- 151: the permission of an empty entry
    have hk := hI.cpu k
    have hem := hk.empty (by omega)
    step_simp hp progA_eq
    refine ⟨st, VM.Reach.refl, stutter_k hA k _ _ (fun v => by simp [Store.set_def]) (fun v hv => ?_)
      (by simp [cr3Of, hp]) (by simp [inDet, hp]) (by simp [inOp, inDet, hp]) (fun _ => ⟨rfl, rfl⟩)⟩
    have hne : v ≠ (s.cpu k).l "e" := fun e => hv (e ▸ hem)
    simp [Store.set_def, hne]
  · -- 152: the entry's frame
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hem := hk.empty (by omega)
    have hwd := hk.cwWord (by omega)
    have hu : (s.cpu k).l "word" ≠ 0 := by rw [hwd]; exact hk.nNe (by omega)
    step_simp hp progA_eq
    exact of_step (abs_map hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) ((s.cpu k).l "word") (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inOp, inDet])
      (fun v => by simp [Store.set_def, hE]) hu (by rw [← hE]; exact hem) (fun v => by simp [Store.set_def]))
  · -- 181: the entry cleared
    have hk := hI.cpu k
    have hE := hk.eE (by omega)
    have hx := hk.unX (by omega)
    step_simp hp progA_eq
    exact of_step (abs_unmap hI hA k
      (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (by unfold holdsL; omega) (hk.vaR (by omega))
      (hk.sR (by omega)).1 (hk.sR (by omega)).2 (by unfold inOp inDet; omega) (by simp [inDet])
      (fun v => by simp [Store.set_def, hE]) (by rw [← hE, hx.1]; exact hx.2) (fun v => by simp [Store.set_def]))
  · -- 183: the cross-call
    have hk := hI.cpu k
    step_simp hp progA_eq
    exact abs_flush hI hA k (kstep_mk k _ _ rfl rfl (by omega) (by simp)) (hk.vaR (by omega))
      (by unfold inOp inDet; omega) (by simp [inOp, inDet]) (fun v => rfl) (fun v => rfl)

/-! ## The kernel and the hardware together -/

/-- The program and the machine, each stepping: the program's steps
(with the machine's run for each), and the hardware filling and
evicting TLB entries as it may. -/
inductive CReach : Sys n → St CPage Nat (Fin n) → Prop
  | start : CReach (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St CPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

/-- `Abs` says nothing about the TLBs. -/
theorem Abs.tlb {s : Sys n} {st : St CPage Nat (Fin n)} (hA : Abs s st) (t : Fin n → Path → CPage → Perm → Prop) :
    Abs s { st with cache := t } :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem, hA.cr3, hA.joined, hA.cpuset, hA.status, hA.opsKern, hA.opsUser, hA.opsNone,
   hA.live, hA.perm⟩

/-- Along every combined trace the program is reachable, the machine's
state is the program's, and the machine's invariant holds. -/
theorem creach_inv {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, absOf_abs (fun c => by simp [inOp, inDet, init]) _, abs_init_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- The program never asks the machine for a step it forbids. -/
theorem creach_sim {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-! ## What a cached pair may allow -/

/-- A mapping the tables grant `w` is a mapped entry whose word allows
`w`. -/
theorem grants_leaf {st : St CPage Nat (Fin n)} (hA : Abs s st) (e : Nat) (w : Perm) (h : st.grants (.leaf e) w) :
    s.g "pte" e ≠ 0 ∧ Perm.le w (permOfProt (s.g "prm" e)) := by
  obtain ⟨P, j, hm, hle⟩ := h
  rw [hA.mem] at hm
  cases P with
  | kroot => simp [memOf] at hm
  | leaf e' => simp [memOf] at hm
  | uroot S => simp only [memOf] at hm; split at hm <;> cases hm
  | utab S =>
    simp only [memOf] at hm
    split at hm
    · rename_i hc
      cases hm
      rw [hA.perm S j hc.1 hc.2.1 hc.2.2.1 hc.2.2.2] at hle
      exact ⟨hc.2.2.2, hle⟩
    · cases hm

/-- A walk that ends at a mapping is a walk of the mapping's space. -/
theorem walk_leaf {st : St CPage Nat (Fin n)} (hA : Abs s st) (S : Nat) (p : Path) (e : Nat)
    (h : st.walk S p = some (.leaf e)) : e / 2 = S := by
  cases p with
  | nil => simp [St.walk] at h
  | cons i r =>
    simp only [St.walk, St.base, hA.split, hA.root, hA.kroot, hA.mem] at h
    by_cases hi : 1 ≤ i
    · simp [hi, walkFrom, memOf] at h
    · simp only [hi, ite_false, walkFrom, memOf] at h
      split at h
      · cases h
      · rename_i pg hpg
        split at hpg
        · cases hpg
          cases r with
          | nil => simp [walkFrom] at h
          | cons j r' =>
            simp only [walkFrom, memOf] at h
            split at h
            · cases h
            · rename_i pg' hpg'
              split at hpg'
              · rename_i hc
                cases hpg'
                cases r' with
                | nil =>
                  simp only [walkFrom, Option.some.injEq, CPage.leaf.injEq] at h
                  omega
                | cons j' r'' => simp [walkFrom, memOf] at h
              · cases hpg'
        · cases hpg

/-- A cached pair that allows writing is of an entry mapped writable
now, or its CPU's space has an operation in flight (which owes that
CPU a flush before it returns). -/
theorem cached_write {st : St CPage Nat (Fin n)} (h : CReach s st) (c : Fin n) (p : Path) (e : Nat) (w : Perm)
    (hc : st.cache c p (.leaf e) w) (hw : w.w = true) :
    (s.g "pte" e ≠ 0 ∧ s.g "prm" e = 1) ∨
    ∃ k : Fin n, inOp (s.cpu k) ∧ (s.cpu k).l "S" = cr3Of (s.cpu c) := by
  obtain ⟨hr, hA, hV⟩ := creach_inv h
  rcases hV.permOK c p _ w hc with hg | ⟨op, hop, -, -⟩
  · obtain ⟨hpte, hle⟩ := grants_leaf hA e w hg
    have hw' := hle.1 hw
    refine Or.inl ⟨hpte, ?_⟩
    rcases (inv_reach hr).prmC e with h0 | h0 | h0
    · rw [h0] at hw'; simp [permOfProt] at hw'
    · exact h0
    · rw [h0] at hw'; simp [permOfProt] at hw'
  · right
    have hown : st.ownerOf (st.cr3 c) p = .kern ∨ st.ownerOf (st.cr3 c) p = .user (st.cr3 c) := by
      cases p with
      | nil => exact Or.inr rfl
      | cons i r => simp only [St.ownerOf]; split <;> simp
    rcases hown with ho | ho
    · rw [ho, hA.opsKern] at hop; cases hop
    · rw [ho] at hop
      refine Classical.byContradiction fun hne => ?_
      have := hA.opsNone (st.cr3 c) (fun k hk hS => hne ⟨k, hk, by rw [hS, hA.cr3]⟩)
      rw [this] at hop; cases hop

/-- No write through a stale entry once the protect has returned: when
the share is about to count its new reference (pc 69, after the
write-protect and its cross-call), no CPU of any space holds a cached
pair for the entry that allows writing. -/
theorem share_clean {st : St CPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 69)
    (c : Fin n) (p : Path) (w : Perm) (hc : st.cache c p (.leaf ((s.cpu k).l "e")) w) : w.w = false := by
  obtain ⟨hr, hA, hV⟩ := creach_inv h
  have hI := inv_reach hr
  have hk := hI.cpu k
  have hE := hk.eE (by omega)
  have hsf := hk.shF (by omega)
  have hpr := hk.shProt (by omega)
  have hcd := hk.shCode (by omega) hsf.2
  have hva := hk.vaR (by omega)
  have hS := hk.sR (by omega)
  have hst : st.status (.leaf ((s.cpu k).l "e")) = .reachable := by
    have hne : s.g "pte" ((s.cpu k).l "e") ≠ 0 := by rw [hsf.1]; exact hsf.2
    have hent : entOK ((s.cpu k).l "e") := by unfold entOK; omega
    rw [hA.status]; simp only [statusOf, hent, hne, ne_eq, not_false_eq_true, and_self, ite_true]
  have hwalk := reachable_agrees hV c p _ ⟨w, hc⟩ hst
  have hcr := walk_leaf hA _ _ _ hwalk
  cases hwv : w.w with
  | false => rfl
  | true =>
    exfalso
    rcases cached_write h c p _ w hc hwv with ⟨_, h1⟩ | ⟨kk, hkk, hS'⟩
    · rw [hpr] at h1; omega
    · have hkl : holdsL (s.cpu k) := by unfold holdsL; omega
      have hcr3 := hA.cr3 c
      have : kk = k := hI.op_excl hkk hkl (by omega)
      subst this
      unfold inOp inDet at hkk; omega

/-- The fault's copying path, between its cross-call and the store of
the fresh frame (pc 150): no CPU remembers the entry's old mapping at
all, so none can reach the old frame through it. -/
theorem fault_clean {st : St CPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 150)
    (c : Fin n) (p : Path) : ¬ st.tlb c p (.leaf ((s.cpu k).l "e")) := by
  obtain ⟨hr, hA, hV⟩ := creach_inv h
  have hI := inv_reach hr
  have hk := hI.cpu k
  have hE := hk.eE (by omega)
  have hem := hk.empty (by omega)
  have hkl : holdsL (s.cpu k) := by unfold holdsL; omega
  have hnd : ¬ detOf s ((s.cpu k).l "e") := fun hd => by
    have := (hI.det_own hkl (hk.vaR (by omega)) hd (by have := hk.vaR (by omega); omega)).1
    unfold inDet at this; omega
  refine free_uncached hV _ ?_ c p
  rw [hA.status]; simp only [statusOf, hem, ne_eq, not_true_eq_false, and_false, ite_false, hnd]

/-- The unmap, after its cross-call has returned (pc 184): no CPU
remembers the cleared entry's old mapping at all, so none can reach
the dropped frame through it. -/
theorem unmap_clean {st : St CPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 184)
    (c : Fin n) (p : Path) : ¬ st.tlb c p (.leaf ((s.cpu k).l "e")) := by
  obtain ⟨hr, hA, hV⟩ := creach_inv h
  have hI := inv_reach hr
  have hk := hI.cpu k
  have hE := hk.eE (by omega)
  have hem := hk.unE (by omega)
  have hkl : holdsL (s.cpu k) := by unfold holdsL; omega
  have hnd : ¬ detOf s ((s.cpu k).l "e") := fun hd => by
    have := (hI.det_own hkl (hk.vaR (by omega)) hd (by have := hk.vaR (by omega); omega)).1
    unfold inDet at this; omega
  refine free_uncached hV _ ?_ c p
  rw [hA.status]; simp only [statusOf, hem, ne_eq, not_true_eq_false, and_false, ite_false, hnd]

end VM.Cow
