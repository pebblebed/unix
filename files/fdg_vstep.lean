-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_view

/-!
# files/fdg_vstep.lean

One instruction of the physical program against the same pc's of the
logical (PLAN.md, c26), a lemma a kind; files/fdg_vregen.py applies
them pc by pc (files/fdg_v1.lean and on).

`Rel sP sA`: the two states have the same CPUs and contexts, and
`sP`'s memory is `sA`'s seen through the tables (`RG`). A step keeps
it, both programs stepping the same CPU with the same choice:

* `rel_gen`: the same instruction in both, reading and writing no
  table's or storage's word, nor a table's size or storage;
  `rel_gen_at` where no successor is inside a scan or a copy, by the
  kernel's check of the two texts (`simG`);
* `rel_load`, `rel_store`: a section's load and store, the table's
  word in one program and its storage's in the other;
* `rel_pstore`: the allocator's zeroing and the growth's copy;
* `rel_stor`, `rel_cap`: a table's storage and size.

And `Inv2`'s own step (`inv2_gen_at`; the stores by the lemmas of
files/fdg_view.lean).
-/

set_option warningAsError true
-- The closers carry one broad simp set for every pc.
set_option linter.unusedSimpArgs false

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-- The state of the physical program at a state of the logical: the
same CPUs, its own memory. -/
def withG (s : Sys n) (gp : Store) : Sys n := { g := gp, cpu := s.cpu, ctx := s.ctx }

/-- The physical program's state against the logical's. -/
def Rel (sP sA : Sys n) : Prop := sP.cpu = sA.cpu ∧ sP.ctx = sA.ctx ∧ RG sP.g sA

theorem Rel.eq {sP sA : Sys n} (h : Rel sP sA) : sP = withG sA sP.g := by
  obtain ⟨h1, h2, -⟩ := h
  cases sP; simp only [withG] at h1 h2 ⊢; subst h1; subst h2; rfl

theorem rel_init : Rel (init n) (init n) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, fun lw pw _ t j _ => by simp [viewAt, init], fun _ _ _ _ _ _ _ => rfl⟩

/-- Both programs step by a plain instruction that leaves the CPU the
same in both. -/
theorem rel_of {gp : Store} {s : Sys n} {k : Fin n} {v : Nat} {iA iP : Instr}
    (hA : progA[(s.cpu k).pc]? = some iA) (hP : progP[(s.cpu k).pc]? = some iP)
    (pA : iA.plain = true) (pP : iP.plain = true)
    (hc : (execInstr gp (s.cpu k) v iP).2 = (execInstr s.g (s.cpu k) v iA).2)
    (hr : RG (execInstr gp (s.cpu k) v iP).1
      ({ g := (execInstr s.g (s.cpu k) v iA).1, cpu := upd s.cpu k (execInstr s.g (s.cpu k) v iA).2,
         ctx := s.ctx } : Sys n)) :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  rw [step_plain hA pA, step_plain (s := withG s gp) hP pP]
  exact ⟨by show upd s.cpu k (execInstr gp (s.cpu k) v iP).2 = upd s.cpu k (execInstr s.g (s.cpu k) v iA).2; rw [hc],
    rfl, hr⟩

/-! ## The same instruction in both -/

/-- A word that is no table's and no storage's. -/
def okName (w : String) : Bool :=
  w != "slot" && w != "cloex" && w != "resv" && w != "pslot" && w != "pclx" && w != "prsv"

theorem okName_not {w : String} (h : okName w = true) : ¬ isL w ∧ ¬ isP w := by
  simp only [okName, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨fun e => by rcases e with e | e | e <;> simp_all, fun e => by rcases e with e | e | e <;> simp_all⟩

/-- A plain instruction that names no table's or storage's word and
writes no table's size or storage. -/
def genOK (ins : Instr) : Bool :=
  ins.plain &&
  (match ins.ref? with
   | none => true
   | some r => okName r.name) &&
  (match ins.wref? with
   | none => true
   | some r => r.name != "stor" && r.name != "cap")

theorem wref_ref {ins : Instr} {r : Ref} (h : ins.wref? = some r) : ins.ref? = some r := by
  cases ins <;> simp_all [Instr.wref?, Instr.ref?]

theorem rel_gen {gp : Store} {s : Sys n} (r : RG gp s) {k : Fin n} {v : Nat} {ins : Instr}
    (hA : progA[(s.cpu k).pc]? = some ins) (hP : progP[(s.cpu k).pc]? = some ins) (hok : genOK ins = true)
    (hm : ∀ pw j, isP pw → j < 1024 → agr (execInstr s.g (s.cpu k) v ins).2 pw j →
      agr (s.cpu k) pw j ∧ (execInstr s.g (s.cpu k) v ins).2.l "ns" = (s.cpu k).l "ns") :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  simp only [genOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hpl, hrf⟩, hwf⟩ := hok
  have href : ∀ r', ins.ref? = some r' → gp r'.name (r'.eval (s.cpu k)) = s.g r'.name (r'.eval (s.cpu k)) :=
    fun r' hr' => by
      rw [hr'] at hrf
      exact r.oth _ (okName_not hrf).1 (okName_not hrf).2 _
  have hwn : ∀ w, (isL w ∨ isP w ∨ w = "stor" ∨ w = "cap") → ∀ r', ins.wref? = some r' → w ≠ r'.name :=
    fun w hw r' hr' e => by
      have h1 := wref_ref hr'
      rw [h1] at hrf; rw [hr'] at hwf
      simp only [Bool.and_eq_true, bne_iff_ne] at hwf
      rcases hw with hw | hw | hw | hw
      · exact (okName_not hrf).1 (e ▸ hw)
      · exact (okName_not hrf).2 (e ▸ hw)
      · exact hwf.1 (e ▸ hw)
      · exact hwf.2 (e ▸ hw)
  have hcpu := Wait.exec_cpu_congr ins gp s.g (s.cpu k) v href
  have frP : ∀ w, (isL w ∨ isP w ∨ w = "stor" ∨ w = "cap") → ∀ x, (execInstr gp (s.cpu k) v ins).1 w x = gp w x :=
    fun w hw x => Wait.exec_g_frame ins gp (s.cpu k) v (fun r' hr' hc => hwn w hw r' hr' hc.1)
  have frA : ∀ w, (isL w ∨ isP w ∨ w = "stor" ∨ w = "cap") → ∀ x,
      (execInstr s.g (s.cpu k) v ins).1 w x = s.g w x :=
    fun w hw x => Wait.exec_g_frame ins s.g (s.cpu k) v (fun r' hr' hc => hwn w hw r' hr' hc.1)
  refine rel_of hA hP hpl hpl hcpu ⟨fun w h1 h2 i => ?_, fun lw pw hc t j hj => ?_, fun lw pw hc c j hj ha => ?_⟩
  · exact Wait.exec_g_congr ins gp s.g (s.cpu k) v (r.oth w h1 h2 i) href
  · show (execInstr s.g (s.cpu k) v ins).1 lw (t * 1024 + j) = viewAt (execInstr gp (s.cpu k) v ins).1 pw t j
    unfold viewAt
    rw [frA lw (Or.inl hc.isL), frP "stor" (Or.inr (Or.inr (Or.inl rfl))), frP "cap" (Or.inr (Or.inr (Or.inr rfl))),
      frP pw (Or.inr (Or.inl hc.isP))]
    exact r.view lw pw hc t j hj
  · show (execInstr gp (s.cpu k) v ins).1 pw _ = (execInstr s.g (s.cpu k) v ins).1 pw _
    rw [frA pw (Or.inr (Or.inl hc.isP)), frP pw (Or.inr (Or.inl hc.isP))]
    exact (r.cpu_upd k _ (ctx' := s.ctx) hm).agree lw pw hc c j hj ha

/-! ### Where no successor is inside a scan or a copy -/

instance (c : Cpu) : Decidable (zFull c) := by unfold zFull; exact inferInstance
instance (c : Cpu) : Decidable (cpyWin c) := by unfold cpyWin; exact inferInstance
instance (c : Cpu) : Decidable (zLoop c) := by unfold zLoop; exact inferInstance

/-- A pc inside the allocator's scan, or from its end to the store
that ends the storage's time in hand. -/
def zonePc (p : Nat) : Bool :=
  decide (zFull ⟨p, 0, fun _ => 0⟩ ∨ cpyWin ⟨p, 0, fun _ => 0⟩ ∨ zLoop ⟨p, 0, fun _ => 0⟩)

theorem agr_zone {c : Cpu} {pw : String} {j : Nat} (h : agr c pw j) : zonePc c.pc = true := by
  obtain ⟨-, h | h | ⟨h, -⟩⟩ := h
  · exact decide_eq_true (Or.inl h)
  · exact decide_eq_true (Or.inr (Or.inl h))
  · exact decide_eq_true (Or.inr (Or.inr h))

/-- The two texts at `p`: one instruction, of the general kind, with
no successor inside a scan or a copy. -/
def simG (p : Nat) : Bool :=
  match progAL[p]?, progPL[p]? with
  | some a, some b => decide (a = b) && genOK a && (a.succs p).all (fun q => !zonePc q)
  | _, _ => false

theorem rel_gen_at {gp : Store} {s : Sys n} (r : RG gp s) {k : Fin n} {v : Nat} {p : Nat}
    (hp : (s.cpu k).pc = p) (hx : simG p = true) :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  unfold simG at hx
  cases hA : progAL[p]? with
  | none => rw [hA] at hx; exact absurd hx (by simp)
  | some a =>
    cases hP : progPL[p]? with
    | none => rw [hA, hP] at hx; exact absurd hx (by simp)
    | some b =>
      rw [hA, hP] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨⟨e, hok⟩, hz⟩ := hx
      subst e
      rw [← progA_eq, ← hp] at hA
      rw [← progP_eq, ← hp] at hP
      simp only [genOK, Bool.and_eq_true] at hok
      have hpl := hok.1.1
      refine rel_gen r hA hP (by simp only [genOK, Bool.and_eq_true]; exact hok) (fun pw j _ _ ha => ?_)
      have hmem := exec_pc_succs s.g (s.cpu k) v hpl
      have hq := List.all_eq_true.1 hz _ (hp ▸ hmem)
      have := agr_zone ha
      rw [this] at hq
      exact absurd hq (by simp)

/-! ## A section's load and store -/

theorem rel_load {gp : Store} {s : Sys n} (r : RG gp s) {k : Fin n} {v : Nat} {y lw pw : String} {ea ep : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.load y (Ref.at lw ea)))
    (hP : progP[(s.cpu k).pc]? = some (.load y (Ref.at pw ep)))
    (hv : gp pw (ep.eval (s.cpu k)) = s.g lw (ea.eval (s.cpu k)))
    (hm : ∀ pw' j, isP pw' → j < 1024 →
      agr { (s.cpu k) with pc := (s.cpu k).pc + 1, l := upd (s.cpu k).l y (s.g lw (ea.eval (s.cpu k))) } pw' j →
      agr (s.cpu k) pw' j ∧ upd (s.cpu k).l y (s.g lw (ea.eval (s.cpu k))) "ns" = (s.cpu k).l "ns") :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  refine rel_of hA hP rfl rfl ?_ ?_
  · simp only [execInstr, Ref.at_name, Ref.eval_at]; rw [hv]
  · simp only [execInstr, Ref.at_name, Ref.eval_at]
    exact r.cpu_upd k _ hm

theorem rel_store {gp : Store} {s : Sys n} (h : Inv s) (r : RG gp s) {k : Fin n} {v : Nat} {lw pw : String}
    {ea ep e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at lw ea) e))
    (hP : progP[(s.cpu k).pc]? = some (.store (Ref.at pw ep) e))
    (hc : chan lw pw) {t j x : Nat} (hea : ea.eval (s.cpu k) = t * 1024 + j) (hep : ep.eval (s.cpu k) = x * 1024 + j)
    (hj : j < 1024) (hst : s.g "stor" t = x) (hx : x ≠ 0)
    (hcap : j < s.g "cap" t ∨ (e.eval (s.cpu k) = 0 ∧ s.g lw (t * 1024 + j) = 0))
    (hstake : stake (s.cpu k) t)
    (hz : ∀ pw' j', ¬ agr { (s.cpu k) with pc := (s.cpu k).pc + 1 } pw' j') :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  refine rel_of hA hP rfl rfl rfl ?_
  simp only [execInstr, Ref.at_name, Ref.eval_at, hea, hep]
  exact RG.wr h r k _ hc hj hst hx hcap hstake hz

/-! ## A storage in hand, a table's storage, a table's size -/

theorem rel_pstore {gp : Store} {s : Sys n} (h : Inv s) (r : RG gp s) {k : Fin n} {v : Nat} {pw : String}
    {ea e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at pw ea) e))
    (hP : progP[(s.cpu k).pc]? = some (.store (Ref.at pw ea) e))
    (hp : isP pw) {j : Nat} (hea : ea.eval (s.cpu k) = (s.cpu k).l "ns" * 1024 + j) (hj : j < 1024)
    (hso : sown (s.cpu k) ((s.cpu k).l "ns"))
    (hm : ∀ pw' j', isP pw' → j' < 1024 → agr { (s.cpu k) with pc := (s.cpu k).pc + 1 } pw' j' →
      agr (s.cpu k) pw' j' ∨ (pw' = pw ∧ j' = j)) :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  refine rel_of hA hP rfl rfl rfl ?_
  simp only [execInstr, Ref.at_name, Ref.eval_at, hea]
  exact RG.pstore h r k _ hp hj hso (fun pw' j' h1 h3 ha => ⟨rfl, hm pw' j' h1 h3 ha⟩)

theorem rel_stor {gp : Store} {s : Sys n} (r : RG gp s) {k : Fin n} {v : Nat} {et e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at "stor" et) e))
    (hP : progP[(s.cpu k).pc]? = some (.store (Ref.at "stor" et) e))
    (hT : ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw (et.eval (s.cpu k) * 1024 + j) =
        if e.eval (s.cpu k) ≠ 0 ∧ j < s.g "cap" (et.eval (s.cpu k)) then gp pw (e.eval (s.cpu k) * 1024 + j) else 0)
    (hm : ∀ pw j, isP pw → j < 1024 → agr { (s.cpu k) with pc := (s.cpu k).pc + 1 } pw j → agr (s.cpu k) pw j) :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  refine rel_of hA hP rfl rfl rfl ?_
  simp only [execInstr, Ref.at_name, Ref.eval_at]
  exact RG.set_stor r k _ _ _ hT (fun pw j h1 h3 ha => ⟨hm pw j h1 h3 ha, rfl⟩)

theorem rel_cap {gp : Store} {s : Sys n} (r : RG gp s) {k : Fin n} {v : Nat} {et e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at "cap" et) e))
    (hP : progP[(s.cpu k).pc]? = some (.store (Ref.at "cap" et) e))
    (hT : ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw (et.eval (s.cpu k) * 1024 + j) =
        if s.g "stor" (et.eval (s.cpu k)) ≠ 0 ∧ j < e.eval (s.cpu k)
        then gp pw (s.g "stor" (et.eval (s.cpu k)) * 1024 + j) else 0)
    (hm : ∀ pw j, isP pw → j < 1024 → agr { (s.cpu k) with pc := (s.cpu k).pc + 1 } pw j → agr (s.cpu k) pw j) :
    Rel (step progP (withG s gp) k v) (step progA s k v) := by
  refine rel_of hA hP rfl rfl rfl ?_
  simp only [execInstr, Ref.at_name, Ref.eval_at]
  exact RG.set_cap r k _ _ _ hT (fun pw j h1 h3 ha => ⟨hm pw j h1 h3 ha, rfl⟩)

/-! ## What the table's words are under a storage about to be its own -/

/-- A table just claimed has nothing: no file, no flag, no mark. -/
theorem Inv.fresh_zero {s : Sys n} (h : Inv s) (h2 : Inv2 s) (k : Fin n) (ha : allocWin (s.cpu k))
    (h0 : s.g "stor" ((s.cpu k).l "nt") = 0) (hR : heldR (s.cpu k) = []) {lw : String} (hl : isL lw) {j : Nat}
    (hj : j < 1024) : s.g lw ((s.cpu k).l "nt" * 1024 + j) = 0 := by
  rcases hl with e | e | e <;> rw [e]
  · exact ((h.glob k).alT ha).2.2 j hj
  · exact h2.storZc _ j h0 hj
  · exact h.alloc_resv k ha hj hR

/-- The allocator's store of a new table's storage: the storage is
zeroed in both memories and the table has nothing. -/
theorem hT_alloc {gp : Store} {s : Sys n} (h : Inv s) (h2 : Inv2 s) (r : RG gp s) (k : Fin n)
    (ha : allocWin (s.cpu k)) (h0 : s.g "stor" ((s.cpu k).l "nt") = 0) (hR : heldR (s.cpu k) = [])
    (hf : zFull (s.cpu k)) (hnz : (s.cpu k).l "ns" ≠ 0) :
    ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw ((s.cpu k).l "nt" * 1024 + j) =
        if (s.cpu k).l "ns" ≠ 0 ∧ j < s.g "cap" ((s.cpu k).l "nt") then gp pw ((s.cpu k).l "ns" * 1024 + j) else 0 := by
  intro lw pw hc j hj
  rw [h.fresh_zero h2 k ha h0 hR hc.isL hj]
  have hz := (h.glob k).zDone hf hnz j hj
  have ha' := r.agree lw pw hc k j hj ⟨hnz, Or.inl hf⟩
  have : s.g pw ((s.cpu k).l "ns" * 1024 + j) = 0 := by
    rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2
  split
  · rw [ha', this]
  · rfl

/-- The allocator's store of a new table's size: it has no storage. -/
theorem hT_alloc_cap {gp : Store} {s : Sys n} (h : Inv s) (h2 : Inv2 s) (k : Fin n)
    (ha : allocWin (s.cpu k)) (h0 : s.g "stor" ((s.cpu k).l "nt") = 0) (hR : heldR (s.cpu k) = []) (x : Nat) :
    ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw ((s.cpu k).l "nt" * 1024 + j) =
        if s.g "stor" ((s.cpu k).l "nt") ≠ 0 ∧ j < x
        then gp pw (s.g "stor" ((s.cpu k).l "nt") * 1024 + j) else 0 := by
  intro lw pw hc j hj
  rw [h.fresh_zero h2 k ha h0 hR hc.isL hj, ifn (fun hq => hq.1 h0)]

/-- The growth's store of the new storage: below the old size it
holds the table's words, by the copy; from there up the table has
nothing. -/
theorem hT_grow {gp : Store} {s : Sys n} (h : Inv s) (h2 : Inv2 s) (r : RG gp s) (k : Fin n)
    (hw : cpyWin (s.cpu k)) (hnz : (s.cpu k).l "ns" ≠ 0)
    (hcap : s.g "cap" ((s.cpu k).l "fdt") = 64)
    (hall : ∀ x, x < 64 →
      s.g "pslot" ((s.cpu k).l "ns" * 1024 + x) = s.g "slot" ((s.cpu k).l "fdt" * 1024 + x) ∧
      s.g "pclx" ((s.cpu k).l "ns" * 1024 + x) = s.g "cloex" ((s.cpu k).l "fdt" * 1024 + x) ∧
      s.g "prsv" ((s.cpu k).l "ns" * 1024 + x) = s.g "resv" ((s.cpu k).l "fdt" * 1024 + x)) :
    ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw ((s.cpu k).l "fdt" * 1024 + j) =
        if (s.cpu k).l "ns" ≠ 0 ∧ j < s.g "cap" ((s.cpu k).l "fdt") then gp pw ((s.cpu k).l "ns" * 1024 + j) else 0 := by
  intro lw pw hc j hj
  have ha' := r.agree lw pw hc k j hj ⟨hnz, Or.inr (Or.inl hw)⟩
  rw [hcap]
  by_cases hlt : j < 64
  · rw [ifp ⟨hnz, hlt⟩, ha']
    have := hall j hlt
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact this.1.symm
    · exact this.2.1.symm
    · exact this.2.2.symm
  · rw [ifn (fun hq => hlt hq.2)]
    have hz := h.capZ ((s.cpu k).l "fdt") j (by omega) hj
    rcases hc with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
    · exact hz.1
    · exact h2.capZc _ j (by omega) hj
    · exact hz.2

/-- The growth's store of the new size: the table's storage is the
new one, which holds nothing from the old size up, where the table
has nothing. -/
theorem hT_grow_cap {gp : Store} {s : Sys n} (h : Inv s) (h2 : Inv2 s) (r : RG gp s) (k : Fin n)
    (hw : cpyWin (s.cpu k)) (hnz : (s.cpu k).l "ns" ≠ 0)
    (hst : s.g "stor" ((s.cpu k).l "fdt") = (s.cpu k).l "ns")
    (hcap : s.g "cap" ((s.cpu k).l "fdt") = 64) :
    ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw ((s.cpu k).l "fdt" * 1024 + j) =
        if s.g "stor" ((s.cpu k).l "fdt") ≠ 0 ∧ j < 1024
        then gp pw (s.g "stor" ((s.cpu k).l "fdt") * 1024 + j) else 0 := by
  intro lw pw hc j hj
  rw [hst, ifp ⟨hnz, hj⟩]
  by_cases hlt : j < 64
  · have := r.view lw pw hc ((s.cpu k).l "fdt") j hj
    rw [this, viewAt, r.stor, r.cap, hst, hcap, ifp ⟨hnz, hlt⟩]
  · have ha' := r.agree lw pw hc k j hj ⟨hnz, Or.inr (Or.inl hw)⟩
    have hhi := (h.glob k).cHi hw j (by omega) hj
    have hz := h.capZ ((s.cpu k).l "fdt") j (by omega) hj
    rw [ha']
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · rw [hz.1, hhi.1]
    · rw [h2.capZc _ j (by omega) hj, hhi.2.1]
    · rw [hz.2, hhi.2.2]

/-- The teardown's store that takes the storage out of its table: the
table has nothing left. -/
theorem hT_tear {gp : Store} {s : Sys n} (h : Inv s) (h2 : Inv2 s) (k : Fin n)
    (ht : tearing (s.cpu k)) (hR : heldR (s.cpu k) = []) (hpt : 1 ≤ (s.cpu k).l "fdt")
    (hi : s.g "cap" ((s.cpu k).l "fdt") ≤ (s.cpu k).l "i")
    (hz1 : ∀ j, j < (s.cpu k).l "i" → s.g "slot" ((s.cpu k).l "fdt" * 1024 + j) = 0)
    (hz2 : ∀ j, j < (s.cpu k).l "i" → s.g "cloex" ((s.cpu k).l "fdt" * 1024 + j) = 0) :
    ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw ((s.cpu k).l "fdt" * 1024 + j) =
        if (0 : Nat) ≠ 0 ∧ j < s.g "cap" ((s.cpu k).l "fdt") then gp pw (0 * 1024 + j) else 0 := by
  intro lw pw hc j hj
  rw [ifn (fun hq => hq.1 rfl)]
  have hzc := h.capZ ((s.cpu k).l "fdt") j
  rcases hc with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
  · by_cases hlt : j < (s.cpu k).l "i"
    · exact hz1 j hlt
    · exact (hzc (by omega) hj).1
  · by_cases hlt : j < (s.cpu k).l "i"
    · exact hz2 j hlt
    · exact h2.capZc _ j (by omega) hj
  · refine h.resv_none k hj (by rw [hR]; rfl) (fun c _ => ?_)
    have r0 := ((h.glob k).tdTop ht).1
    have := h.refs_ge (t := (s.cpu k).l "fdt") hpt c
    omega

/-! ## `Inv2`'s step where nothing it reads is written -/

/-- The check at a numeral pc, for the kernel. -/
def keepsAt (p : Nat) : Bool :=
  match progAL[p]? with
  | some ins => keepsC ins
  | none => true

theorem inv2_gen_at {s : Sys n} (h : Inv2 s) (k : Fin n) (v : Nat) {p : Nat} (hp : (s.cpu k).pc = p)
    (hx : keepsAt p = true) : Inv2 (step progA s k v) := by
  unfold keepsAt at hx
  cases hi : progAL[p]? with
  | none =>
    rw [← progA_eq, ← hp] at hi
    simp only [step, hi]; exact h
  | some ins =>
    rw [hi] at hx
    rw [← progA_eq, ← hp] at hi
    exact h.step_keeps k v hi hx

/-! ## `Inv2`'s step at the three stores -/

theorem inv2_clx {s : Sys n} (h2 : Inv2 s) {k : Fin n} {v : Nat} {ea e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at "cloex" ea) e)) {t j : Nat}
    (hea : ea.eval (s.cpu k) = t * 1024 + j) (hj : j < 1024)
    (hv : e.eval (s.cpu k) = 0 ∨ (s.g "stor" t ≠ 0 ∧ j < s.g "cap" t)) : Inv2 (step progA s k v) := by
  rw [step_plain hA rfl]
  simp only [execInstr, Ref.at_name, Ref.eval_at, hea]
  exact h2.set_clx t j _ hj hv

theorem inv2_stor {s : Sys n} (h2 : Inv2 s) {k : Fin n} {v : Nat} {et e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at "stor" et) e))
    (hv : e.eval (s.cpu k) = 0 → ∀ j, j < 1024 → s.g "cloex" (et.eval (s.cpu k) * 1024 + j) = 0) :
    Inv2 (step progA s k v) := by
  rw [step_plain hA rfl]
  simp only [execInstr, Ref.at_name, Ref.eval_at]
  exact h2.set_stor _ _ hv

theorem inv2_cap {s : Sys n} (h2 : Inv2 s) {k : Fin n} {v : Nat} {et e : Expr}
    (hA : progA[(s.cpu k).pc]? = some (.store (Ref.at "cap" et) e))
    (hv : ∀ j, e.eval (s.cpu k) ≤ j → j < 1024 → s.g "cloex" (et.eval (s.cpu k) * 1024 + j) = 0) :
    Inv2 (step progA s k v) := by
  rw [step_plain hA rfl]
  simp only [execInstr, Ref.at_name, Ref.eval_at]
  exact h2.set_cap _ _ hv

/-- The teardown's table has no flag left when its storage goes. -/
theorem tear_clx {s : Sys n} (h2 : Inv2 s) {t i : Nat} (hi : s.g "cap" t ≤ i)
    (hz : ∀ j, j < i → s.g "cloex" (t * 1024 + j) = 0) : ∀ j, j < 1024 → s.g "cloex" (t * 1024 + j) = 0 :=
  fun j hj => by
    by_cases hlt : j < i
    · exact hz j hlt
    · exact h2.capZc t j (by omega) hj

/-! ## The scan's and the copy's progress, at a numeral pc -/

set_option hygiene false in
/-- The stepped CPU opened (a branch split), then the roles of `agr`
at its pc and at the pc before. -/
macro "agr_open " hp:ident : tactic =>
  `(tactic| (
    (try dsimp only [execInstr, Expr.eval, Cond.eval, Ref.eval_at, Ref.at_name] at ha ⊢)
    (try simp only [$hp:ident, Nat.reduceAdd, decide_eq_true_eq] at ha ⊢)
    (try (split at ha <;> rename_i hb <;>
          (try first | (have hb1 := of_decide_eq_true hb)
                     | (have hb1 : ¬ _ := fun h' => hb (decide_eq_true h'))))) <;>
    (try simp only [agr, zFull, cpyWin, zLoop, zPw, zP1, zP2, zP3, upd_apply, String.reduceEq, $hp:ident,
                    Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true,
                    false_and, and_false, or_false, false_or, or_true, true_or, ne_eq, not_false_eq_true,
                    not_true_eq_false, and_self, or_self, false_implies, implies_true] at ha ⊢)))

set_option hygiene false in
/-- The stepped CPU is in no scan or copy. -/
macro "agr_none " hp:ident : tactic =>
  `(tactic| (intro pw j ha; agr_open $hp <;> first | exact ha.elim | contradiction | (simp_all; done) | omega))

set_option hygiene false in
/-- The stepped CPU's scan or copy has gone no further. -/
macro "agr_mono " hp:ident : tactic =>
  `(tactic| (intro pw j hP hj ha; agr_open $hp <;>
             first | exact ha.elim | contradiction | exact ha | exact ⟨ha, trivial⟩ | omega | (simp_all; done)
                   | (rcases hP with e | e | e <;> simp_all <;> omega)))

/-- The same, where the step's own lemma keeps the storage's name. -/
macro "agr_keep " hp:ident : tactic => `(tactic| agr_mono $hp)

set_option hygiene false in
/-- A store to the storage in hand: the scan or the copy has gone no
further but for the word stored. -/
macro "agr_step " hp:ident : tactic =>
  `(tactic| (intro pw j hP hj ha; agr_open $hp <;>
             first | exact ha.elim | contradiction | exact Or.inl ha | omega | (simp_all; done)
                   | (rcases hP with e | e | e <;> simp_all <;> omega)))

/-- Past the program's end neither steps. -/
theorem vstep_none {gp : Store} {s : Sys n} (h2 : Inv2 s) (r : RG gp s) {k : Fin n} {v : Nat}
    (hA : progA[(s.cpu k).pc]? = none) (hP : progP[(s.cpu k).pc]? = none) :
    Inv2 (step progA s k v) ∧ Rel (step progP (withG s gp) k v) (step progA s k v) := by
  have e1 : step progA s k v = s := by simp only [step, hA]
  have e2 : step progP (withG s gp) k v = withG s gp := by
    have : progP[((withG s gp).cpu k).pc]? = none := hP
    simp only [step, this]
  rw [e1, e2]
  exact ⟨h2, rfl, rfl, r⟩

end Files.Fdg
