-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_inv

/-!
# vm/cow_lem.lean

The lemmas the step theorem of vm/cow.lean's invariant stands on
(vm/cow_inv.lean): a CPU's clauses carried across another CPU's write
(`CpuOK.frame`, the words it reads untouched; `CpuOK.write`, a frame's
two words grown where its clauses do not pin them), who may write a
frame's counts (`Sens`, `Inv.sens_ref`), that two CPUs in sections of
one space's lock are one, and the step of one CPU (`Inv.step'`).
`CpuOK.frame` and `CpuOK.write` are written from the structure's
fields by vm/cow_lem_gen.py.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- CPU `c` has an entry: it is between the address computed and the
last use of it, in a section of its space's lock. -/
def inE (c : Cpu) : Prop :=
  (27 ≤ c.pc ∧ c.pc ≤ 30) ∨ (56 ≤ c.pc ∧ c.pc ≤ 69) ∨ (97 ≤ c.pc ∧ c.pc ≤ 100) ∨ (127 ≤ c.pc ∧ c.pc ≤ 152) ∨
  (178 ≤ c.pc ∧ c.pc ≤ 184)

/-- A range of the entry clauses is inside `inE`. -/
macro "in_entry" : tactic => `(tactic| (unfold inE; omega))

theorem inE.holds {c : Cpu} (h : inE c) : holdsL c := by unfold inE at h; unfold holdsL; omega

/-! ## Who pins a frame's counts -/

/-- CPU `c`'s clauses pin the two words of frame `x`: it is the
frame's last dropper or about to free it, has read itself its sole
holder, or holds it fresh from the allocator. -/
def Sens (c : Cpu) (x : Nat) : Prop :=
  (c.l "f" = x ∧ (((c.pc = 38 ∨ c.pc = 76 ∨ c.pc = 108 ∨ c.pc = 162 ∨ c.pc = 190) ∧ c.l "s" = c.l "d") ∨
                  c.pc = 39 ∨ c.pc = 77 ∨ c.pc = 109 ∨ c.pc = 163 ∨ c.pc = 191 ∨
                  c.pc = 40 ∨ c.pc = 78 ∨ c.pc = 110 ∨ c.pc = 164 ∨ c.pc = 192 ∨
                  (c.pc = 134 ∧ c.l "s" = c.l "d") ∨ c.pc = 135 ∨ c.pc = 136)) ∨
  (c.l "n" = x ∧ c.l "n" ≠ 0 ∧ (((c.pc = 11 ∨ c.pc = 141) ∧ c.l "al" = 0) ∨ c.pc = 12 ∨ (14 ≤ c.pc ∧ c.pc ≤ 30) ∨
                  c.pc = 142 ∨ (144 ≤ c.pc ∧ c.pc ≤ 152)))

-- generated: vm/cow_lem_gen.py
/-- A CPU's clauses survive a change of memory that leaves alone its
`current`, its lock's word while it is in a section, its entry while
it has one, and the two words of the frames its `n` and `f` name. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" (c.l "S") = g "owner" (c.l "S"))
    (hpte : inE c → g' "pte" (c.l "e") = g "pte" (c.l "e"))
    (hprm : inE c → g' "prm" (c.l "e") = g "prm" (c.l "e"))
    (hsn : g' "shared" (c.l "n") = g "shared" (c.l "n"))
    (hdn : g' "dropped" (c.l "n") = g "dropped" (c.l "n"))
    (hsf : g' "shared" (c.l "f") = g "shared" (c.l "f"))
    (hdf : g' "dropped" (c.l "f") = g "dropped" (c.l "f")) : CpuOK g' c where
  pcMax := h.pcMax
  cur := fun a0 => by
    simp only [hcur]; exact h.cur a0
  sR0 := h.sR0
  sR := h.sR
  vaR := h.vaR
  lS := h.lS
  me := h.me
  self := h.self
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  eE := h.eE
  nNe := h.nNe
  mpX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.mpX a0
  empty := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.empty a0
  mapProt := h.mapProt
  kR := h.kR
  bxPrm := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.bxPrm a0
  nGone := h.nGone
  fGone := h.fGone
  nFresh := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.nFresh a0
  shF := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shF a0
  shX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shX a0
  shXn := h.shXn
  shProt := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shProt a0
  shW := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shW a0
  shCow := h.shCow
  shWord := h.shWord
  shDone := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shDone a0
  shCode := h.shCode
  g0 := h.g0
  cwX0 := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwX0 a0
  cwX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwX a0
  cwP := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwP a0
  cwCow := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwCow a0
  cwF := h.cwF
  so1 := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.so1 a0
  so2 := fun a0 a1 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.so2 a0 a1
  so3 := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.so3 a0
  cwW1 := h.cwW1
  cwWord := h.cwWord
  cwPrm := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwPrm a0
  gNe := h.gNe
  unX0 := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unX0 a0
  unX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unX a0
  unF := h.unF
  unE := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unE a0
  dropF := h.dropF
  win := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.win a0
  last := fun a0 a1 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.last a0 a1
  rest := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.rest a0
  fr := fun a0 => by
    simp only [hsn, hdn, hsf, hdf]; exact h.fr a0

/-- A CPU whose clauses do not pin frame `x`'s two words keeps its
clauses when those words grow and nothing else it reads changes. -/
theorem CpuOK.write {g g' : Store} {c : Cpu} (h : CpuOK g c) (x : Nat) (hns : ¬ Sens c x)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" (c.l "S") = g "owner" (c.l "S"))
    (hpte : inE c → g' "pte" (c.l "e") = g "pte" (c.l "e"))
    (hprm : inE c → g' "prm" (c.l "e") = g "prm" (c.l "e"))
    (hs : ∀ i, i ≠ x → g' "shared" i = g "shared" i) (hd : ∀ i, i ≠ x → g' "dropped" i = g "dropped" i)
    (hmono : g "dropped" x ≤ g' "dropped" x) : CpuOK g' c where
  pcMax := h.pcMax
  cur := fun a0 => by
    simp only [hcur]; exact h.cur a0
  sR0 := h.sR0
  sR := h.sR
  vaR := h.vaR
  lS := h.lS
  me := h.me
  self := h.self
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  eE := h.eE
  nNe := h.nNe
  mpX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.mpX a0
  empty := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.empty a0
  mapProt := h.mapProt
  kR := h.kR
  bxPrm := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.bxPrm a0
  nGone := h.nGone
  fGone := h.fGone
  nFresh := fun a0 => by
    by_cases e : c.l "n" = x
    · exact absurd (Or.inr ⟨e, a0.2, a0.1⟩) hns
    · rw [hs _ e, hd _ e]; exact h.nFresh a0
  shF := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shF a0
  shX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shX a0
  shXn := h.shXn
  shProt := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shProt a0
  shW := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shW a0
  shCow := h.shCow
  shWord := h.shWord
  shDone := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.shDone a0
  shCode := h.shCode
  g0 := h.g0
  cwX0 := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwX0 a0
  cwX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwX a0
  cwP := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwP a0
  cwCow := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwCow a0
  cwF := h.cwF
  so1 := fun a0 => by
    have := h.so1 a0
    by_cases e : c.l "f" = x
    · rw [e] at this ⊢; omega
    · rw [hd _ e]; exact this
  so2 := fun a0 a1 => by
    by_cases e : c.l "f" = x
    · exact absurd (Or.inl ⟨e, by simp [a0, a1]⟩) hns
    · rw [hs _ e, hd _ e]; exact h.so2 a0 a1
  so3 := fun a0 => by
    by_cases e : c.l "f" = x
    · exact absurd (Or.inl ⟨e, by omega⟩) hns
    · rw [hs _ e, hd _ e]; exact h.so3 a0
  cwW1 := h.cwW1
  cwWord := h.cwWord
  cwPrm := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.cwPrm a0
  gNe := h.gNe
  unX0 := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unX0 a0
  unX := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unX a0
  unF := h.unF
  unE := fun a0 => by
    have hh : inE c := by in_entry
    simp only [hpte hh, hprm hh]; exact h.unE a0
  dropF := h.dropF
  win := fun a0 => by
    have := h.win a0
    by_cases e : c.l "f" = x
    · rw [e] at this ⊢; omega
    · rw [hd _ e]; exact this
  last := fun a0 a1 => by
    by_cases e : c.l "f" = x
    · exact absurd (Or.inl ⟨e, Or.inl ⟨a0, a1⟩⟩) hns
    · rw [hs _ e, hd _ e]; exact h.last a0 a1
  rest := fun a0 => by
    by_cases e : c.l "f" = x
    · exact absurd (Or.inl ⟨e, by omega⟩) hns
    · rw [hs _ e, hd _ e]; exact h.rest a0
  fr := fun a0 => by
    by_cases e : c.l "f" = x
    · exact absurd (Or.inl ⟨e, by omega⟩) hns
    · rw [hs _ e, hd _ e]; exact h.fr a0
-- end generated

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two CPUs in sections of one space's lock are one CPU. -/
theorem Inv.lock_excl (h : Inv s) {c k : Fin n} (hc : holdsL (s.cpu c)) (hk : holdsL (s.cpu k))
    (hS : (s.cpu c).l "S" = (s.cpu k).l "S") : c = k := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu k).holds hk
  rw [hS] at h1
  refine Classical.byContradiction fun hne => h.id_ne hne (by omega)

/-- An entry a CPU has is one of the test's. -/
theorem Inv.entry_lt (h : Inv s) {c : Fin n} (hc : inE (s.cpu c)) : (s.cpu c).l "e" < NE := by
  have a1 := (h.cpu c).eE hc
  have a2 := (h.cpu c).sR (by unfold inE at hc; omega)
  have a3 := (h.cpu c).vaR (by unfold inE at hc; omega)
  unfold NE; omega

/-- Two CPUs that have one entry are one CPU: the entry names its
space, and the space's lock is held. -/
theorem Inv.entry_excl (h : Inv s) {c k : Fin n} (hc : inE (s.cpu c)) (hk : inE (s.cpu k))
    (he : (s.cpu c).l "e" = (s.cpu k).l "e") : c = k := by
  have a1 := (h.cpu c).eE hc
  have a2 := (h.cpu k).eE hk
  have b1 := (h.cpu c).vaR (by unfold inE at hc; omega)
  have b2 := (h.cpu k).vaR (by unfold inE at hk; omega)
  exact h.lock_excl hc.holds hk.holds (by omega)

/-- What a CPU whose clauses pin a frame's words contributes: a
reference in hand; or an entry of its own, in a section, that names
the frame, the two words equal; or the latest drop, the words one
apart. -/
theorem Inv.sens_ref (h : Inv s) (c : Fin n) (x : Nat) (hs : Sens (s.cpu c) x) :
    (1 ≤ H x (s.cpu c) ∧ s.g "shared" x = s.g "dropped" x) ∨
    (inE (s.cpu c) ∧ s.g "pte" ((s.cpu c).l "e") = x ∧ (s.cpu c).l "e" < NE ∧ s.g "shared" x = s.g "dropped" x) ∨
    (T s.g (s.cpu c) ∧ (s.cpu c).l "f" = x ∧ s.g "dropped" x = s.g "shared" x + 1) := by
  have hc := h.cpu c
  rcases hs with ⟨hf, hp⟩ | ⟨hn, hn0, hp⟩
  · rcases hp with ⟨hp, hsd⟩ | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | ⟨hp, hsd⟩ | hp | hp
    · have := hc.last hp hsd; rw [hf] at this
      exact Or.inr (Or.inr ⟨⟨by unfold inWin; omega, by rw [hf]; omega⟩, hf, by omega⟩)
    all_goals first
      | (have := hc.rest (by omega); rw [hf] at this
         exact Or.inr (Or.inr ⟨⟨by unfold inWin; omega, by rw [hf]; omega⟩, hf, by omega⟩))
      | (have := hc.fr (by omega); rw [hf] at this
         exact Or.inl ⟨by simp [H, hp, hf], this⟩)
      | skip
    · have h2 := hc.so2 hp hsd; rw [hf] at h2
      have h3 := hc.cwX (by omega); have h4 := hc.cwF (by omega); have h5 := hc.eE (by omega)
      have h6 := hc.sR (by omega); have h7 := hc.vaR (by omega)
      exact Or.inr (Or.inl ⟨by in_entry, by rw [h3.1, ← h4.1, hf], by unfold NE; omega, by omega⟩)
    · have h2 := hc.so3 (Or.inl hp); rw [hf] at h2
      have h3 := hc.cwX (by omega); have h4 := hc.cwF (by omega); have h5 := hc.eE (by omega)
      have h6 := hc.sR (by omega); have h7 := hc.vaR (by omega)
      exact Or.inr (Or.inl ⟨by in_entry, by rw [h3.1, ← h4.1, hf], by unfold NE; omega, h2⟩)
    · have h2 := hc.so3 (Or.inr hp); rw [hf] at h2
      have h3 := hc.cwX (by omega); have h4 := hc.cwF (by omega); have h5 := hc.eE (by omega)
      have h6 := hc.sR (by omega); have h7 := hc.vaR (by omega)
      exact Or.inr (Or.inl ⟨by in_entry, by rw [h3.1, ← h4.1, hf], by unfold NE; omega, h2⟩)
  · have h2 := hc.nFresh ⟨hp, hn0⟩; rw [hn] at h2
    refine Or.inl ⟨?_, h2⟩
    have : (((s.cpu c).pc = 11 ∨ (s.cpu c).pc = 141) ∧ (s.cpu c).l "al" = 0) ∨ (s.cpu c).pc = 12 ∨
        (14 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 30) ∨ (33 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 35) ∨
        (86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 100) ∨ (103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 105) ∨ (s.cpu c).pc = 142 ∨
        (144 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 152) := by
      rcases hp with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      all_goals omega
    simp only [H, hn, this, and_self, ite_true]; omega

/-- While a CPU holds a reference in hand, no other CPU's clauses pin
the frame's words. -/
theorem Inv.noSens_hold (h : Inv s) {c k : Fin n} (hck : c ≠ k) (x : Nat) (hx : x ≠ 0)
    (hH : 1 ≤ H x (s.cpu k)) : ¬ Sens (s.cpu c) x := by
  intro hs
  have h1 := h.cnt x hx
  have h3 := h.liveB x
  have h5 := cpuSum_ge2 s.cpu (H x) hck
  have h6 := cpuSum_ge s.cpu (H x) k
  rcases h.sens_ref c x hs with ⟨a, b⟩ | ⟨_, b, b2, d⟩ | ⟨_, _, d⟩
  · omega
  · have := countBelow_pos s.g "pte" x NE _ b2 b; omega
  · omega

/-- Nor while a CPU has an entry that names the frame. -/
theorem Inv.noSens_entry (h : Inv s) {c k : Fin n} (hck : c ≠ k) (x : Nat) (hx : x ≠ 0)
    (hk : inE (s.cpu k)) (he : s.g "pte" ((s.cpu k).l "e") = x) : ¬ Sens (s.cpu c) x := by
  intro hs
  have h1 := h.cnt x hx
  have h3 := h.liveB x
  have hlt := h.entry_lt hk
  have h4 := countBelow_pos s.g "pte" x NE _ hlt he
  have h6 := cpuSum_ge s.cpu (H x) c
  rcases h.sens_ref c x hs with ⟨a, b⟩ | ⟨a, b, b2, d⟩ | ⟨_, _, d⟩
  · omega
  · by_cases ee : (s.cpu c).l "e" = (s.cpu k).l "e"
    · exact hck (h.entry_excl a hk ee)
    · rcases Nat.lt_or_gt_of_ne ee with lt | gt
      · have := countBelow_two s.g "pte" x NE _ _ lt hlt b he; omega
      · have := countBelow_two s.g "pte" x NE _ _ gt b2 he b; omega
  · omega

/-- Nor while a CPU is the frame's last dropper, about to make the
words equal again. -/
theorem Inv.noSens_rest (h : Inv s) {c k : Fin n} (hck : c ≠ k) (x : Nat)
    (hp : (s.cpu k).pc = 39 ∨ (s.cpu k).pc = 77 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 163 ∨ (s.cpu k).pc = 191)
    (hfk : (s.cpu k).l "f" = x) : ¬ Sens (s.cpu c) x := by
  intro hs
  have hr := (h.cpu k).rest hp; rw [hfk] at hr
  have hTk : T s.g (s.cpu k) := ⟨by unfold inWin; omega, by rw [hfk]; omega⟩
  rcases h.sens_ref c x hs with ⟨_, b⟩ | ⟨_, _, _, d⟩ | ⟨a, b, _⟩
  · omega
  · omega
  · exact h.recent c k hck a hTk (b.trans hfk.symm)

/-! ## One CPU's step -/

/-- One CPU changing: the sum moves by what it holds. -/
theorem cpuSum_step {n : Nat} (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) (f : Cpu → Nat) :
    cpuSum (upd cpu k c') f + f (cpu k) = cpuSum cpu f + f c' := by
  have := cpuSum_upd cpu k c' f
  omega

/-- A step of CPU `k`, in general. -/
theorem Inv.step' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hcpu : CpuOK g' c')
    (hcnt : ∀ x, x ≠ 0 →
      g' "shared" x + g' "live" x + s.g "dropped" x + countBelow s.g "pte" x NE + H x (s.cpu k) + B s.g x =
      s.g "shared" x + s.g "live" x + g' "dropped" x + countBelow g' "pte" x NE + H x c' + B g' x)
    (hfree : ∀ x, x ≠ 0 → g' "live" x = 0 → g' "shared" x = g' "dropped" x)
    (hlive : ∀ x, g' "live" x ≤ 1)
    (hTo : ∀ c, c ≠ k → T g' (s.cpu c) → T s.g (s.cpu c))
    (hTk : T g' c' → (T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f") ∨
                     (∀ c, c ≠ k → T g' (s.cpu c) → (s.cpu c).l "f" ≠ c'.l "f"))
    (hws : ∀ e, e < NE → g' "pte" e ≠ 0 → g' "prm" e = 1 →
      g' "shared" (g' "pte" e) = g' "dropped" (g' "pte" e))
    (hprm : ∀ e, Code3 (g' "prm" e))
    (hent : ∀ e, NE ≤ e → g' "pte" e = 0) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine { ids := ?_, cpu := ?_, cnt := ?_, free := hfree, liveB := hlive, recent := ?_, wsingle := hws,
           prmC := hprm, entB := hent }
  · intro c
    show (upd s.cpu k c' c).id = c.val
    by_cases hck : c = k
    · subst hck; rw [upd_same, hid]; exact h.ids c
    · rw [upd_ne _ _ _ _ hck]; exact h.ids c
  · intro c
    show CpuOK g' (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ hck]; exact hoth c hck
  · intro x hx
    show g' "shared" x + g' "live" x =
      g' "dropped" x + countBelow g' "pte" x NE + cpuSum (upd s.cpu k c') (H x) + B g' x
    have h1 := h.cnt x hx
    have h2 := cpuSum_step s.cpu k c' (H x)
    have h3 := hcnt x hx
    omega
  · intro c c2 hne
    show T g' (upd s.cpu k c' c) → T g' (upd s.cpu k c' c2) → (upd s.cpu k c' c).l "f" ≠ (upd s.cpu k c' c2).l "f"
    by_cases hck : c = k
    · subst hck
      have hc2 : c2 ≠ c := fun e => hne e.symm
      rw [upd_same, upd_ne _ _ _ _ hc2]
      intro t1 t2
      rcases hTk t1 with ⟨t0, hf⟩ | hall
      · rw [hf]; exact h.recent c c2 hne t0 (hTo c2 hc2 t2)
      · exact fun e => hall c2 hc2 t2 e.symm
    · rw [upd_ne _ _ _ _ hck]
      by_cases hc2 : c2 = k
      · subst hc2
        rw [upd_same]
        intro t1 t2
        rcases hTk t2 with ⟨t0, hf⟩ | hall
        · rw [hf]; exact h.recent c c2 hne (hTo c hck t1) t0
        · exact hall c hck t1
      · rw [upd_ne _ _ _ _ hc2]
        exact fun t1 t2 => h.recent c c2 hne (hTo c hck t1) (hTo c2 hc2 t2)

/-- A step that writes none of a frame's two words and no entry: a
local step, or one on the lock's word, `current`, `live` or a box. -/
theorem Inv.step_keep (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hsh : ∀ i, g' "shared" i = s.g "shared" i) (hdr : ∀ i, g' "dropped" i = s.g "dropped" i)
    (hpt : ∀ i, g' "pte" i = s.g "pte" i) (hpr : ∀ i, g' "prm" i = s.g "prm" i)
    (hcur : ∀ c, c ≠ k → g' "current" (s.cpu c).id = s.g "current" (s.cpu c).id)
    (hown : ∀ c, c ≠ k → holdsL (s.cpu c) → g' "owner" ((s.cpu c).l "S") = s.g "owner" ((s.cpu c).l "S"))
    (hcpu : CpuOK g' c')
    (hcnt : ∀ x, x ≠ 0 → g' "live" x + H x (s.cpu k) + B s.g x = s.g "live" x + H x c' + B g' x)
    (hfree : ∀ x, x ≠ 0 → g' "live" x = 0 → s.g "shared" x = s.g "dropped" x)
    (hlive : ∀ x, g' "live" x ≤ 1)
    (hTk : T g' c' → T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.step' k c' g' hid
    (fun c hck => (h.cpu c).frame (hcur c hck) (hown c hck) (fun _ => hpt _) (fun _ => hpr _) (hsh _) (hdr _) (hsh _) (hdr _))
    hcpu (fun x hx => ?_) (fun x hx hl => by rw [hsh, hdr]; exact hfree x hx hl) hlive
    (fun c _ t => ⟨t.1, by have := t.2; rw [hdr] at this; exact this⟩) (fun t => Or.inl (hTk t))
    (fun e he h1 h2 => ?_) (fun e => by rw [hpr]; exact h.prmC e) (fun e he => by rw [hpt]; exact h.entB e he)
  · have := hcnt x hx
    rw [hsh, hdr, countBelow_congr NE (fun j _ => hpt j)]; omega
  · rw [hpt] at h1 ⊢; rw [hpr] at h2; rw [hsh, hdr]; exact h.wsingle e he h1 h2

/-- A store to the entry the CPU has. -/
theorem Inv.step_pte (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hE : inE (s.cpu k))
    (hcpu : CpuOK (s.g.set "pte" ((s.cpu k).l "e") u) c')
    (hcnt : ∀ x, x ≠ 0 → (if s.g "pte" ((s.cpu k).l "e") = x then 1 else 0) + H x (s.cpu k) =
      (if u = x then 1 else 0) + H x c')
    (hTk : T s.g c' → T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f")
    (hws : u ≠ 0 → s.g "prm" ((s.cpu k).l "e") = 1 → s.g "shared" u = s.g "dropped" u) :
    Inv { g := s.g.set "pte" ((s.cpu k).l "e") u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hlt := h.entry_lt hE
  refine h.step' k c' _ hid
    (fun c hck => (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun hc => by
        have : (s.cpu c).l "e" ≠ (s.cpu k).l "e" := fun e => hck (h.entry_excl hc hE e)
        simp [Store.set_def, this])
      (fun _ => by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]))
    hcpu (fun x hx => ?_) (fun x hx hl => by simpa [Store.set_def] using h.free x hx (by simpa [Store.set_def] using hl))
    (fun x => by simpa [Store.set_def] using h.liveB x)
    (fun c _ t => by simpa [T, Store.set_def] using t)
    (fun t => Or.inl (hTk (by simpa [T, Store.set_def] using t)))
    (fun e he h1 h2 => ?_) (fun e => by simpa [Store.set_def] using h.prmC e) (fun e he => ?_)
  · have h1 := hcnt x hx
    have h2 := countBelow_set s.g "pte" x ((s.cpu k).l "e") u NE hlt
    have e1 : B (s.g.set "pte" ((s.cpu k).l "e") u) x = B s.g x := by simp [B, Store.set_def]
    rw [e1]
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    omega
  · by_cases ee : e = (s.cpu k).l "e"
    · subst ee
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false] at h1 h2 ⊢
      exact hws h1 h2
    · simp only [Store.set_def, ee, and_false, ite_false, String.reduceEq, false_and] at h1 h2 ⊢
      exact h.wsingle e he h1 h2
  · have : e ≠ (s.cpu k).l "e" := by omega
    simp only [Store.set_def, this, and_false, ite_false]; exact h.entB e he

/-- A store to the permission of the entry the CPU has. -/
theorem Inv.step_prm (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hE : inE (s.cpu k))
    (hcpu : CpuOK (s.g.set "prm" ((s.cpu k).l "e") u) c')
    (hcnt : ∀ x, x ≠ 0 → H x (s.cpu k) = H x c')
    (hTk : T s.g c' → T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f")
    (hws : s.g "pte" ((s.cpu k).l "e") ≠ 0 → u = 1 →
      s.g "shared" (s.g "pte" ((s.cpu k).l "e")) = s.g "dropped" (s.g "pte" ((s.cpu k).l "e")))
    (hu : Code3 u) :
    Inv { g := s.g.set "prm" ((s.cpu k).l "e") u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.step' k c' _ hid
    (fun c hck => (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hc => by
        have : (s.cpu c).l "e" ≠ (s.cpu k).l "e" := fun e => hck (h.entry_excl hc hE e)
        simp [Store.set_def, this])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def]))
    hcpu (fun x hx => ?_) (fun x hx hl => by simpa [Store.set_def] using h.free x hx (by simpa [Store.set_def] using hl))
    (fun x => by simpa [Store.set_def] using h.liveB x)
    (fun c _ t => by simpa [T, Store.set_def] using t)
    (fun t => Or.inl (hTk (by simpa [T, Store.set_def] using t)))
    (fun e he h1 h2 => ?_) (fun e => ?_) (fun e he => by simpa [Store.set_def] using h.entB e he)
  · have h1 := hcnt x hx
    have e1 : B (s.g.set "prm" ((s.cpu k).l "e") u) x = B s.g x := by simp [B, Store.set_def]
    have e2 := countBelow_set_other s.g "pte" "prm" (by decide) x ((s.cpu k).l "e") u NE
    rw [e1, e2]
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    omega
  · by_cases ee : e = (s.cpu k).l "e"
    · subst ee
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false] at h1 h2 ⊢
      exact hws h1 h2
    · simp only [Store.set_def, ee, and_false, ite_false, String.reduceEq, false_and] at h1 h2 ⊢
      exact h.wsingle e he h1 h2
  · simp only [Store.set_def]
    split
    · exact hu
    · exact h.prmC e

/-- A step that grows one of the two words of frame `x`, which no
other CPU's clauses pin and no entry maps writable. -/
theorem Inv.step_cnt (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hns : ∀ c, c ≠ k → ¬ Sens (s.cpu c) x)
    (hs : ∀ i, i ≠ x → g' "shared" i = s.g "shared" i) (hd : ∀ i, i ≠ x → g' "dropped" i = s.g "dropped" i)
    (hmono : s.g "dropped" x ≤ g' "dropped" x)
    (hrest : ∀ w, w ≠ "shared" → w ≠ "dropped" → ∀ i, g' w i = s.g w i)
    (hcpu : CpuOK g' c')
    (hcntx : g' "shared" x + s.g "dropped" x + H x (s.cpu k) = s.g "shared" x + g' "dropped" x + H x c')
    (hcnto : ∀ y, y ≠ x → H y (s.cpu k) = H y c')
    (hfreex : s.g "live" x = 0 → g' "shared" x = g' "dropped" x)
    (hTo : ∀ c, c ≠ k → T g' (s.cpu c) → T s.g (s.cpu c))
    (hTk : T g' c' → (T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f") ∨
                     (∀ c, c ≠ k → T g' (s.cpu c) → (s.cpu c).l "f" ≠ c'.l "f"))
    (hwx : ∀ e, e < NE → s.g "pte" e = x → s.g "pte" e ≠ 0 → s.g "prm" e ≠ 1) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hpt : ∀ i, g' "pte" i = s.g "pte" i := hrest "pte" (by decide) (by decide)
  have hpr : ∀ i, g' "prm" i = s.g "prm" i := hrest "prm" (by decide) (by decide)
  have hlv : ∀ i, g' "live" i = s.g "live" i := hrest "live" (by decide) (by decide)
  have hbx : ∀ i, g' "box" i = s.g "box" i := hrest "box" (by decide) (by decide)
  refine h.step' k c' g' hid
    (fun c hck => (h.cpu c).write x (hns c hck) (hrest _ (by decide) (by decide) _)
      (fun _ => hrest _ (by decide) (by decide) _) (fun _ => hpt _) (fun _ => hpr _) hs hd hmono)
    hcpu (fun y hy => ?_) (fun y hy hl => ?_) (fun y => by rw [hlv]; exact h.liveB y) hTo hTk
    (fun e he h1 h2 => ?_) (fun e => by rw [hpr]; exact h.prmC e) (fun e he => by rw [hpt]; exact h.entB e he)
  · have eB : B g' y = B s.g y := by simp [B, hbx]
    rw [eB, hlv, countBelow_congr NE (fun j _ => hpt j)]
    by_cases e : y = x
    · subst e; omega
    · rw [hs _ e, hd _ e]; have := hcnto y e; omega
  · rw [hlv] at hl
    by_cases e : y = x
    · subst e; exact hfreex hl
    · rw [hs _ e, hd _ e]; exact h.free y hy hl
  · rw [hpt] at h1 ⊢; rw [hpr] at h2
    by_cases e' : s.g "pte" e = x
    · exact absurd h2 (hwx e he e' h1)
    · rw [hs _ e', hd _ e']; exact h.wsingle e he h1 h2

/-! ## The step theorem's tactics -/

/-- What a `choose` leaves in a local. -/
theorem choose_lt (v m : Nat) (hm : 0 < m) : (if v < m then v else 0) < m := by split <;> omega

set_option hygiene false in
/-- `k`'s clauses after its step: each from the instruction, or from
the clause it had (`hk`, taken apart here). -/
macro "cpu_close " hp:ident : tactic => `(tactic| (
  cases hk
  constructor <;> (try intro hq) <;> (try intro hq2) <;>
    simp only [$hp:ident, holdsL, inWin, upd_apply, Store.set_def, String.reduceEq, ↓reduceIte, ite_true, ite_false,
               true_and, and_true, false_and, and_false, false_or, or_false, true_or, or_true,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceMul, ne_eq, true_implies,
               false_implies, imp_self, forall_const, not_true_eq_false, not_false_eq_true,
               Nat.add_one_ne_zero, Nat.succ_ne_zero, reduceCtorEq] at * <;>
    first | omega | assumption | (exact choose_lt _ _ (by omega)) | (simp_all; done) | (refine ⟨?_, ?_⟩ <;> omega)))

set_option hygiene false in
/-- A step that writes no memory: `k`'s clauses, and that it is the
latest dropper only if it was; what it holds is closed where `simp`
sees it, and left to the caller otherwise. -/
macro "cw_fin " hp:ident : tactic => `(tactic| (
  refine h.step_keep k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) ?_ (fun x hx => ?_) (fun x hx hl => h.free x hx hl) h.liveB (fun t => ?_)
  · cpu_close $hp
  rotate_left
  · (first | (simp [T, inWin, $hp:ident, upd_apply] at t; done)
           | (simpa [T, inWin, $hp:ident, upd_apply] using t))
  try (simp [H, B, $hp:ident, upd_apply, Ne.symm hx]; done)))

set_option hygiene false in
macro "cw_local " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp progA_eq
  cw_fin $hp))

set_option hygiene false in
macro "cw_split " : tactic => `(tactic| (
  split <;> rename_i hc <;>
    (try simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt, not_and, Decidable.not_not] at hc)))

set_option hygiene false in
macro "cw_branch " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp progA_eq
  cw_split <;> cw_fin $hp <;> (try (simp [H, B, $hp:ident, upd_apply, hc, Ne.symm hx]; done))))

set_option hygiene false in
/-- A step that writes a word no clause of another CPU reads and no
array of the count's or the entries': the caller is left `k`'s
clauses, what it holds, and the two facts about `live`. -/
macro "cw_mem " hp:ident : tactic => `(tactic| (
  refine h.step_keep k _ _ rfl (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun c hck => by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => ?_)
    (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t)))

set_option hygiene false in
/-- The lock's compare-and-swap (the specification's acquire): taken,
no other CPU is in a section of this lock, since its word was 0. -/
macro "cw_acq " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp progA_eq
  by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
  · simp only [e, ite_true]
    refine h.step_keep k _ _ rfl (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun c hck => by simp [Store.set_def])
      (fun c hck hh => by
        have h1 := (h.cpu c).holds hh
        have : (s.cpu c).l "S" ≠ (s.cpu k).l "l" := fun ee => by rw [ee] at h1; omega
        simp [Store.set_def, this])
      ?_ (fun x hx => ?_) (fun x hx hl => h.free x hx (by simpa [Store.set_def] using hl))
      (fun x => by simpa [Store.set_def] using h.liveB x)
      (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t)
    · cpu_close $hp
    · simp [H, B, $hp:ident, upd_apply, Store.set_def, Ne.symm hx]
  · simp only [e, ite_false]
    cw_fin $hp))

set_option hygiene false in
/-- The lock's release: no other CPU is in a section of this lock. -/
macro "cw_rel " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hl := hk.lS (by omega)
  have hkh : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp $hp progA_eq
  refine h.step_keep k _ _ rfl (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun c hck => by simp [Store.set_def])
    (fun c hck hh => by
      have : (s.cpu c).l "S" ≠ (s.cpu k).l "l" := fun ee => hck (h.lock_excl hh hkh (by omega))
      simp [Store.set_def, this])
    ?_ (fun x hx => ?_) (fun x hx hl => h.free x hx (by simpa [Store.set_def] using hl))
    (fun x => by simpa [Store.set_def] using h.liveB x)
    (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t)
  · cpu_close $hp
  · simp [H, B, $hp:ident, upd_apply, Store.set_def, Ne.symm hx]))

set_option hygiene false in
/-- The allocator's compare-and-swap of `live`: a free frame's two
words are equal, so the frame comes fresh. -/
macro "cw_alloc " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfr := h.free ((s.cpu k).l "n")
  step_simp $hp progA_eq
  by_cases e : s.g "live" ((s.cpu k).l "n") = 0
  · simp only [e, ite_true]
    cw_mem $hp
    · cpu_close $hp
    · by_cases ex : x = (s.cpu k).l "n"
      · subst ex; simp [H, B, $hp:ident, upd_apply, Store.set_def, e]
      · simp [H, B, $hp:ident, upd_apply, Store.set_def, ex, Ne.symm ex]
    · by_cases ex : x = (s.cpu k).l "n"
      · subst ex; simp [Store.set_def] at hl
      · exact h.free x hx (by simpa [Store.set_def, ex] using hl)
    · have := h.liveB x
      simp only [Store.set_def]; split <;> omega
  · simp only [e, ite_false]
    cw_fin $hp
    simp [H, B, $hp:ident, upd_apply, e]))

set_option hygiene false in
/-- The drop's count: a holder's `fetchAdd` of `dropped[f]`. It
becomes the latest dropper of `f`. -/
macro "cw_drop " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.dropF (by omega)
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, $hp:ident]
  have hS := cpuSum_ge s.cpu (H ((s.cpu k).l "f")) k
  have hlv := h.ref_live _ hfn (by omega)
  have key : ∀ c, c ≠ k → T (s.g.set "dropped" ((s.cpu k).l "f") (s.g "dropped" ((s.cpu k).l "f") + 1)) (s.cpu c) →
      (s.cpu c).l "f" ≠ (s.cpu k).l "f" := by
    rintro c hck ⟨hpc, hd⟩ ef
    have hw := (h.cpu c).win
    have hr := (h.cpu c).rest
    simp only [Store.set_def, ef, and_self, ite_true] at hd
    rw [ef] at hw hr
    unfold inWin at hpc
    by_cases e9 : (s.cpu c).pc = 39 ∨ (s.cpu c).pc = 77 ∨ (s.cpu c).pc = 109 ∨ (s.cpu c).pc = 163 ∨ (s.cpu c).pc = 191
    · have := hr e9; omega
    · have := hw (by omega); omega
  step_simp $hp progA_eq
  refine h.step_cnt k _ _ ((s.cpu k).l "f") rfl (fun c hck => h.noSens_hold hck _ hfn hH)
    (fun i hi => by simp [Store.set_def]) (fun i hi => by simp [Store.set_def, hi]) (by simp [Store.set_def])
    (fun w h1 h2 i => by simp [Store.set_def, h2])
    ?_ ?_ (fun y hy => ?_) (fun hl => by omega)
    (fun c hck t => ?_) (fun t => Or.inr (fun c hck t' => ?_))
    (fun e he h1 h2 h3 => ?_)
  · cpu_close $hp
  · simp [H, $hp:ident, upd_apply, Store.set_def]; (try omega)
  · simp [H, $hp:ident, upd_apply, Ne.symm hy]
  · have hne := key c hck t
    exact ⟨t.1, by have := t.2; simpa [Store.set_def, hne] using this⟩
  · simpa [upd_apply] using key c hck t'
  · have := h.writable_single e h2 h3
    rw [h1] at this; omega))

set_option hygiene false in
/-- The drop's read of `shared`: equal to `d`, the dropper is the
last. -/
macro "cw_read " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.dropF (by unfold inWin; omega)
  have hw := hk.win (by omega)
  have hE := h.cnt _ hfn
  have hB := h.liveB ((s.cpu k).l "f")
  step_simp $hp progA_eq
  cw_fin $hp))

set_option hygiene false in
/-- The last dropper makes the two words equal again. -/
macro "cw_rest " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hr := hk.rest (by omega)
  step_simp $hp progA_eq
  refine h.step_cnt k _ _ ((s.cpu k).l "f") rfl (fun c hck => h.noSens_rest hck _ (by omega) rfl)
    (fun i hi => by simp [Store.set_def, hi]) (fun i hi => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun w h1 h2 i => by simp [Store.set_def, h1])
    ?_ ?_ (fun y hy => ?_) (fun hl => by simp [Store.set_def]; omega)
    (fun c hck t => by simpa [T, Store.set_def] using t)
    (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t)
    (fun e he h1 h2 h3 => ?_)
  · cpu_close $hp
  · simp [H, $hp:ident, upd_apply, Store.set_def]; (try omega)
  · simp [H, $hp:ident, upd_apply, Ne.symm hy]
  · have := h.wsingle e he h2 h3
    rw [h1] at this; omega))

set_option hygiene false in
/-- The free: the frame's last holder, its two words equal. -/
macro "cw_free " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.dropF (by omega)
  have hfr := hk.fr (by omega)
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, $hp:ident]
  have hS := cpuSum_ge s.cpu (H ((s.cpu k).l "f")) k
  have hlv := h.ref_live _ hfn (by omega)
  step_simp $hp progA_eq
  cw_mem $hp
  · cpu_close $hp
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [H, B, $hp:ident, upd_apply, Store.set_def]; omega
    · simp [H, B, $hp:ident, upd_apply, Store.set_def, ex, Ne.symm ex]
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; exact hfr
    · exact h.free x hx (by simpa [Store.set_def, ex] using hl)
  · have := h.liveB x
    simp only [Store.set_def]; split <;> omega))

set_option hygiene false in
/-- A store to the permission of the CPU's entry: the caller is left
the writable case and the code. -/
macro "cw_prm " hp:ident : tactic => `(tactic| (
  step_simp $hp progA_eq
  refine h.step_prm k _ _ rfl (by unfold inE; omega) ?_ (fun x hx => ?_)
    (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t) (fun h1 h2 => ?_) ?_
  · cpu_close $hp
  · simp [H, $hp:ident, upd_apply]))

set_option hygiene false in
/-- A store to the CPU's entry: the caller is left what it holds and
the writable case. -/
macro "cw_pte " hp:ident : tactic => `(tactic| (
  step_simp $hp progA_eq
  refine h.step_pte k _ _ rfl (by unfold inE; omega) ?_ (fun x hx => ?_)
    (fun t => by simp [T, inWin, $hp:ident, upd_apply] at t) (fun h1 h2 => ?_)
  · cpu_close $hp))

end VM.Cow
