-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.kva_region_count

/-!
# vm/kva_region_pool.lean

The region allocator's record pool is never found empty: the
pool-empty path of `kva_free` (pc 135, `kva_region_bad_pool`, a panic
in the C) is dead, over the program of vm/kva_region.lean, when the
runs out at once are at most KVA_EXTENTS and the boot CPU donates
every record before it frees the area.

Why it was needed. vm/kva_region_step.lean's `Stable` bounds the free
extents by the pool alone (they are records, and there are
KVA_EXTENTS). It has no clause that the extents and the held runs
are the whole area, so nothing there bounds the free extents by the
runs held, and with 256 records and a few hundred processes the C
reached the panic (PLAN.md, c20; user/t_region.c).

What is proved, for any number `n` of CPUs. A CPU of the model holds
at most one run at a time, so `n` is the most runs out at once: the
model's CPU stands for a place that can hold a run (a slot arena's
stretch, a run of the boot exercise), not for a processor. `BReach`
is the model's runs from `init n` in the boot's order (`BootOrder`:
the boot CPU takes its first run, the whole area, only when it has
donated all KVA_EXTENTS records, which is kva_region_init's order,
vm/kva_region_table.c).

* `pool_never_empty`: with `n <= KVA_EXTENTS`, no CPU of a `BReach`
  state is at pc 135. So every `BReach` state is one the C reaches
  (`BReach.creach`) and the count's theorems hold of it.
* `area_covered`: with no CPU inside a section's body, every address
  of the area is in a free extent or in a held run. With
  `runs_disjoint` and `extents_merged` that is conservation: the free
  extents and the outstanding runs are a partition of the area.
* `extents_le_runs`: there, the free extents are at most `n + 1`:
  each but the last is followed at once by a held run, and no two by
  the same one.

How. `Tight g V` adds to `Stable g V` what it lacks: the cover
(`CovG`) and that every donated record is on one of the two lists.
`PInv` sits over `Inv` as the count's `CInv` does: a CPU inside a
body, run alone, reaches its release with `Tight` and passes no
pc 135 on the way (`WpA NP`); with no CPU in a body, `Tight` holds
now; and the boot CPU's count of donated records is KVA_EXTENTS once
it has taken its first run (`BootOK`). The sections are run again
with the cover, each outcome closed by one lemma on the memory it
leaves (`tight_donate`, `tight_alloc_low`, `_head`, `_mid`,
`tight_free_both`, `_below`, `_above`, `_head`, `_mid`). The one
outcome that does not keep the cover is the free that finds the pool
empty, and it does not happen: at that free's entry the run touches
neither neighbour, so the extents with the run among them are still
sorted with none adjacent (`AbsOK.insert`) and still cover the area
with one holder fewer, hence are at most `n` (`ext_lt`); the pool
being empty, every record is a free extent, KVA_EXTENTS of them; so
KVA_EXTENTS + 1 <= n. The count (`followers`): in a sorted list of
free extents with none adjacent, the address just past an extent
that is not the last is in the area and in no free extent, so it is
in a held run, which begins there since it meets no extent; two
extents end at different addresses and a CPU holds one run.

A step outside the bodies changes no view (`outside_view`): by the
program's text for all but seven instructions (`viewTable`, by
`decide +kernel`), by the CPU's facts at those.

Assumptions beyond the model: those of vm/kva_region.lean; the
semantics is sequentially consistent. That the kernel's runs are at
most KVA_EXTENTS is not a theorem of this module: it is the callers'
count (vm/INVARIANTS.md, "The runs out at once"; vm/kva_region.h,
KVA_RUNS_MAX), trusted C read: since PLAN.md's v6b the two slot
arenas' stretches and the boot's eight, KVA_EXTENTS = 11. The proofs
read the number only where the pool's size is stated (the boot's
donation count, `n <= KVA_EXTENTS`, the list's length); none
evaluates over it, so they are the same text at 11 as at 2098.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- omega over a page's 4096 bytes runs deeper than the default
set_option maxRecDepth 20000

namespace VM.KvaRegion
open Model

variable {n : Nat}

/-! ## The cover -/

/-- Address `a` is in the run `r`. -/
abbrev InRun (a : Nat) (r : Nat × Nat) : Prop := r.1 ≤ a ∧ a < r.1 + r.2 * 4096

/-- Every address of the area is in an interval of `I` or in a held
run. -/
def Cov (I : List (Nat × Nat)) (V : Fin n → View) : Prop :=
  ∀ a, KBASE ≤ a → a < KEND →
    (∃ i, i ∈ I ∧ InRun a i) ∨ ∃ c r, (V c).hold = some r ∧ InRun a r

/-- The same of the records of `L` in memory. -/
def CovG (g : Store) (L : List Nat) (V : Fin n → View) : Prop :=
  ∀ a, KBASE ≤ a → a < KEND →
    (∃ e, e ∈ L ∧ g "base" e ≤ a ∧ a < g "base" e + g "np" e * 4096) ∨
    ∃ c r, (V c).hold = some r ∧ r.1 ≤ a ∧ a < r.1 + r.2 * 4096

theorem CovG.cov {g : Store} {L : List Nat} {V : Fin n → View} (h : CovG g L V) :
    Cov (imap g L) V := by
  intro a h1 h2
  rcases h a h1 h2 with ⟨e, he, hb⟩ | ⟨c, r, hr, hb⟩
  · exact Or.inl ⟨ivOf g e, List.mem_map.2 ⟨e, he, rfl⟩, hb⟩
  · exact Or.inr ⟨c, r, hr, hb⟩

/-- One CPU's view changes and the records with it: what was in an
extent or in that CPU's run is in an extent or in its run after. -/
theorem CovG.change {g g' : Store} {L L' : List Nat} {V : Fin n → View} (h : CovG g L V)
    (k : Fin n) (v : View)
    (hext : ∀ e, e ∈ L → ∀ a, g "base" e ≤ a → a < g "base" e + g "np" e * 4096 →
      (∃ e', e' ∈ L' ∧ g' "base" e' ≤ a ∧ a < g' "base" e' + g' "np" e' * 4096) ∨
      ∃ r, v.hold = some r ∧ r.1 ≤ a ∧ a < r.1 + r.2 * 4096)
    (hheld : ∀ r, (V k).hold = some r → ∀ a, r.1 ≤ a → a < r.1 + r.2 * 4096 →
      (∃ e', e' ∈ L' ∧ g' "base" e' ≤ a ∧ a < g' "base" e' + g' "np" e' * 4096) ∨
      ∃ r', v.hold = some r' ∧ r'.1 ≤ a ∧ a < r'.1 + r'.2 * 4096) :
    CovG g' L' (upd V k v) := by
  intro a h1 h2
  have hk : ∀ r, v.hold = some r → r.1 ≤ a ∧ a < r.1 + r.2 * 4096 →
      ∃ c r, (upd V k v c).hold = some r ∧ r.1 ≤ a ∧ a < r.1 + r.2 * 4096 :=
    fun r hr hb => ⟨k, r, by simpa using hr, hb⟩
  rcases h a h1 h2 with ⟨e, he, hb1, hb2⟩ | ⟨c, r, hr, hb1, hb2⟩
  · rcases hext e he a hb1 hb2 with hl | ⟨r, hr, hb⟩
    · exact Or.inl hl
    · exact Or.inr (hk r hr hb)
  · by_cases hc : c = k
    · subst hc
      rcases hheld r hr a hb1 hb2 with hl | ⟨r', hr', hb⟩
      · exact Or.inl hl
      · exact Or.inr (hk r' hr' hb)
    · exact Or.inr ⟨c, r, by simpa [upd_apply, hc] using hr, hb1, hb2⟩

/-! ## The count: free extents against holders -/

/-- A free interval that is not the last is followed at once by a held
run. -/
theorem follower {I : List (Nat × Nat)} {V : Fin n → View} (hA : AbsOK I V) (hC : Cov I V)
    {A B : List (Nat × Nat)} {i j : Nat × Nat} (hI : I = A ++ i :: j :: B) :
    ∃ c r, (V c).hold = some r ∧ r.1 = i.1 + i.2 * 4096 := by
  subst hI
  have hs := hA.ivs.sorted
  simp only [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨hiB, -⟩, hAi⟩ := hs
  have hoki := hA.ivs.ok i (by simp)
  have hokj := hA.ivs.ok j (by simp)
  have hij : Below i j := hiB j (by simp)
  simp only [RunOK] at hoki hokj
  simp only [Below] at hij
  rcases hC (i.1 + i.2 * 4096) (by omega) (by omega) with ⟨x, hx, hb1, hb2⟩ | ⟨c, r, hr, hb1, hb2⟩
  · exfalso
    rcases mem_mid.1 hx with hx | rfl | hx
    · have := hAi x hx i (by simp); simp only [Below] at this; omega
    · omega
    · have := hiB x hx; simp only [Below] at this; omega
  · have hd := (hA.held c r hr).2 i (by simp)
    simp only [Dj] at hd
    exact ⟨c, r, hr, by omega⟩

/-- The holders that follow the intervals of a tail of the list: one
for each interval but the last, no two the same. A holder is named by
its CPU's number and one. -/
theorem followers {I : List (Nat × Nat)} {V : Fin n → View} (hA : AbsOK I V) (hC : Cov I V) :
    ∀ (B A : List (Nat × Nat)), I = A ++ B →
      ∃ C : List Nat, C.Nodup ∧ B.length ≤ C.length + 1 ∧
        ∀ e, e ∈ C → ∃ c : Fin n, c.val + 1 = e ∧ ∃ r, (V c).hold = some r ∧
          ∃ i, i ∈ B ∧ r.1 = i.1 + i.2 * 4096
  | [], _, _ => ⟨[], List.nodup_nil, by simp, fun e he => by simp at he⟩
  | [_], _, _ => ⟨[], List.nodup_nil, by simp, fun e he => by simp at he⟩
  | i :: j :: B, A, hI => by
    obtain ⟨C, hnd, hlen, hC'⟩ := followers hA hC (j :: B) (A ++ [i]) (by simpa using hI)
    obtain ⟨c0, r0, hr0, he0⟩ := follower hA hC hI
    have hs := hA.ivs.sorted
    rw [hI] at hs
    simp only [List.pairwise_append, List.pairwise_cons] at hs
    obtain ⟨-, ⟨hiB, -⟩, -⟩ := hs
    refine ⟨(c0.val + 1) :: C, List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩,
      by simp only [List.length_cons] at hlen ⊢; omega, fun e he => ?_⟩
    · obtain ⟨c, hce, r, hr, x, hx, hrx⟩ := hC' _ hm
      have hcc : c = c0 := Fin.ext (by omega)
      subst hcc
      rw [hr0] at hr
      cases hr
      have hb := hiB x hx
      have hokx := hA.ivs.ok x
        (by rw [hI]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hx)))
      simp only [Below] at hb
      simp only [RunOK] at hokx
      omega
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨c0, rfl, r0, hr0, i, by simp, he0⟩
      · obtain ⟨c, hce, r, hr, x, hx, hrx⟩ := hC' e he
        exact ⟨c, hce, r, hr, x, List.mem_cons_of_mem _ hx, hrx⟩

/-- The free intervals are at most the CPUs and one. -/
theorem ext_le {I : List (Nat × Nat)} {V : Fin n → View} (hA : AbsOK I V) (hC : Cov I V) :
    I.length ≤ n + 1 := by
  obtain ⟨C, hnd, hlen, hC'⟩ := followers hA hC I [] rfl
  have := nodup_length_le n C hnd fun e he => by
    obtain ⟨c, hce, -⟩ := hC' e he
    have := c.2
    omega
  omega

/-- With a CPU that holds no run, the free intervals are at most the
CPUs. -/
theorem ext_lt {I : List (Nat × Nat)} {V : Fin n → View} (hA : AbsOK I V) (hC : Cov I V)
    {k : Fin n} (hk : (V k).hold = none) : I.length ≤ n := by
  obtain ⟨C, hnd, hlen, hC'⟩ := followers hA hC I [] rfl
  have hnk : k.val + 1 ∉ C := fun hm => by
    obtain ⟨c, hce, r, hr, -⟩ := hC' _ hm
    have hcc : c = k := Fin.ext (by omega)
    subst hcc
    rw [hk] at hr
    cases hr
  have hnd' : ((k.val + 1) :: C).Nodup := List.nodup_cons.2 ⟨hnk, hnd⟩
  have := nodup_length_le n _ hnd' fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · have := k.2; omega
    · obtain ⟨c, hce, -⟩ := hC' e he
      have := c.2
      omega
  simp only [List.length_cons] at this
  omega

/-! ## What `Stable` lacks -/

/-- The free extents and the held runs cover the area, and every
record a CPU has donated is on the free list or on the pool. -/
def Tight (g : Store) (V : Fin n → View) : Prop :=
  ∃ L P, Struct g L P ∧ CovG g L V ∧ ∀ c, (V c).dn ≤ L.length + P.length

/-- The lists are the ones any `Struct` names. -/
theorem Tight.on {g : Store} {V : Fin n → View} (h : Tight g V) {L P : List Nat}
    (hS : Struct g L P) : CovG g L V ∧ ∀ c, (V c).dn ≤ L.length + P.length := by
  obtain ⟨L', P', hS', hC, hD⟩ := h
  have hf : ∀ a b b', Nxt g a b → Nxt g a b' → b = b' := fun _ _ _ h1 h2 => Nxt_functional h1 h2
  have e1 : L' = L := Chain.unique hf hS'.chL hS.chL
  have e2 : P' = P := Chain.unique hf hS'.chP hS.chP
  subst e1 e2
  exact ⟨hC, hD⟩

theorem Tight.agree {g g2 : Store} {V : Fin n → View} (h : Tight g V) (ha : Agree g g2) :
    Tight g2 V := by
  obtain ⟨L, P, hS, hC, hD⟩ := h
  refine ⟨L, P, hS.congr (fun a => ha "next" a rfl) (ha "head" 0 rfl) (ha "pool" 0 rfl), ?_, hD⟩
  intro a h1 h2
  rcases hC a h1 h2 with ⟨e, he, hb⟩ | hr
  · exact Or.inl ⟨e, he, by rw [ha "base" e rfl, ha "np" e rfl]; exact hb⟩
  · exact Or.inr hr

/-- The donated records after one CPU's view changes. -/
theorem dn_change {V : Fin n → View} (k : Fin n) (v : View) {N N' : Nat}
    (hD : ∀ c, (V c).dn ≤ N) (hN : N ≤ N') (hv : v.dn ≤ N') : ∀ c, (upd V k v c).dn ≤ N' := by
  intro c
  by_cases hc : c = k
  · subst hc; simpa using hv
  · have := hD c
    simp only [upd_apply, hc, ite_false]
    omega

/-- Lengths of the lists an outcome names, then arithmetic. -/
macro "len_omega" : tactic =>
  `(tactic| (simp only [List.length_cons, List.length_append, List.length_nil] at *; omega))

/-! ## The cover after each outcome -/

/-- `kva_region_donate`: the lists' extents and every run as they
were, one record more. -/
theorem tight_donate {g : Store} {L P : List Nat} {V : Fin n → View} (k : Fin n)
    (hS : Struct g L P) (hC : CovG g L V) (hD : ∀ c, (V c).dn ≤ L.length + P.length)
    {e : Nat} (he0 : e ≠ 0) (heL : e ∉ L) (heP : e ∉ P) {pf : Nat} (hpf : pf = g "pool" 0)
    (hd : (V k).dn + 1 ≤ L.length + P.length + 1) :
    Tight ((g.set "next" e pf).set "pool" 0 e) (upd V k ⟨(V k).hold, (V k).dn + 1⟩) := by
  refine ⟨L, e :: P, hS.donate he0 heL heP hpf, ?_, ?_⟩
  · refine hC.change k _ (fun e' he' a h1 h2 => Or.inl ⟨e', he', ?_⟩)
      (fun r hr a h1 h2 => Or.inr ⟨r, hr, h1, h2⟩)
    simpa [Store.set_def] using And.intro h1 h2
  · exact dn_change k _ hD (by len_omega) (by show (V k).dn + 1 ≤ _; len_omega)

/-- `kva_alloc`, the extent is larger than the request. -/
theorem tight_alloc_low {g : Store} {A B P : List Nat} {hit m : Nat} {V : Fin n → View}
    (k : Fin n) (hS : Struct g (A ++ hit :: B) P) (hC : CovG g (A ++ hit :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ hit :: B).length + P.length) (hk : (V k).hold = none)
    (hlt : m < g "np" hit) (w : Nat) :
    Tight (((g.set "base" hit (g "base" hit + m * 4096)).set "np" hit (g "np" hit - m)).set
      "nfree" 0 w) (upd V k ⟨some (g "base" hit, m), (V k).dn⟩) := by
  refine ⟨A ++ hit :: B, P, ((hS.set_data "base" hit _ (Or.inl rfl)).set_data "np" hit _
    (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (Nat.le_refl _) (hD k)⟩
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr => by rw [hk] at hr; cases hr)
  by_cases hh : e = hit
  · subst hh
    by_cases ha : a < g "base" e + m * 4096
    · exact Or.inr ⟨_, rfl, h1, ha⟩
    · refine Or.inl ⟨e, he, ?_⟩
      simp [Store.set_def]
      omega
  · refine Or.inl ⟨e, he, ?_⟩
    simpa [Store.set_def, hh] using And.intro h1 h2

/-- `kva_alloc`, an exact fit at the head of the list. -/
theorem tight_alloc_head {g : Store} {B P : List Nat} {hit : Nat} {V : Fin n → View}
    (k : Fin n) (hS : Struct g (hit :: B) P) (hC : CovG g (hit :: B) V)
    (hD : ∀ c, (V c).dn ≤ (hit :: B).length + P.length) (hk : (V k).hold = none)
    {nxv pf : Nat} (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) (w : Nat) :
    Tight ((((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0 w)
      (upd V k ⟨some (g "base" hit, g "np" hit), (V k).dn⟩) := by
  refine ⟨B, hit :: P, (hS.unlink_head hnx hpf).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (by len_omega) (by show (V k).dn ≤ _; have := hD k; len_omega)⟩
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr => by rw [hk] at hr; cases hr)
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr ⟨_, rfl, h1, h2⟩
  · refine Or.inl ⟨e, he, ?_⟩
    simpa [Store.set_def] using And.intro h1 h2

/-- `kva_alloc`, an exact fit after `prev`. -/
theorem tight_alloc_mid {g : Store} {A B P : List Nat} {prev hit : Nat} {V : Fin n → View}
    (k : Fin n) (hS : Struct g (A ++ prev :: hit :: B) P)
    (hC : CovG g (A ++ prev :: hit :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ prev :: hit :: B).length + P.length) (hk : (V k).hold = none)
    {nxv pf : Nat} (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) (w : Nat) :
    Tight ((((g.set "next" prev nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0 w)
      (upd V k ⟨some (g "base" hit, g "np" hit), (V k).dn⟩) := by
  refine ⟨A ++ prev :: B, hit :: P,
    (hS.unlink_mid hnx hpf).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (by len_omega) (by show (V k).dn ≤ _; have := hD k; len_omega)⟩
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr => by rw [hk] at hr; cases hr)
  by_cases hh : e = hit
  · subst hh; exact Or.inr ⟨_, rfl, h1, h2⟩
  · refine Or.inl ⟨e, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at he ⊢
      rcases he with he | rfl | rfl | he
      · exact Or.inl he
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hh
      · exact Or.inr (Or.inr he)
    · simpa [Store.set_def] using And.intro h1 h2

/-- `kva_free`, the run touches the extent below and the one above. -/
theorem tight_free_both {g : Store} {A B P : List Nat} {prev nx va m : Nat}
    {V : Fin n → View} (k : Fin n) (hS : Struct g (A ++ prev :: nx :: B) P)
    (hC : CovG g (A ++ prev :: nx :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ prev :: nx :: B).length + P.length)
    (hk : (V k).hold = some (va, m)) (e1 : g "base" prev + g "np" prev * 4096 = va)
    (e2 : va + m * 4096 = g "base" nx) {nxn pf : Nat} (hnx : nxn = g "next" nx)
    (hpf : pf = g "pool" 0) (w : Nat) :
    Tight (((((g.set "np" prev (g "np" prev + m + g "np" nx)).set "next" prev nxn).set
      "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) := by
  have hS' : Struct (((((g.set "np" prev (g "np" prev + m + g "np" nx)).set "next" prev nxn).set
      "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) (A ++ prev :: B) (nx :: P) := by
    have h1 := hS.set_data "np" prev (g "np" prev + m + g "np" nx) (Or.inr (Or.inl rfl))
    exact (h1.unlink_mid (by simp [Store.set_def, hnx]) (by simp [Store.set_def, hpf])).set_data
      "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨A ++ prev :: B, nx :: P, hS', ?_,
    dn_change k _ hD (by len_omega) (by show (V k).dn ≤ _; have := hD k; len_omega)⟩
  have hin : prev ∈ A ++ prev :: B := by simp
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr a h1 h2 => ?_)
  · by_cases hp : e = prev
    · subst hp
      refine Or.inl ⟨e, hin, ?_⟩
      simp [Store.set_def]; omega
    · by_cases hx : e = nx
      · subst hx
        refine Or.inl ⟨prev, hin, ?_⟩
        simp [Store.set_def]; omega
      · refine Or.inl ⟨e, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons] at he ⊢
          rcases he with he | rfl | rfl | he
          · exact Or.inl he
          · exact absurd rfl hp
          · exact absurd rfl hx
          · exact Or.inr (Or.inr he)
        · simpa [Store.set_def, hp] using And.intro h1 h2
  · rw [hk] at hr
    cases hr
    refine Or.inl ⟨prev, hin, ?_⟩
    have h1' : va ≤ a := h1
    have h2' : a < va + m * 4096 := h2
    simp [Store.set_def]; omega

/-- `kva_free`, the run touches only the extent below. -/
theorem tight_free_below {g : Store} {A B P : List Nat} {prev va m : Nat}
    {V : Fin n → View} (k : Fin n) (hS : Struct g (A ++ prev :: B) P)
    (hC : CovG g (A ++ prev :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ prev :: B).length + P.length)
    (hk : (V k).hold = some (va, m)) (e1 : g "base" prev + g "np" prev * 4096 = va) (w : Nat) :
    Tight ((g.set "np" prev (g "np" prev + m)).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) := by
  refine ⟨A ++ prev :: B, P,
    (hS.set_data "np" prev _ (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (Nat.le_refl _) (hD k)⟩
  have hin : prev ∈ A ++ prev :: B := by simp
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr a h1 h2 => ?_)
  · by_cases hp : e = prev
    · subst hp
      refine Or.inl ⟨e, he, ?_⟩
      simp [Store.set_def]; omega
    · refine Or.inl ⟨e, he, ?_⟩
      simpa [Store.set_def, hp] using And.intro h1 h2
  · rw [hk] at hr
    cases hr
    refine Or.inl ⟨prev, hin, ?_⟩
    have h1' : va ≤ a := h1
    have h2' : a < va + m * 4096 := h2
    simp [Store.set_def]; omega

/-- `kva_free`, the run touches only the extent above. -/
theorem tight_free_above {g : Store} {A B P : List Nat} {nx va m : Nat}
    {V : Fin n → View} (k : Fin n) (hS : Struct g (A ++ nx :: B) P)
    (hC : CovG g (A ++ nx :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ nx :: B).length + P.length)
    (hk : (V k).hold = some (va, m)) (e2 : va + m * 4096 = g "base" nx) (w : Nat) :
    Tight (((g.set "base" nx va).set "np" nx (g "np" nx + m)).set "nfree" 0 w)
      (upd V k ⟨none, (V k).dn⟩) := by
  refine ⟨A ++ nx :: B, P,
    ((hS.set_data "base" nx _ (Or.inl rfl)).set_data "np" nx _
      (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (Nat.le_refl _) (hD k)⟩
  have hin : nx ∈ A ++ nx :: B := by simp
  refine hC.change k _ (fun e he a h1 h2 => ?_) (fun r hr a h1 h2 => ?_)
  · by_cases hx : e = nx
    · subst hx
      refine Or.inl ⟨e, he, ?_⟩
      simp [Store.set_def]; omega
    · refine Or.inl ⟨e, he, ?_⟩
      simpa [Store.set_def, hx] using And.intro h1 h2
  · rw [hk] at hr
    cases hr
    refine Or.inl ⟨nx, hin, ?_⟩
    have h1' : va ≤ a := h1
    have h2' : a < va + m * 4096 := h2
    simp [Store.set_def]; omega

/-- `kva_free`, a new first extent. -/
theorem tight_free_head {g : Store} {L P : List Nat} {e va m : Nat}
    {V : Fin n → View} (k : Fin n) (hS : Struct g L (e :: P)) (hC : CovG g L V)
    (hD : ∀ c, (V c).dn ≤ L.length + (e :: P).length) (hk : (V k).hold = some (va, m))
    {pf nx : Nat} (hpf : pf = g "next" e) (hnx : nx = g "head" 0) (w : Nat) :
    Tight ((((((g.set "pool" 0 pf).set "base" e va).set "np" e m).set "next" e nx).set
      "head" 0 e).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have heL : e ∉ L := nd.1
  refine ⟨e :: L, P, (hS.link_head hpf hnx va m).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (by len_omega) (by show (V k).dn ≤ _; have := hD k; len_omega)⟩
  refine hC.change k _ (fun e' he' a h1 h2 => ?_) (fun r hr a h1 h2 => ?_)
  · have hne : e' ≠ e := fun h => heL (h ▸ he')
    refine Or.inl ⟨e', List.mem_cons_of_mem _ he', ?_⟩
    simpa [Store.set_def, hne] using And.intro h1 h2
  · rw [hk] at hr
    cases hr
    refine Or.inl ⟨e, by simp, ?_⟩
    simpa [Store.set_def] using And.intro h1 h2

/-- `kva_free`, a new extent after `prev`. -/
theorem tight_free_mid {g : Store} {A B P : List Nat} {prev e va m : Nat}
    {V : Fin n → View} (k : Fin n) (hS : Struct g (A ++ prev :: B) (e :: P))
    (hC : CovG g (A ++ prev :: B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ prev :: B).length + (e :: P).length)
    (hk : (V k).hold = some (va, m)) {pf nx : Nat} (hpf : pf = g "next" e)
    (hnx : nx = g "next" prev) (w : Nat) :
    Tight ((((((g.set "pool" 0 pf).set "base" e va).set "np" e m).set "next" e nx).set
      "next" prev e).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have heL : e ∉ A ++ prev :: B := nd.1
  refine ⟨A ++ prev :: e :: B, P,
    (hS.link_mid hpf hnx va m).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    dn_change k _ hD (by len_omega) (by show (V k).dn ≤ _; have := hD k; len_omega)⟩
  refine hC.change k _ (fun e' he' a h1 h2 => ?_) (fun r hr a h1 h2 => ?_)
  · have hne : e' ≠ e := fun h => heL (h ▸ he')
    refine Or.inl ⟨e', ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at he' ⊢
      rcases he' with he' | rfl | he'
      · exact Or.inl he'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr he'))
    · simpa [Store.set_def, hne] using And.intro h1 h2
  · rw [hk] at hr
    cases hr
    refine Or.inl ⟨e, by simp, ?_⟩
    simpa [Store.set_def] using And.intro h1 h2

/-- A free that touches neither neighbour, with the pool empty: there
are more runs out than records. -/
theorem pool_short {g : Store} {A B : List Nat} {va m : Nat} {V : Fin n → View} (k : Fin n)
    (hA : AbsOK (imap g (A ++ B)) V) (hC : CovG g (A ++ B) V)
    (hD : ∀ c, (V c).dn ≤ (A ++ B).length + ([] : List Nat).length)
    (hk : (V k).hold = some (va, m))
    (hA' : ∀ a, a ∈ imap g A → a.1 + a.2 * 4096 < va)
    (hB' : ∀ q, q ∈ imap g B → va + m * 4096 < q.1) (b : Fin n) : (V b).dn + 1 ≤ n := by
  have e : imap g (A ++ B) = imap g A ++ imap g B := by simp [imap]
  rw [e] at hA
  have hA2 := hA.insert k hk hA' hB' (V k).dn
  have hC2 : Cov (imap g A ++ (va, m) :: imap g B) (upd V k ⟨none, (V k).dn⟩) := by
    intro a h1 h2
    rcases hC a h1 h2 with ⟨x, hx, hb⟩ | ⟨c, r, hr, hb⟩
    · refine Or.inl ⟨ivOf g x, ?_, hb⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨x, hx, rfl⟩))
      · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)))
    · by_cases hc : c = k
      · subst hc
        rw [hk] at hr
        cases hr
        exact Or.inl ⟨(va, m), by simp, hb⟩
      · exact Or.inr ⟨c, r, by simpa [upd_apply, hc] using hr, hb⟩
  have hlen := ext_lt hA2 hC2 (k := k) (by simp)
  have := hD b
  simp [imap] at hlen this
  omega

/-! ## Lifting a run to one that passes no pc 135 -/

/-- Not at the pool-empty primitive. -/
def NP (c : Cpu) : Prop := c.pc ≠ BAD_POOL

/-- A run that stays in a window clear of pc 135. -/
theorem WpA.ofWinP {lo hi top : Nat} (hw : winOK lo hi top = true) (h135 : 135 < lo ∨ top < 135)
    (hhi : ∀ p, critBody p → lo ≤ p → p ≤ top → p ≤ hi) {post : Store → Cpu → Prop}
    {m : Nat} {g : Store} {c : Cpu} (h1 : lo ≤ c.pc) (h2 : c.pc ≤ top) (h : Wp m g c post) :
    WpA NP m g c post :=
  WpA.ofWp (R := fun p => lo ≤ p ∧ p ≤ top) (fun c hc e => by unfold BAD_POOL at e; omega)
    (fun _ c _ hc he => win_succ hw hc.1 (hhi _ (exec1_body he).1 hc.1 hc.2) he) ⟨h1, h2⟩ h

theorem winOK_alloc : winOK 37 66 67 = true := by decide +kernel
theorem winOK_pre : winOK 88 115 116 = true := by decide +kernel
theorem winOK_tail : winOK 117 147 148 = true := by decide +kernel

/-- A run from free's merges on ends among them. -/
theorem Wp.tail {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, 117 ≤ c.pc → c.pc ≤ 148 → Wp m g c post →
      ∃ g' c', post g' c' ∧ 117 ≤ c'.pc
  | 0, g, c, h1, _, h => ⟨g, c, h, h1⟩
  | m + 1, g, c, h1, _, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    have hb := (exec1_body he).1
    have := win_succ winOK_tail h1 (by unfold critBody at hb; omega) he
    exact Wp.tail this.1 this.2 hw

/-- Free's walk and its two checks: a run from there that ends at or
before pc 116 has not left them, so it passes no pc 135. -/
theorem WpA.ofPre {post : Store → Cpu → Prop} (hpost : ∀ g c, post g c → c.pc ≤ 116) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, 88 ≤ c.pc → c.pc ≤ 116 → Wp m g c post →
      WpA NP m g c post
  | 0, _, c, _, h2, h => ⟨fun e => by unfold BAD_POOL at e; omega, h⟩
  | m + 1, g, c, h1, h2, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    unfold WpA; simp only [he]
    refine ⟨fun e => by unfold BAD_POOL at e; omega, ?_⟩
    by_cases hc : c.pc ≤ 115
    · have := win_succ winOK_pre h1 hc he
      exact WpA.ofPre hpost this.1 this.2 hw
    · exfalso
      have hpc : c.pc = 116 := by omega
      obtain ⟨ins, hi, hq⟩ := exec1_next he
      rw [hpc, at_116] at hi
      cases hi
      simp only [nextPcs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      obtain ⟨g', c', hp', hge⟩ := Wp.tail (by omega) (by omega) hw
      have := hpost g' c' hp'
      omega

/-- The same of a run with its bound, as the walks' theorems give it. -/
theorem WpA.ofPre' {post : Store → Cpu → Prop} (hpost : ∀ g c, post g c → c.pc ≤ 116)
    {g : Store} {c : Cpu} (h1 : 88 ≤ c.pc) (h2 : c.pc ≤ 116) {B : Nat}
    (h : ∃ m, m ≤ B ∧ Wp m g c post) : ∃ m, WpA NP m g c post := by
  obtain ⟨m, -, hw⟩ := h
  exact ⟨m, WpA.ofPre hpost h1 h2 hw⟩

/-! ## The sections' runs, with the cover -/

/-- Where a section's run ends: at its release, with the cover and
the records in order under the CPU's view there. -/
def PDone (V : Fin n → View) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ Tight g' (upd V k (view c'))

theorem PDone.agree {V : Fin n → View} {k : Fin n} (g g2 : Store) (c : Cpu) (ha : Agree g g2)
    (h : PDone V k g c) : PDone V k g2 c := ⟨h.1, h.2.agree ha⟩

/-- Run the next steps of a section's body by computation, no pc 135
among them. -/
macro "runP_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [WpA, NP, BAD_POOL, exec1, critBody, deadPc, seqOK, regName, execInstr,
      Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def, $ls,*])

/-- Donate's section. -/
theorem pool_donate_run {V : Fin n → View} {g : Store} {c : Cpu} (k : Fin n) (hp : c.pc = 12)
    (hS : Stable g V) (hT : Tight g V) (hV : V k = view c) (hmax : ∀ j, (V j).dn ≤ (V k).dn)
    (hid : c.id = 0) (he : c.l "e" = c.l "dn" + 1) : ∃ m, WpA NP m g c (PDone V k) := by
  obtain ⟨L, P, hSt, -, hR⟩ := hS
  obtain ⟨hC, hD⟩ := hT.on hSt
  have hd : c.l "dn" = (V k).dn := by rw [hV]; simp [view, hp, hid]
  have hfresh : ∀ x, x ∈ L ++ P → x ≠ (V k).dn + 1 := by
    intro x hx
    obtain ⟨j, hj⟩ := hR.src x hx
    have := hmax j
    omega
  refine ⟨3, WpA.ofWinP winOK_donate (by decide)
    (fun p hp1 h1 h2 => by unfold critBody at hp1; omega) (by omega) (by omega) ?_⟩
  simp [Wp, exec1, hp, critBody, deadPc, seqOK, regName, execInstr, Expr.eval, Ref.eval,
    Ref.scalar, Ref.at, upd_apply]
  refine ⟨by simp [relPc], ?_⟩
  have hv : view { pc := 15, id := c.id, l := upd c.l "pf" (g "pool" 0) }
      = ⟨(V k).hold, (V k).dn + 1⟩ := by
    rw [hV]; simp [view, hp, hid, heldPc, upd_apply]
  rw [hv, he, hd]
  exact tight_donate k hSt hC hD (by omega)
    (fun h => hfresh _ (List.mem_append.2 (Or.inl h)) rfl)
    (fun h => hfresh _ (List.mem_append.2 (Or.inr h)) rfl) rfl (by have := hD k; omega)

/-- Alloc's section. -/
theorem pool_alloc_run {V : Fin n → View} {g : Store} {c : Cpu} (k : Fin n)
    (hp : c.pc = 37) (hS : Stable g V) (hT : Tight g V) (hV : V k = view c)
    (hh : (view c).hold = none) : ∃ m, WpA NP m g c (PDone V k) := by
  obtain ⟨L, P, hSt, hA, -⟩ := hS
  obtain ⟨hC, hD⟩ := hT.on hSt
  have hk : (V k).hold = none := by rw [hV]; exact hh
  have hnb : ¬ (c.id = 0 ∧ c.l "bt" = 0) := by
    intro hb; simp [view, hb] at hh
  suffices hw : ∃ m, m ≤ 4 + (7 * L.length + 1 + 14) ∧ Wp m g c (PDone V k) by
    obtain ⟨m, -, hw⟩ := hw
    exact ⟨m, WpA.ofWinP winOK_alloc (by decide)
      (fun p hp1 h1 h2 => by unfold critBody at hp1; omega) (by omega) (by omega) hw⟩
  refine Wp.bind (j := 4) (B := 7 * L.length + 1 + 14) (Nat.le_refl _) ?_
  run_simp [hp]
  refine Wp.seq (Q := AWalk g L (c.l "npages") (upd c.l "va" 0) c.id) (Nat.le_refl _)
    (alloc_walk (by simp [upd_apply]) L [] _ rfl rfl
      (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
      (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL)
      (Or.inl ⟨rfl, by simp [upd_apply]⟩)) ?_
  rintro g' c' ⟨rfl, hp', hid', hfr', hcase⟩
  have hnp' : c'.l "npages" = c.l "npages" := by
    rw [hfr' "npages" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hbt' : c'.l "bt" = c.l "bt" := by
    rw [hfr' "bt" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hdn' : c'.l "dn" = c.l "dn" := by
    rw [hfr' "dn" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hva' : c'.l "va" = 0 := by
    rw [hfr' "va" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  rcases hcase with hno | ⟨A, B, hL, hh0, hen, hfit, hprev⟩
  · -- nothing fits
    refine ⟨1, by omega, ?_⟩
    run_simp [hp', hno]
    refine ⟨by simp [relPc], ?_⟩
    have hv : view { pc := 67, id := c'.id, l := c'.l } = V k := by
      rw [hV]; simp [view, heldPc, hid', hbt', hnb, hva', hdn', hp]
    rw [hv, upd_self']
    exact ⟨L, P, hSt, hC, hD⟩
  · subst hL
    have hok := hA.ivs.ok (ivOf g' (c'.l "hit")) (List.mem_map.2 ⟨_, by simp, rfl⟩)
    have hb0 : g' "base" (c'.l "hit") ≠ 0 := by
      have := hok.2.1; simp only [ivOf] at this; omega
    have hv : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" ∨ x = "npages" → l1 x = c'.l x) →
        l1 "va" = g' "base" (c'.l "hit") →
        view { pc := 67, id := c'.id, l := l1 }
          = ⟨some (g' "base" (c'.l "hit"), c.l "npages"), (V k).dn⟩ := by
      intro l1 h1 h2
      rw [hV]
      simp [view, heldPc, hid', h1, h2, hbt', hnb, hnp', hdn', hp, hb0]
    by_cases hex : g' "np" (c'.l "hit") = c.l "npages"
    · rcases hprev with ⟨rfl, hpv⟩ | ⟨A', rfl⟩
      · simp only [List.nil_append] at hSt hC hD
        refine ⟨14, by omega, ?_⟩
        run_simp [hp', hh0, hen, hnp', hex, hpv]
        refine ⟨by simp [relPc], ?_⟩
        rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
          (by simp [upd_apply]), ← hex]
        exact tight_alloc_head k hSt hC hD hk rfl rfl _
      · have hpv0 : c'.l "prev" ≠ 0 := hSt.chL.mem_ne_zero (by simp)
        have e : (A' ++ [c'.l "prev"]) ++ c'.l "hit" :: B = A' ++ c'.l "prev" :: c'.l "hit" :: B := by
          simp
        rw [e] at hSt hC hD
        refine ⟨13, by omega, ?_⟩
        run_simp [hp', hh0, hen, hnp', hex, hpv0]
        refine ⟨by simp [relPc], ?_⟩
        rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
          (by simp [upd_apply]), ← hex]
        exact tight_alloc_mid k hSt hC hD hk rfl rfl _
    · -- the extent is larger: its low end
      have hlt : c.l "npages" < g' "np" (c'.l "hit") := by omega
      refine ⟨8, by omega, ?_⟩
      run_simp [hp', hh0, hen, hnp', hex]
      refine ⟨by simp [relPc], ?_⟩
      rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
        (by simp [upd_apply])]
      exact tight_alloc_low k hSt hC hD hk hlt _

/-- Free's section: the pool is not empty when it is asked for a
record. `hfull` is the boot's order at this free's entry: every
record has been donated. -/
theorem pool_free_run {V : Fin n → View} {g : Store} {c : Cpu} (k : Fin n)
    (hp : c.pc = 88) (hS : Stable g V) (hT : Tight g V) (hV : V k = view c)
    (hh : (view c).hold = some (c.l "va", c.l "npages")) (hnb : ¬ (c.id = 0 ∧ c.l "bt" = 0))
    (hend : c.l "end" = c.l "va" + c.l "npages" * 4096) (hn : n ≤ 11)
    (hfull : ∃ b, 11 ≤ (V b).dn) : ∃ m, WpA NP m g c (PDone V k) := by
  obtain ⟨L, P, hSt, hA, -⟩ := hS
  obtain ⟨hC, hD⟩ := hT.on hSt
  have hk : (V k).hold = some (c.l "va", c.l "npages") := by rw [hV]; exact hh
  refine WpA.bindE (j := 3) ?_
  runP_simp [hp]
  refine WpA.seq (Q := FWalk g L (c.l "va") c.l c.id)
    (WpA.ofPre' (fun _ _ hq => by have := hq.2.1; omega) (by simp) (by simp)
      (free_walk rfl L [] _ rfl rfl (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
        (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL) (by simp)
        (Or.inl ⟨rfl, by simp [upd_apply]⟩))) ?_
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
  refine WpA.seq (Q := FMid g' c1)
    (WpA.ofPre' (fun _ _ hq => by have := hq.2.1; omega) (by omega) (by omega)
      (free_mid hp1 (fun h => by have := hple h; rw [hva1]; omega)
        (fun h => by have := hnge h; rw [hend1, hend]; omega))) ?_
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
  have hv : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" → l1 x = c2.l x) →
      view { pc := 148, id := c2.id, l := l1 } = ⟨none, (V k).dn⟩ := by
    intro l1 h1
    have hbt := h2 "bt" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have hdn := h2 "dn" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [hV]
    simp [view, heldPc, hid2, hid1, h1, hbt, hdn, hnb, hp]
  have hfin : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" → l1 x = c2.l x) → ∀ gf,
      Tight gf (upd V k ⟨none, (V k).dn⟩) → PDone V k gf { pc := 148, id := c2.id, l := l1 } := by
    intro l1 h1 gf hs
    refine ⟨by simp [relPc], ?_⟩
    rw [hv l1 h1]; exact hs
  have hjn := junction (nx := c1.l "nx") hSt.chL (by
    rcases hB with h | ⟨B', hB', -, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨B', hB'⟩)
  by_cases hJ1 : c1.l "prev" ≠ 0 ∧ c2.l "pe" = c.l "va"
  · obtain ⟨hp0, hpeq⟩ := hJ1
    obtain ⟨A', rfl⟩ := hPrev hp0
    obtain ⟨hpn, hpe⟩ := hpe1 hp0
    have e1 : g2 "base" (c1.l "prev") + g2 "np" (c1.l "prev") * 4096 = c.l "va" := by
      rw [← hpe, hpeq]
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- both neighbours
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      have e2 : c.l "va" + c.l "npages" * 4096 = g2 "base" (c1.l "nx") := by
        rw [← hnb1 hn0, hnbeq, hend]
      have e : (A' ++ [c1.l "prev"]) ++ c1.l "nx" :: B' = A' ++ c1.l "prev" :: c1.l "nx" :: B' := by
        simp
      rw [e] at hSt hC hD
      refine ⟨13, ?_⟩
      runP_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hn0, hpeq, hnbeq, hpn]
      exact hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
        (tight_free_both k hSt hC hD hk e1 e2 rfl rfl (g2 "nfree" 0 + c.l "npages"))
    · -- the one below only
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
      rw [e] at hSt hC hD
      refine ⟨6, ?_⟩
      runP_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hpeq, hJ2', hpn]
      exact hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
        (tight_free_below k hSt hC hD hk e1 (g2 "nfree" 0 + c.l "npages"))
  · have hJ1' : (¬ c1.l "prev" = 0 ∧ c2.l "pe" = c.l "va") = False := eq_false hJ1
    have hA' : ∀ a, a ∈ imap g2 A → a.1 + a.2 * 4096 < c.l "va" := by
      refine below_of_last (p := c1.l "prev") hA ?_
      rcases hAp with ⟨hA0, -⟩ | ⟨A', hA'⟩
      · exact Or.inl hA0
      · have hp0 : c1.l "prev" ≠ 0 := hSt.chL.mem_ne_zero (by rw [hA']; simp)
        refine Or.inr ⟨A', hA', ?_⟩
        have h1 := hple hp0
        have h2' : c2.l "pe" ≠ c.l "va" := fun h => hJ1 ⟨hp0, h⟩
        rw [(hpe1 hp0).2] at h2'
        omega
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- the one above only
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      have e2 : c.l "va" + c.l "npages" * 4096 = g2 "base" (c1.l "nx") := by
        rw [← hnb1 hn0, hnbeq, hend]
      refine ⟨8, ?_⟩
      runP_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hn0, hnbeq]
      exact hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
        (tight_free_above k hSt hC hD hk e2 (g2 "nfree" 0 + c.l "npages"))
    · -- neither: a record from the pool
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      have hB' : ∀ q, q ∈ imap g2 B → c.l "va" + c.l "npages" * 4096 < q.1 := by
        refine above_of_head (nx := c1.l "nx") hA ?_
        rcases hB with ⟨hB0, -⟩ | ⟨B', hB', hn0, -⟩
        · exact Or.inl hB0
        · refine Or.inr ⟨B', hB', ?_⟩
          have h1 := hnge hn0
          have h2' : c2.l "nb" ≠ c.l "end" := fun h => hJ2 ⟨hn0, h⟩
          rw [hnb1 hn0, hend] at h2'
          omega
      by_cases hpool : g2 "pool" 0 = 0
      · -- the pool is empty: more runs than records, which there are not
        exfalso
        have hP : P = [] := by
          have := hSt.chP; rw [hpool] at this; exact this.zero
        subst hP
        obtain ⟨b, hb⟩ := hfull
        have := pool_short k hA hC hD hk hA' hB' b
        omega
      · obtain ⟨-, P', hP, -, -⟩ := hSt.chP.uncons hpool
        subst hP
        by_cases hp0 : c1.l "prev" = 0
        · -- a new first extent
          have hA0 : A = [] := by
            rcases hAp with ⟨hA0, -⟩ | ⟨A', hA'⟩
            · exact hA0
            · exact absurd hp0 (hSt.chL.mem_ne_zero (by rw [hA']; simp))
          subst hA0
          simp only [List.nil_append] at hSt hC hD
          refine ⟨14, ?_⟩
          runP_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hJ2', hpool, hp0]
          exact hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
            (tight_free_head k hSt hC hD hk rfl (hjn.1 rfl) (g2 "nfree" 0 + c.l "npages"))
        · -- a new extent after `prev`
          obtain ⟨A', rfl⟩ := hPrev hp0
          have hnx := hjn.2 A' _ rfl
          have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
          rw [e] at hSt hC hD
          have hpne : ¬ c2.l "pe" = c.l "va" := fun h => hJ1 ⟨hp0, h⟩
          refine ⟨13, ?_⟩
          runP_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hpne, hJ2', hpool, hp0]
          exact hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
            (tight_free_mid k hSt hC hD hk rfl hnx (g2 "nfree" 0 + c.l "npages"))

/-! ## The program's text: what an instruction's step leaves alone -/

/-- The local an instruction writes. -/
def defOf : Instr → Option String
  | .assign x _ => some x
  | .load x _ => some x
  | .fetchAdd x _ _ => some x
  | .cas x _ _ _ => some x
  | .xchg x _ _ => some x
  | .choose x _ => some x
  | _ => none

theorem exec_local (g : Store) (c : Cpu) (v : Nat) (ins : Instr) (x : String)
    (h : defOf ins ≠ some x) : (execInstr g c v ins).2.l x = c.l x := by
  cases ins <;> simp [defOf] at h <;> simp [execInstr, upd_apply] <;>
    exact fun e => absurd e.symm h

theorem exec_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.id = c.id := by
  cases ins <;> simp [execInstr]

/-- A step at an instruction of the program, of the CPU that takes
it. -/
theorem step_cpu_at (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) :
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  rw [step_shape s k v hi]; simp

/-- The pcs at which the boot CPU's count of donated records reads one
more than its local. -/
def inDn (p : Nat) : Prop := 15 ≤ p ∧ p ≤ 17

instance : DecidablePred inDn := fun p => by unfold inDn; infer_instance

/-- An instruction that leaves the view alone by its text: it writes
none of the four locals the view reads and goes to a pc of the class
it came from. -/
def viewOK (p : Nat) (ins : Instr) : Bool :=
  decide (defOf ins ≠ some "bt") && decide (defOf ins ≠ some "va") &&
  decide (defOf ins ≠ some "npages") && decide (defOf ins ≠ some "dn") &&
  (nextPcs p ins).all fun q =>
    decide (heldPc q ↔ heldPc p) && decide (inDn q ↔ inDn p)

/-- The seven instructions outside the bodies that do not pass
`viewOK`, and leave the view alone by the CPU's facts. -/
def viewSpecial (p : Nat) : Prop :=
  p = 17 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 25 ∨ p = 26 ∨ p = 69

instance : DecidablePred viewSpecial := fun p => by unfold viewSpecial; infer_instance

def viewTable : Bool :=
  (List.range prog.length).all fun p =>
    match prog[p]? with
    | some ins => decide (critBody p) || decide (viewSpecial p) || viewOK p ins
    | none => true

theorem viewTable_eq : viewTable = true := by decide +kernel

theorem view_keep {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : viewOK c.pc ins = true) :
    view (execInstr g c v ins).2 = view c := by
  simp only [viewOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hq := h5 _ (execInstr_next g c v ins)
  have hH : heldPc (execInstr g c v ins).2.pc = heldPc c.pc := propext hq.1
  have hD : (15 ≤ (execInstr g c v ins).2.pc ∧ (execInstr g c v ins).2.pc ≤ 17)
      = (15 ≤ c.pc ∧ c.pc ≤ 17) := propext hq.2
  simp only [view, exec_id, exec_local g c v ins _ h1, exec_local g c v ins _ h2,
    exec_local g c v ins _ h3, exec_local g c v ins _ h4, hH, hD]

/-- A step from outside the bodies to outside them changes no view. -/
theorem outside_view {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hb : ¬ critBody (s.cpu k).pc) : view ((step prog s k v).cpu k) = view (s.cpu k) := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [step, hi]
  | some ins =>
    by_cases hsp : viewSpecial (s.cpu k).pc
    · have hk := h.cpus k
      unfold viewSpecial at hsp
      rcases hsp with hp | hp | hp | hp | hp | hp | hp <;>
        simp [CpuOK, hp] at hk <;>
        simp [step, hp, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at, view,
          heldPc, upd_apply] <;> grind
    · have hlt : (s.cpu k).pc < prog.length := (List.getElem?_eq_some_iff.1 hi).1
      have ht := viewTable_eq
      unfold viewTable at ht
      rw [List.all_eq_true] at ht
      have h2 := ht _ (List.mem_range.2 hlt)
      rw [hi] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rw [step_cpu_at s k v hi]
      exact view_keep ((h2.resolve_left fun h' => h'.elim hb hsp))

/-! ## The boot's order -/

/-- The boot CPU takes its first run, the whole area, only when every
record is donated: kva_region_init (vm/kva_region_table.c). -/
def BootOrder (c : Cpu) : Prop :=
  c.pc = 20 → c.id = 0 → c.l "bt" = 0 → c.l "dn" = 11

/-- The model's runs from `init n` in the boot's order. -/
inductive BReach : Sys n → Prop
  | refl : BReach (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) :
      BReach s → BootOrder (s.cpu k) → BReach (step prog s k v)

theorem BReach.reach {s : Sys n} (h : BReach s) : Reach prog (init n) s := by
  induction h with
  | refl => exact .refl
  | next k v _ _ ih => exact .next k v ih

/-- Once the boot CPU has taken its first run, or is about to, it has
donated every record. -/
def BootOK (c : Cpu) : Prop :=
  c.id = 0 → (c.l "bt" ≠ 0 ∨ (21 ≤ c.pc ∧ c.pc ≤ 23)) → c.l "dn" = 11

/-- An instruction that keeps `BootOK` by its text. -/
def bootKeep (p : Nat) (ins : Instr) : Bool :=
  decide (defOf ins ≠ some "bt") && decide (defOf ins ≠ some "dn") &&
  (nextPcs p ins).all fun q => decide ((21 ≤ q ∧ q ≤ 23) → (21 ≤ p ∧ p ≤ 23))

def bootSpecial (p : Nat) : Prop := p = 17 ∨ p = 20 ∨ p = 23

instance : DecidablePred bootSpecial := fun p => by unfold bootSpecial; infer_instance

def bootTable : Bool :=
  (List.range prog.length).all fun p =>
    match prog[p]? with
    | some ins => decide (bootSpecial p) || bootKeep p ins
    | none => true

theorem bootTable_eq : bootTable = true := by decide +kernel

theorem boot_step {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (hb : BootOK (s.cpu k))
    (ho : BootOrder (s.cpu k)) : BootOK ((step prog s k v).cpu k) := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => simpa [step, hi] using hb
  | some ins =>
    by_cases hsp : bootSpecial (s.cpu k).pc
    · have hk := h.cpus k
      unfold bootSpecial at hsp
      unfold BootOK at hb ⊢
      unfold BootOrder at ho
      rcases hsp with hp | hp | hp
      · simp [CpuOK, hp] at hk
        simp [step, hp, execInstr, Expr.eval, upd_apply]
        simp [hp] at hb
        intro hid hbt
        have := hb hid hbt
        omega
      · by_cases hc : (s.cpu k).id = 0 ∧ (s.cpu k).l "bt" = 0
        · have hcv : Cond.eval (s.cpu k)
              (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) = true := by
            simp [Cond.eval, Expr.eval, hc]
          simp [step, hp, execInstr, hcv]
          intros
          exact ho hp hc.1 hc.2
        · have hcv : Cond.eval (s.cpu k)
              (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) = false := by
            cases hbv : Cond.eval (s.cpu k)
                (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) with
            | false => rfl
            | true =>
              simp [Cond.eval, Expr.eval] at hbv
              exact absurd hbv hc
          simp [step, hp, execInstr, hcv]
          simp [hp] at hb
          exact hb
      · simp [step, hp, execInstr, Expr.eval, upd_apply]
        simp [hp] at hb
        exact hb
    · have hlt : (s.cpu k).pc < prog.length := (List.getElem?_eq_some_iff.1 hi).1
      have ht := bootTable_eq
      unfold bootTable at ht
      rw [List.all_eq_true] at ht
      have h2 := ht _ (List.mem_range.2 hlt)
      rw [hi] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      have h3 := h2.resolve_left hsp
      simp only [bootKeep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
      obtain ⟨⟨h31, h32⟩, h33⟩ := h3
      have hq := h33 _ (execInstr_next s.g (s.cpu k) v ins)
      rw [step_cpu_at s k v hi]
      unfold BootOK at hb ⊢
      rw [exec_id, exec_local _ _ _ _ _ h31, exec_local _ _ _ _ _ h32]
      intro hid hor
      exact hb hid (hor.imp id hq)

/-! ## The invariant over `Inv` -/

/-- What the pool adds to `Inv`: a CPU inside a section's body, run
alone, reaches its release with the cover and the records in order
and passes no pc 135; with no CPU inside a body they are in order
now; and the boot CPU has donated every record once it has taken its
first run. -/
structure PInv (s : Sys n) : Prop where
  run   : ∀ k, critBody (s.cpu k).pc → ∃ m, WpA NP m s.g (s.cpu k) (PDone (views s) k)
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Tight s.g (views s)
  boot  : ∀ k, BootOK (s.cpu k)

theorem pinv_init (h0 : 0 < n) : PInv (init n) where
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨[], [], ⟨.nil, .nil, by simp⟩, fun a h1 h2 => Or.inr ?_,
      fun c => by simp [views, view, init]⟩
    exact ⟨⟨0, h0⟩, (KBASE, 0x8000000), by simp [views, view, init], h1,
      by show a < KBASE + 0x8000000 * 4096; omega⟩
  boot := fun k => by simp [init, BootOK]

/-- At a free's entry every record has been donated: the boot CPU has
taken its first run, or it would hold the whole area beside the run
being freed. -/
theorem full_at_free {s : Sys n} (h : Inv s) (hc : PInv s) (k : Fin n)
    (hq : ∀ j, ¬ critBody (s.cpu j).pc) (hp : (s.cpu k).pc = 84) :
    ∃ b, 11 ≤ (views s b).dn := by
  obtain ⟨L, P, -, hA, -⟩ := h.quiet hq
  obtain ⟨-, -, -, -, -, c6, -, c8, -⟩ := h.cpus k
  have hnb := c6 (by omega)
  have hva := c8 (by omega)
  have hk : (views s k).hold = some ((s.cpu k).l "va", (s.cpu k).l "npages") := by
    simp [views, view, heldPc, hp, hnb, hva]
  have hrun := (hA.held k _ hk).1
  obtain ⟨b, hb0⟩ : ∃ b : Fin n, b.val = 0 := ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.2⟩, rfl⟩
  have hid : (s.cpu b).id = 0 := by rw [h.ids b, hb0]
  have hbt : (s.cpu b).l "bt" ≠ 0 := by
    intro hbt
    have hbh : (views s b).hold = some (KBASE, 0x8000000) := by simp [views, view, hid, hbt]
    by_cases hbk : b = k
    · rw [hbk] at hid hbt; exact hnb ⟨hid, hbt⟩
    · have hd := hA.apart b k _ _ hbk hbh hk
      simp only [Dj, RunOK] at hd hrun
      omega
  have hdn := hc.boot b hid (Or.inl hbt)
  refine ⟨b, ?_⟩
  simp only [views, view]
  split
  · split <;> omega
  · omega

/-- A step from a body's entry: one of the three sections' runs. -/
theorem PInv.enter_run {s : Sys n} (hn : n ≤ 11) (h : Inv s) (hc : PInv s) (k : Fin n)
    (hq : ∀ j, ¬ critBody (s.cpu j).pc) {q : Nat}
    (hpc : (s.cpu k).pc = 8 ∧ q = 12 ∨ (s.cpu k).pc = 33 ∧ q = 37 ∨
      (s.cpu k).pc = 84 ∧ q = 88) :
    ∃ m, WpA NP m s.g { s.cpu k with pc := q } (PDone (views s) k) := by
  have hst := h.quiet hq
  have hT := hc.quiet hq
  obtain ⟨c1, c2, -, -, -, c6, -, c8, -, -, -, c12, -⟩ := h.cpus k
  rcases hpc with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · obtain ⟨hid, -⟩ := c1 (by omega)
    exact pool_donate_run k rfl hst hT (by simp [views, view, heldPc, hp]) (h.dn_max k hid) hid
      (c2 (by omega))
  · have hnb := c6 (by omega)
    exact pool_alloc_run k rfl hst hT (by simp [views, view, heldPc, hp])
      (by simp [view, heldPc, hnb])
  · have hnb := c6 (by omega)
    have hva := c8 (by omega)
    exact pool_free_run k (c := { s.cpu k with pc := 88 }) rfl hst hT
      (by simp [views, view, heldPc, hp]) (by simp [view, heldPc, hnb, hva]) hnb (c12 (by omega))
      hn (full_at_free h hc k hq hp)

/-- Every step in the boot's order keeps the pool's invariant, given
the allocator's before it. -/
theorem pinv_step (hn : n ≤ 11) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hc : PInv s)
    (ho : BootOrder (s.cpu k)) : PInv (step prog s k v) := by
  have hboot : ∀ j, BootOK ((step prog s k v).cpu j) := fun j => by
    by_cases hj : j = k
    · subst hj; exact boot_step h j v (hc.boot j) ho
    · rw [step_other s k j v hj]; exact hc.boot j
  by_cases hb : critBody (s.cpu k).pc
  · -- the next step of the run
    obtain ⟨m, hw⟩ := hc.run k hb
    have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
      fun j hj hbj => h.lock.mutex hj (critBody_inCrit hbj) (critBody_inCrit hb)
    cases m with
    | zero => exact absurd hb (relPc_not_body hw.2.1)
    | succ m =>
      obtain ⟨r, he, hw'⟩ := hw.succ
      rw [exec1_step he v] at hboot ⊢
      have hpost : PDone (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k
          = PDone (views s) k := by
        funext g' c'; simp only [PDone, views_upd, upd_upd]
      refine ⟨fun j hbj => ?_, fun hq => ?_, hboot⟩
      · by_cases hj : j = k
        · subst hj; simp only [upd_same] at hbj ⊢; rw [hpost]; exact ⟨m, hw'⟩
        · simp only [upd_apply, hj, ite_false] at hbj; exact absurd hbj (hothers j hj)
      · have hb' := hq k
        simp only [upd_same] at hb'
        cases m with
        | zero => rw [views_upd]; exact hw'.2.2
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
      have hcpu : (step prog s k v).cpu k
          = { s.cpu k with pc := ((step prog s k v).cpu k).pc } := by
        have := congrArg (fun t => t.cpu k) e
        simpa using this
      have hg : (step prog s k v).g = s.g := by
        have := congrArg (fun t => t.g) e
        simpa using this
      have hV : views (step prog s k v) = views s := by
        funext j
        by_cases hj : j = k
        · subst hj
          simp only [views]
          rw [hcpu]
          rcases hpc with ⟨hp, hq'⟩ | ⟨hp, hq'⟩ | ⟨hp, hq'⟩ <;> rw [hq'] <;>
            simp [view, heldPc, hp]
        · simp [views, step_other s k j v hj]
      refine ⟨fun j hbj => ?_, fun hq' => absurd hb' (hq' k), hboot⟩
      by_cases hj : j = k
      · subst hj
        rw [hV, hg, hcpu]
        exact PInv.enter_run hn h hc j hq hpc
      · rw [step_other s k j v hj] at hbj
        exact absurd hbj (hothers j hj)
    · -- outside every body: the allocator's words and the views untouched
      have hV : views (step prog s k v) = views s := by
        funext j
        by_cases hj : j = k
        · subst hj; simp only [views]; exact outside_view h j v hb
        · simp [views, step_other s k j v hj]
      refine ⟨fun j hbj => ?_, fun hq => ?_, hboot⟩
      · by_cases hj : j = k
        · subst hj; exact absurd hbj hb'
        · rw [step_other s k j v hj] at hbj ⊢
          obtain ⟨m, hw⟩ := hc.run j hbj
          rw [hV]
          exact ⟨m, WpA.congr PDone.agree hag hw⟩
      · rw [hV]
        refine (hc.quiet fun j => ?_).agree hag
        by_cases hj : j = k
        · subst hj; exact hb
        · have := hq j; rwa [step_other s k j v hj] at this

theorem breach_inv (h0 : 0 < n) (hn : n ≤ 11) {s : Sys n} (h : BReach s) :
    Inv s ∧ PInv s := by
  induction h with
  | refl => exact ⟨inv_init n, pinv_init h0⟩
  | next k v _ ho ih => exact ⟨inv_step _ k v ih.1, pinv_step hn _ k v ih.1 ih.2 ho⟩

/-! ## The theorems -/

/-- The pool is never found empty. With at most KVA_EXTENTS runs out
at once (a CPU of the model holds one), in the boot's order, no CPU
is ever at the pool-empty primitive: the C's panic there is dead. -/
theorem pool_never_empty (hn : n ≤ 11) {s : Sys n} (h : BReach s) (k : Fin n) :
    (s.cpu k).pc ≠ BAD_POOL := by
  intro hp
  have hb : critBody (s.cpu k).pc := by rw [hp]; simp [critBody, BAD_POOL]
  obtain ⟨m, hw⟩ := (breach_inv (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2) hn h).2.run k hb
  exact hw.now hp

/-- So every state of the boot's order is one the C reaches, and the
count's theorems (vm/kva_region_count.lean) hold of it. -/
theorem BReach.creach (hn : n ≤ 11) {s : Sys n} (h : BReach s) : CReach s := by
  induction h with
  | refl => exact .refl
  | next k v hs _ ih => exact .next k v ih (pool_never_empty hn hs k)

/-- Conservation. With no CPU inside a section's body, every address
of the area is in a free extent or in an outstanding run; with
`extents_merged` and `runs_disjoint`, in exactly one. -/
theorem area_covered (h0 : 0 < n) (hn : n ≤ 11) {s : Sys n} (h : BReach s)
    (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ L, Chain (Nxt s.g) (s.g "head" 0) L ∧ ∀ a, KBASE ≤ a → a < KEND →
      (∃ e, e ∈ L ∧ InRun a (ivOf s.g e)) ∨ ∃ c r, Outstanding s c r ∧ InRun a r := by
  obtain ⟨-, hP⟩ := breach_inv h0 hn h
  obtain ⟨L, P, hS, hC, -⟩ := hP.quiet hq
  refine ⟨L, hS.chL, fun a h1 h2 => ?_⟩
  rcases hC a h1 h2 with ⟨e, he, hb⟩ | ⟨c, r, hr, hb⟩
  · exact Or.inl ⟨e, he, hb⟩
  · exact Or.inr ⟨c, r, ⟨hq c, hr⟩, hb⟩

/-- There, the free extents are at most the runs that can be out and
one. -/
theorem extents_le_runs (h0 : 0 < n) (hn : n ≤ 11) {s : Sys n} (h : BReach s)
    (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∀ L, Chain (Nxt s.g) (s.g "head" 0) L → L.length ≤ n + 1 := by
  intro L hL
  obtain ⟨hI, hP⟩ := breach_inv h0 hn h
  obtain ⟨L', P, hS, hA, -⟩ := hI.quiet hq
  have e : L = L' :=
    Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hL hS.chL
  subst e
  have := ext_le hA ((hP.quiet hq).on hS).1.cov
  simpa [imap] using this

end VM.KvaRegion
