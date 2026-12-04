-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_inv

/-!
# scheduler/runqueue3_lem.lean

Lemmas under the step theorem of scheduler/runqueue3_inv.lean's
invariant: `CpuOK` as a conjunction, facts about the roles, mutual
exclusion from the lock invariant, and the frame lemmas (a step that
changes one CPU and no role; a change of globals off the words a
clause reads).
-/

set_option warningAsError true

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- `CpuOK` as the conjunction of its clauses, for `simp` at a known pc
(printed by scheduler/runqueue3_mkstep.py). -/
theorem cpuOK_iff {g : Store} {Q : Nat → List Nat} {c : Cpu} : CpuOK g Q c ↔
    (c.pc ≠ 78 ∧ c.pc ≠ 93 ∧ c.pc ≠ 102 ∧ c.pc ≠ 112 ∧ c.pc ≠ 169) ∧
    ((c.pc = 4 ∨ c.pc = 9) → c.l "t" < NTHREADS) ∧
    ((c.pc = 5 ∨ c.pc = 6 ∨ (10 ≤ c.pc ∧ c.pc ≤ 17) ∨ (64 ≤ c.pc ∧ c.pc ≤ 150)) → 1 ≤ c.l "t") ∧
    ((c.pc = 63 ∧ 1 < c.l "mode") → 1 ≤ c.l "t") ∧
    ((c.pc = 6 ∨ c.pc = 15 ∨ c.pc = 17 ∨ c.pc = 55 ∨ c.pc = 59 ∨ c.pc = 61 ∨ c.pc = 63 ∨ (64 ≤ c.pc ∧ c.pc ≤ 70)) → c.l "mode" ≤ 3) ∧
    ((c.pc = 15 ∨ c.pc = 17) → c.l "mode" ≤ 1) ∧
    ((c.pc = 6) → c.l "mode" = 2) ∧
    ((c.pc = 55) → c.l "mode" = 1) ∧
    ((c.pc = 59) → c.l "mode" = 0) ∧
    ((64 ≤ c.pc ∧ c.pc ≤ 70) → 2 ≤ c.l "mode") ∧
    ((c.pc = 71) → c.l "self" + 2 = c.l "mode" ∧ c.l "mode" ≤ 3) ∧
    ((c.pc = 72 ∨ c.pc = 73) → c.l "self" = 1) ∧
    ((74 ≤ c.pc ∧ c.pc ≤ 148) → c.l "self" = 0) ∧
    ((c.pc = 149) → c.l "self" ≤ 1) ∧
    ((c.pc = 150) → c.l "mode" ≤ 1) ∧
    ((c.pc = 13) → c.l "bp" < NPRIO) ∧
    ((c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 69) → c.l "pl" < NPRIO) ∧
    ((c.pc = 101 ∨ (106 ≤ c.pc ∧ c.pc ≤ 145)) → c.l "p" < NPRIO) ∧
    (((c.pc = 63 ∨ c.pc = 151) ∧ c.l "mode" = 1) → c.l "t" ≠ 0) ∧
    ((152 ≤ c.pc ∧ c.pc ≤ 185) → c.l "t" ≠ 0) ∧
    ((51 ≤ c.pc ∧ c.pc ≤ 61) → c.l "t" ≠ 0) ∧
    ((c.pc = 88 ∧ c.l "on" = c.l "q" + 1) → g "qof" (c.l "t") = c.l "q" + 1) ∧
    (((94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 143)) → g "qof" (c.l "t") = c.l "q" + 1) ∧
    ((161 ≤ c.pc ∧ c.pc ≤ 185) → g "qof" (c.l "t") = c.l "q" + 1) ∧
    (((95 ≤ c.pc ∧ c.pc ≤ 105) ∨ (162 ≤ c.pc ∧ c.pc ≤ 172)) → c.l "bs" < NPRIO) ∧
    (((97 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 103 ∨ (164 ≤ c.pc ∧ c.pc ≤ 167) ∨ c.pc = 170) → c.l "sq" < c.l "bs") ∧
    ((c.pc = 107 ∨ c.pc = 114) → c.l "lv" = g "qlv" (c.l "t")) ∧
    ((c.pc = 108) → g "qlv" (c.l "t") = c.l "p") ∧
    ((115 ≤ c.pc ∧ c.pc ≤ 124) → c.l "i" = c.l "q" * NPRIO + c.l "lv" ∧ c.l "lv" < NPRIO) ∧
    (((115 ≤ c.pc ∧ c.pc ≤ 118) ∨ c.pc = 120) → c.l "t" ∈ Q (c.l "i")) ∧
    (((116 ≤ c.pc ∧ c.pc ≤ 118) ∨ c.pc = 120) → c.l "pv" = g "qprev" (c.l "t")) ∧
    ((c.pc = 117 ∨ c.pc = 118 ∨ c.pc = 120) → c.l "nx" = g "qnext" (c.l "t")) ∧
    ((c.pc = 118) → c.l "pv" = 0) ∧
    ((c.pc = 120) → c.l "pv" ≠ 0) ∧
    ((c.pc = 119 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 124) → Gap (Q (c.l "i")) (c.l "pv") (c.l "nx")) ∧
    ((c.pc = 122) → c.l "nx" = 0) ∧
    ((c.pc = 124) → c.l "nx" ≠ 0) ∧
    ((c.pc = 27) → c.l "p" = 0) ∧
    ((c.pc = 28 ∨ c.pc = 36) → notFound g c ∨ found g c) ∧
    ((c.pc = 29) → notFound g c ∧ c.l "p" < NPRIO) ∧
    ((c.pc = 30) → notFound g c ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p") ∧
    ((c.pc = 31 ∨ c.pc = 32) → c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p" ∧ g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "p")) ∧
    ((c.pc = 32) → c.l "t" ≠ 0) ∧
    ((c.pc = 33) → c.l "t" ≠ 0 ∧ c.l "lvl" = c.l "p" ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "lvl")) ∧
    ((c.pc = 34) → found g c) ∧
    ((c.pc = 35) → c.l "t" = 0 ∧ c.l "p" < NPRIO ∧ emptyBelow g (c.l "q") (c.l "p" + 1)) ∧
    ((c.pc = 37) → c.l "t" = 0 ∨ found g c) ∧
    ((c.pc = 38) → found g c) ∧
    ((c.pc = 39) → found g c ∧ c.l "nx" = g "qnext" (c.l "t")) ∧
    ((c.pc = 40 ∨ c.pc = 41) → g "qhead" (c.l "i") = c.l "nx") ∧
    ((c.pc = 41) → c.l "nx" ≠ 0) ∧
    ((c.pc = 40 ∨ c.pc = 41) → c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ c.l "lvl" < NPRIO) ∧
    ((40 ≤ c.pc ∧ c.pc ≤ 43) → g "qof" (c.l "t") = c.l "q" + 1) ∧
    (((40 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 46) → c.l "t" ≠ 0) ∧
    ((c.pc = 47) → c.l "old" = RUNNABLE) ∧
    ((c.pc = 168 ∨ (173 ≤ c.pc ∧ c.pc ≤ 185)) → c.l "p" < NPRIO) ∧
    (((174 ≤ c.pc ∧ c.pc ≤ 185) ∨ (126 ≤ c.pc ∧ c.pc ≤ 143)) → c.l "i" = c.l "q" * NPRIO + c.l "p") ∧
    (((175 ≤ c.pc ∧ c.pc ≤ 185) ∨ (127 ≤ c.pc ∧ c.pc ≤ 136)) → g "qnext" (c.l "t") = 0) ∧
    ((c.pc = 176 ∨ c.pc = 128) → c.l "hh" = g "qhead" (c.l "i")) ∧
    ((c.pc = 177 ∨ c.pc = 178 ∨ c.pc = 129 ∨ c.pc = 130) → g "qhead" (c.l "i") = 0) ∧
    ((c.pc = 178 ∨ c.pc = 130) → g "qprev" (c.l "t") = 0) ∧
    (((180 ≤ c.pc ∧ c.pc ≤ 182) ∨ (132 ≤ c.pc ∧ c.pc ≤ 134)) → g "qhead" (c.l "i") ≠ 0) ∧
    ((c.pc = 181 ∨ c.pc = 182 ∨ c.pc = 133 ∨ c.pc = 134) → c.l "tl" = g "qtail" (c.l "i")) ∧
    ((c.pc = 182 ∨ c.pc = 134) → g "qprev" (c.l "t") = c.l "tl") ∧
    ((c.pc = 179 ∨ (183 ≤ c.pc ∧ c.pc ≤ 185) ∨ c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 143)) → (Q (c.l "i")).getLast? = some (c.l "t")) ∧
    ((c.pc = 185 ∨ (137 ≤ c.pc ∧ c.pc ≤ 143)) → g "qlv" (c.l "t") = c.l "p") := by
  constructor
  · intro h
    exact ⟨h.dead, h.t4, h.t5, h.t63, h.mode3, h.m17, h.m6, h.m55, h.m59, h.m64, h.selfM, h.self1, h.self0, h.selfB, h.mode150, h.bp13, h.plB, h.pRq, h.t151, h.tEnq, h.tRun, h.on88, h.ofRq, h.ofEnq, h.bsB, h.sqB, h.lv107, h.same, h.iRm, h.inRm, h.pvRm, h.nxRm, h.pv118, h.pv120, h.gap, h.nx122, h.nx124, h.p27, h.s21, h.s22, h.s23, h.s24, h.s25, h.s26, h.s27, h.s28, h.s30, h.s31, h.s32, h.nx40, h.nx41, h.iPop, h.ofPop, h.tPop, h.old47, h.pIns, h.iIns, h.next0, h.hh, h.head0, h.prev0, h.headNe, h.tl, h.prevTl, h.last, h.lvIns⟩
  · rintro ⟨hd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64⟩
    exact ⟨hd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64⟩

/-! ## Roles -/

theorem NPRIO_pos : 0 < NPRIO := by decide

/-- Indices of distinct (queue, level) pairs are distinct. -/
theorem idx_inj {q p q' p' : Nat} (hp : p < NPRIO) (hp' : p' < NPRIO)
    (h : q * NPRIO + p = q' * NPRIO + p') : q = q' ∧ p = p' := by
  unfold NPRIO at *; omega

theorem own_t {c : Cpu} {τ : Nat} (h : own c τ) : c.l "t" = τ := by
  unfold own arr popped run pre enq at h
  rcases h with h | h | h | h | h <;> exact h.1

theorem own_pc {c : Cpu} {τ : Nat} (h : own c τ) :
    (11 ≤ c.pc ∧ c.pc ≤ 15) ∨ c.pc = 17 ∨ (40 ≤ c.pc ∧ c.pc ≤ 57) ∨ c.pc = 60 ∨ c.pc = 61 ∨
    (63 ≤ c.pc ∧ c.pc ≤ 73) ∨ (149 ≤ c.pc ∧ c.pc ≤ 185) := by
  unfold own arr popped run pre enq at h; omega

theorem insDone_own {c : Cpu} {τ : Nat} (h : insDone c τ) : own c τ :=
  Or.inr (Or.inr (Or.inr (Or.inr
    ⟨h.1, by unfold insDone at h; omega, by unfold insDone at h; omega⟩)))

theorem moving_not_own {c : Cpu} {τ τ' : Nat} (h : moving c τ) : ¬ own c τ' := by
  intro ho; have := own_pc ho; unfold moving at h; omega

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega

/-- Mutual exclusion per queue, from the lock invariant. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hq : (s.cpu c).l "q" = (s.cpu c').l "q") : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.2.1 c).2.2 hc
    have h2 := (h.2.1 c').2.2 hc'
    have := h.2.2 c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hq
    rw [hq] at h1
    exact absurd (h1.trans h2.symm) this

/-! ## One CPU changes -/

/-- No CPU plays a role after CPU `k` changed, so none did before,
if `k` kept the role it had. -/
theorem no_upd {s : Sys n} {k : Fin n} {c' : Cpu} {P : Cpu → Prop}
    (h : ∀ c, ¬ P (upd s.cpu k c' c)) (hk : P (s.cpu k) → P c') : ∀ c, ¬ P (s.cpu c) := by
  intro c hc; by_cases hck : c = k
  · subst hck; exact h c (by simp only [upd_same]; exact hk hc)
  · exact h c (by simp only [upd_ne _ _ _ _ hck]; exact hc)

theorem ex_upd {s : Sys n} {k : Fin n} {c' : Cpu} {P : Cpu → Prop}
    (h : ∃ c, P (s.cpu c)) (hk : P (s.cpu k) → P c') : ∃ c, P (upd s.cpu k c' c) := by
  obtain ⟨c, hc⟩ := h; refine ⟨c, ?_⟩; by_cases hck : c = k
  · subst hck; simp only [upd_same]; exact hk hc
  · simp only [upd_ne _ _ _ _ hck]; exact hc

/-- A fact of every CPU after CPU `k` changed. -/
theorem all_upd {s : Sys n} {k : Fin n} {c' : Cpu} {P : Cpu → Prop}
    (h : ∀ c, P (s.cpu c)) (hk : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simp only [upd_same]; exact hk
  · simp only [upd_ne _ _ _ _ hck]; exact h c

theorem ids_upd {s : Sys n} (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val)
    (hid : c'.id = (s.cpu k).id) : ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [hid, h]
  · simp [hck, h]

/-- The lock invariant survives a step that leaves the lock words alone
and keeps `k`'s ticket, if any. -/
theorem LockInv.local {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : LockInv s)
    (hg : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∧ g' "lk_next" q = s.g "lk_next" q)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' →
      holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q") :
    LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · show g' "lk_owner" q ≤ g' "lk_next" q
    rw [(hg q).1, (hg q).2]; exact h1 q
  · by_cases hck : c = k
    · subst hck; show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
      simp only [upd_same, (hg _).1, (hg _).2]; exact hlk
    · show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
      simp only [upd_ne _ _ _ _ hck, (hg _).1, (hg _).2]; exact h2 c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk]; exact h3 _ c'' hne hk hc'' (hqq ▸ hq)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc''
      rw [htk]; exact h3 c _ hne hc hk (hqq ▸ hq)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact h3 c c'' hne hc hc'' hq

theorem Nxt_cpu {s : Sys n} {f : Fin n → Cpu} (a b : Nat) :
    Nxt { s with g := s.g, cpu := f } a b ↔ Nxt s a b := Iff.rfl

/-- A list's threads are not 0. -/
theorem QOK.ne_zero {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) {i τ : Nat}
    (hm : τ ∈ Q i) : τ ≠ 0 := (h.chain i).mem_ne_zero hm

/-- The list facts survive a step that changes only CPU `k`, if `k`'s
roles are unchanged. -/
theorem QOK.local {s : Sys n} {Q : Nat → List Nat} (k : Fin n) (c' : Cpu) (h : QOK s Q)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hpop : ∀ τ, popped c' τ ↔ popped (s.cpu k) τ)
    (hmov : ∀ τ, moving c' τ ↔ moving (s.cpu k) τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hcpu : CpuOK s.g Q c') :
    QOK { s with cpu := upd s.cpu k c' } Q where
  chain := fun i => (h.chain i).congr_on fun a _ b => (Nxt_cpu a b).symm
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hns => h.tail i a hl (no_upd (P := fun c => stale c i) hns (hstale i))
  mirror := fun i l1 b l2 e hns =>
    h.mirror i l1 b l2 e (no_upd (P := fun c => prevStale c b) hns
      (hprev b (h.ne_zero (i := i) (by rw [e]; simp))))
  memOf := fun q p τ hp hm hns => h.memOf q p τ hp hm (no_upd (P := fun c => linking c τ) hns (hlink τ))
  ofMem := fun τ h0 hns => h.ofMem τ h0 (no_upd (P := fun c => unlinked c τ) hns (hunl τ))
  memS := fun i τ hm hni => by
    obtain ⟨hs, hno⟩ := h.memS i τ hm (no_upd (P := fun c => insDone c τ) hni (hins τ))
    exact ⟨hs, fun c hc => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hno c ((hown τ).1 hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc⟩
  runQ := fun τ hs => by
    rcases h.runQ τ hs with hm | hc | hc
    · exact Or.inl hm
    · exact Or.inr (Or.inl (ex_upd (P := fun c => popped c τ) hc (hpop τ).2))
    · exact Or.inr (Or.inr (ex_upd (P := fun c => moving c τ) hc (hmov τ).2))
  ownNQ := fun c τ i ho hni => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at ho hni
      exact h.ownNQ c τ i ((hown τ).1 ho) (fun hi => hni (hins τ hi))
    · simp only [upd_ne _ _ _ _ hck] at ho hni; exact h.ownNQ c τ i ho hni
  movNQ := fun c τ i hm => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hm; exact h.movNQ c τ i ((hmov τ).1 hm)
    · simp only [upd_ne _ _ _ _ hck] at hm; exact h.movNQ c τ i hm
  cpus := all_upd (P := fun c => CpuOK s.g Q c) h.cpus hcpu

theorem movU_upd {s : Sys n} (k : Fin n) (c' : Cpu)
    (h : ∀ c c' τ, moving (s.cpu c) τ → moving (s.cpu c') τ → c = c')
    (hmov : ∀ τ, moving c' τ ↔ moving (s.cpu k) τ) :
    ∀ c c'' τ, moving (upd s.cpu k c' c) τ → moving (upd s.cpu k c' c'') τ → c = c'' := by
  intro c c'' τ h1 h2
  by_cases hck : c = k <;> by_cases hck' : c'' = k
  · exact hck.trans hck'.symm
  · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
    exact h _ _ τ ((hmov τ).1 h1) h2
  · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
    exact h _ _ τ h1 ((hmov τ).1 h2)
  · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h _ _ τ h1 h2

/-- A step that changes only CPU `k`, leaving the globals alone and
`k`'s roles as they were. -/
theorem Inv.local {s : Sys n} (k : Fin n) (c' : Cpu) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hpop : ∀ τ, popped c' τ ↔ popped (s.cpu k) τ)
    (hmov : ∀ τ, moving c' τ ↔ moving (s.cpu k) τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' →
      holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hrole : RoleOK s.g c')
    (hcpu : ∀ Q, QOK s Q → CpuOK s.g Q c') :
    Inv { s with cpu := upd s.cpu k c' } := by
  obtain ⟨Q, hQ⟩ := h.q
  refine ⟨ids_upd k c' h.ids hid, LockInv.local k c' s.g h.lock (fun _ => ⟨rfl, rfl⟩) hlk hhold,
          all_upd (P := fun c => RoleOK s.g c) h.roles hrole, fun τ hs => ?_, fun c c'' τ h1 h2 => ?_,
          fun c c'' τ h1 h2 => ?_, fun c c'' τ h1 h2 => ?_, h.prio, Q,
          hQ.local k c' hown hpop hmov hins hstale hprev hlink hunl (hcpu Q hQ)⟩
  · exact ex_upd (P := fun c => own c τ) (h.actO τ hs) (hown τ).2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · subst hck; subst hck'; simp only [upd_same] at h1 h2; exact moving_not_own h1 h2
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.movO _ _ τ ((hmov τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.movO _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movO _ _ τ h1 h2
  · exact movU_upd k c' h.movU hmov c c'' τ h1 h2

/-! ## Who can excuse a clause

Each role that excuses a clause is played inside a lock section, of
the queue the excused word belongs to. So the holder of a queue's
lock excuses alone. -/

theorem emptyBelow_succ {g : Store} {q p : Nat} (h : emptyBelow g q p)
    (h0 : g "qhead" (q * NPRIO + p) = 0) : emptyBelow g q (p + 1) := by
  intro p' hp'
  by_cases e : p' = p
  · subst e; exact h0
  · exact h p' (by omega)

theorem unlinked_q {g : Store} {Q : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g Q c)
    (hu : unlinked c τ) : inCrit c ∧ g "qof" τ = c.l "q" + 1 := by
  obtain ⟨e, hu⟩ := hu; subst e
  refine ⟨by unfold inCrit; omega, ?_⟩
  rcases hu with hu | hu | hu
  · exact hc.ofPop hu
  · exact hc.ofRq (by omega)
  · exact hc.ofEnq (by omega)

/-- The holder of the lock of the queue `τ` names is the only CPU
that can have `τ` off its list with `qof` still set. -/
theorem Inv.not_unlinked {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q)
    {k : Fin n} {τ : Nat} (hk : inCrit (s.cpu k))
    (hof : s.g "qof" τ = (s.cpu k).l "q" + 1) (hnk : ¬ unlinked (s.cpu k) τ) :
    ∀ c, ¬ unlinked (s.cpu c) τ := by
  intro c hu
  obtain ⟨hc, e⟩ := unlinked_q (hQ.cpus c) hu
  have : c = k := h.lock.mutex c k hc hk (by omega)
  subst this; exact hnk hu

/-! ## Evaluating a step -/

/-- The simp set that evaluates one step of `prog` at a known pc. -/
macro "step_simp" hp:ident : tactic =>
  `(tactic| simp [step, prog_eq, $hp:ident, execInstr, Expr.eval, Ref.eval, Cond.eval,
                  Ref.at, Ref.scalar])

/-- A step that changes only `k`'s locals or pc and no role: every
obligation of `Inv.local` is discharged by evaluation at the pc. -/
macro "local_step" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      rotate_right 1
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, upd_apply]) <;>
          first | omega | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · intro Q hQ
        have hf := hQ.cpus $k
        (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hf ⊢) <;>
          first | exact hf | omega | (split <;> omega) | (simp_all; done)))

/-- `local_step` at a branch, with the branch's condition. -/
macro "local_step'" k:ident h:ident hp:ident hc:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, $hc:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, $hc:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, $hc:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, $hc:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, $hc:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, $hc:ident, upd_apply]
      rotate_right 1
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, $hc:ident, upd_apply]) <;>
          first | omega | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, $hc:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · intro Q hQ
        have hf := hQ.cpus $k
        (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, $hc:ident, upd_apply] at hf ⊢) <;>
          first | exact hf | omega | (split <;> omega) | (simp_all; done)))

/-- `local_step` leaving three goals: `own` kept, the state words by
role, and `CpuOK` at the new pc. -/
macro "local_step3" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      rotate_right 1))

/-- `local_step3` at a branch. -/
macro "local_step3'" k:ident h:ident hp:ident hc:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, $hc:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, $hc:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, $hc:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, $hc:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, $hc:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, $hc:ident, upd_apply]
      rotate_right 1))

/-- `local_step` leaving `CpuOK` at the new pc, evaluated, with the
old pc's clauses as `hf`. -/
macro "local_step1" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      rotate_right 1
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, upd_apply]) <;>
          first | omega | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      intro Q hQ
      have hf := hQ.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hf ⊢))

/-- `local_step1` at a branch. -/
macro "local_step1'" k:ident h:ident hp:ident hc:ident : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, $hc:ident, upd_apply] at hk
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rotate_left 1
      · intro τ; (simp [popped, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, $hc:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, $hc:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, $hc:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, $hc:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, $hc:ident, upd_apply]
      rotate_right 1
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, $hc:ident, upd_apply]) <;>
          first | omega | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, $hc:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done) | (intros; omega) |
            (refine ⟨?_, ?_⟩ <;> intros <;> omega)
      intro Q hQ
      have hf := hQ.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, $hc:ident, upd_apply] at hf ⊢))

end Scheduler.RunQueue3
