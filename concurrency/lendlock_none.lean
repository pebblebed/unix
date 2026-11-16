-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_tso
import concurrency.lendlock_quiet
import concurrency.lendlock_cand

/-!
# concurrency/lendlock_none.lean

When a release leaves nobody enrolled, of concurrency/lendlock.lean's
listing (PLAN.md, "G8f"). A release that reads no turnstile at its
lock (260), or pops the lock's last sleeper (282), or whose second
scan of the level heads finds none (315) lends to nobody, and leaves
its lock's record lending to nobody with the chain let go. That no
thread is then enrolled on the lock is what concurrency/
lendlock_busy.lean needs of the queue, and what
concurrency/lend_walk2_lends.lean's program read from its scan of the
threads. Of every state the listing reaches on at most four CPUs
(`n + n ≤ 8`), under SC.

  `enrolled_queued`  while a release holds its lock's chain and has
                     no thread of the queue in hand (before its
                     pop's scan, 261 and 262; from its clear of the
                     popped thread's `on` word, 280 to 343): a
                     thread enrolled on the lock means the lock
                     names a turnstile, one of whose level heads is
                     a thread
  `none_at`          so a lock that then names no turnstile has
                     nobody enrolled
  `lts_gone`         past the pop of the last sleeper (284 to 286)
                     the lock names no turnstile
  `scan_finds`       the release's second scan (302 to 314) found a
                     level, or nobody is enrolled on the lock

`enrolled_queued` is read across the view (concurrency/
lendlock_view_step.lean): turnstile2_inv.lean's `onMem` of the state
seen, whose excuses are agents inside a chain section on the lock,
so the releaser's own (concurrency/lendlock_tso.lean's `role_back`,
`Chains.one`), which stand outside those windows at these pcs
(`phi_quiet`).

`scan_finds` needs the scan's loop invariant, which neither the
first invariant nor the view has (turnstile2.lean's program has no
such scan; lendlock_tso_scan.lean says which turnstile it reads and
not what it has read): the levels below `q` are empty (`EInv`, a
layer of five clauses). It holds across another CPU's store to a
level head because that head is not this lock's turnstile's: the
footprint of concurrency/lendlock_tso.lean (`footprint`, `apartAcc`).
PLAN.md's G8e proves the same of both scans for its own theorems;
this is the part the cover needs, proved here so that nothing of this
grain rests on a module not yet in.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.Turnstile2 (unlinked enrolling priStale lagging member)

variable {n : Nat} {s : Sys n}

/-! ## A thread enrolled on a lock a release holds is queued -/

/-- turnstile2_export.lean's lagging pcs. -/
abbrev lagP (q : Nat) : Prop := (18 ≤ q ∧ q ≤ 34) ∨ q = 64 ∨ (66 ≤ q ∧ q ≤ 70) ∨ (107 ≤ q ∧ q ≤ 121)

def lagB (q : Nat) : Bool := decide (lagP q)

theorem phi_quietB : ∀ p, p < 351 → (p = 261 ∨ p = 262 ∨ (280 ≤ p ∧ p ≤ 343)) →
    lagB (phiA p) = false ∧ lagB (phiM0 p) = false ∧ hopOldB p = false := by
  decide +kernel

/-- At these pcs of a release neither agent of its CPU is at a
lagging pc, and the CPU is in no hop. -/
theorem phi_quiet {p : Nat} (hN : p < 351) (hp : p = 261 ∨ p = 262 ∨ (280 ≤ p ∧ p ≤ 343)) :
    ¬ lagP (phiA p) ∧ ¬ lagP (phiM0 p) ∧ ¬ hopOldP p := by
  obtain ⟨a1, a2, a3⟩ := phi_quietB p hN hp
  refine ⟨of_decide_eq_false a1, of_decide_eq_false a2, fun hh => ?_⟩
  rw [hopOldB_true.2 hh] at a3
  exact absurd a3 (by simp)

theorem phiA_last : ∀ p, p < 351 → 284 ≤ p → p ≤ 286 → 75 ≤ phiA p ∧ phiA p ≤ 77 := by
  decide +kernel

/-- **A thread enrolled on a lock whose chain a release holds, with
no thread of the queue in hand, is queued**: the lock names a
turnstile, and one of its level heads is a thread. -/
theorem enrolled_queued (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) {τ : Nat} (k : Fin n)
    (hon : s.g "on" τ = (s.cpu k).l "l")
    (hk : (s.cpu k).pc = 261 ∨ (s.cpu k).pc = 262 ∨
      (280 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343)) :
    s.g "lts" ((s.cpu k).l "l") ≠ 0 ∧
      ∃ p, p < 4 ∧ s.g "head" (s.g "lts" ((s.cpu k).l "l") * 4 + p) ≠ 0 := by
  obtain ⟨S, W, hs⟩ := seen hn h
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hs.inv.cpu k).relL (by omega)).2
  have hk' : Holds (s.cpu k) ((s.cpu k).l "l") :=
    relHolds (show 248 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343 by omega)
  obtain ⟨q1, q2, q3⟩ := phi_quiet (p := (s.cpu k).pc) (by omega) hk
  have hon2 : S.g "on" τ = (s.cpu k).l "l" := by rw [g_on hs]; exact hon
  have noex : ∀ c, ¬ (unlinked (S.cpu c) τ ∨ enrolling (S.cpu c) τ ∨ priStale (S.cpu c) τ) := by
    intro c hx
    obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on hn hs.reach hon2 hx
    have hcr := Concurrency.Turnstile2.inCrit_of_lagging hlag
    rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hh := role_back hs (Or.inl rfl) hcr
      rw [e] at hh
      have ejk : j = k := hs.inv.chains.one j k _ hh hk'
      subst ejk
      have hl : lagP (S.cpu (aI j)).pc := hlag
      rw [apc hs] at hl
      exact q1 hl
    · have hh := role_back hs (Or.inr rfl) hcr
      rw [e] at hh
      have ejk : j = k := hs.inv.chains.one j k _ hh hk'
      subst ejk
      have hl : lagP (S.cpu (mI j)).pc := hlag
      rw [(hs.rel.cpu j).mpc] at hl
      simp only [phiM, q3, false_and, ↓reduceIte] at hl
      exact q2 hl
  obtain ⟨h1, h2, -⟩ := hs.lists.onMem τ (by rw [hon2]; exact hl0)
    (fun c hc => noex c (Or.inl hc)) (fun c hc => noex c (Or.inr (Or.inl hc)))
  rw [hon2] at h1 h2
  obtain ⟨p, hp, hm⟩ := h2
  have hch := hs.lists.chain (S.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + p)
  have hne : S.g "head" (S.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + p) ≠ 0 := by
    intro e0
    rw [e0] at hch
    rw [hch.zero] at hm
    exact absurd hm (by simp)
  rw [g_lts hs] at h1
  rw [hs.rel.mem.lw "head" (by decide), g_lts hs] at hne
  exact ⟨h1, p, hp, hne⟩

/-- **Nobody is enrolled on a lock that names no turnstile**, its
chain held by a release with no thread of the queue in hand. -/
theorem none_at (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (k : Fin n)
    (hk : (s.cpu k).pc = 261 ∨ (s.cpu k).pc = 262 ∨
      (280 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343))
    (hz : s.g "lts" ((s.cpu k).l "l") = 0) : ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" :=
  fun _ hon => (enrolled_queued hn h k hon hk).1 hz

/-- Past the pop of its last sleeper the lock names no turnstile. -/
theorem lts_gone (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (k : Fin n) (hk : 284 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 286) :
    s.g "lts" ((s.cpu k).l "l") = 0 := by
  obtain ⟨S, W, hs⟩ := seen hn h
  have hp := phiA_last _ (by omega) hk.1 hk.2
  have := (hs.cpu (aI k)).ltsGone (by rw [apc hs]; omega)
  rw [a_l hs (lA_of (by omega)), g_lts hs] at this
  exact this

/-! ## The release's second scan: the levels below `q` are empty -/

/-- The per-CPU clauses of the release's second scan. -/
structure ECpu (g : Store) (c : Cpu) : Prop where
  /-- The scan has found no level yet. -/
  e4 : ((302 ≤ c.pc ∧ c.pc ≤ 309) ∨ (312 ≤ c.pc ∧ c.pc ≤ 314)) → c.l "p" = 4
  eq : ((307 ≤ c.pc ∧ c.pc ≤ 309) ∨ (312 ≤ c.pc ∧ c.pc ≤ 314)) → c.l "q" ≤ 4
  /-- The levels below `q` are empty. -/
  eb : ((307 ≤ c.pc ∧ c.pc ≤ 309) ∨ (312 ≤ c.pc ∧ c.pc ≤ 314)) → ∀ j, j < c.l "q" →
    g "head" (c.l "tq" * 4 + j) = 0
  eh : c.pc = 309 → c.l "h" = g "head" (c.l "tq" * 4 + c.l "q")
  ez : (312 ≤ c.pc ∧ c.pc ≤ 313) → c.l "q" < 4 ∧ g "head" (c.l "tq" * 4 + c.l "q") = 0
  /-- The scan is over: a level was found, or the lock names no
  turnstile, or every level of its turnstile is empty. -/
  ed : (c.pc = 304 ∨ c.pc = 311 ∨ c.pc = 315) → c.l "p" < 4 ∨ g "lts" (c.l "l") = 0 ∨ ∀ j, j < 4 →
    g "head" (g "lts" (c.l "l") * 4 + j) = 0

/-- **The scan's invariant.** -/
def EInv (s : Sys n) : Prop := ∀ c, ECpu s.g (s.cpu c)

def sne4 (p : Nat) : Bool := rg 302 309 p || rg 312 314 p
def sneq (p : Nat) : Bool := rg 307 309 p || rg 312 314 p
def sneb (p : Nat) : Bool := rg 307 309 p || rg 312 314 p
def sneh (p : Nat) : Bool := p == 309
def snez (p : Nat) : Bool := rg 312 313 p
def sned (p : Nat) : Bool := p == 304 || p == 311 || p == 315

/-- The instruction writes no level head and no `lts` word, brings
its CPU into no clause's range, and assigns no local a clause it
stays in reads. -/
def snOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "head" && ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    stayOK sne4 ["p"] p q ins.def? &&
    stayOK sneq ["q"] p q ins.def? &&
    stayOK sneb ["q", "tq"] p q ins.def? &&
    stayOK sneh ["h", "tq", "q"] p q ins.def? &&
    stayOK snez ["q", "tq"] p q ins.def? &&
    stayOK sned ["p", "l"] p q ins.def?

def snPcs : List Nat := [66, 73, 197, 208, 272, 283, 301, 303, 306, 307, 308, 309, 310, 313]

set_option maxRecDepth 100000 in
theorem tblSn : allPcs progL.1 351 (fun p => snPcs.contains p) snOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the check. -/
theorem ECpu.keep {g : Store} {c c' : Cpu} {d : Option String}
    (h : ECpu g c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK sne4 ["p"] c.pc c'.pc d &&
      stayOK sneq ["q"] c.pc c'.pc d &&
      stayOK sneb ["q", "tq"] c.pc c'.pc d &&
      stayOK sneh ["h", "tq", "q"] c.pc c'.pc d &&
      stayOK snez ["q", "tq"] c.pc c'.pc d &&
      stayOK sned ["p", "l"] c.pc c'.pc d) = true) : ECpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := sne4) k1
      (by simp only [sne4, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [sne4, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "p" (by simp))]
    exact h.e4 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneq) k2
      (by simp only [sneq, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [sneq, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp))]
    exact h.eq (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneb) k3
      (by simp only [sneb, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [sneb, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp)), hl _ (a2 "tq" (by simp))]
    exact h.eb (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneh) k4
      (by simp only [sneh, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [sneh, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "h" (by simp)), hl _ (a2 "tq" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.eh (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := snez) k5
      (by simp only [snez, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [snez, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp)), hl _ (a2 "tq" (by simp))]
    exact h.ez (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sned) k6
      (by simp only [sned, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [sned, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "p" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.ed (by omega)

theorem ECpu.congr {g g' : Store} {c : Cpu} (h : ECpu g c) (h1 : g' "head" = g "head")
    (h2 : g' "lts" = g "lts") : ECpu g' c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨a1, a2, by rw [h1]; exact a3, by rw [h1]; exact a4, by rw [h1]; exact a5,
    by rw [h1, h2]; exact a6⟩

/-- The scanning CPU claims the level heads of the turnstile it
scans (concurrency/lendlock_tso.lean's `NFL`). -/
theorem scan_claims {g : Store} {c : Cpu} (hS : ScanCpu g c) (hp : 305 ≤ c.pc ∧ c.pc ≤ 314)
    {j : Nat} (hj : j < 4) : NFL n g c "head" (c.l "tq" * 4 + j) := by
  have e : (c.l "tq" * 4 + j) / Concurrency.Turnstile2.NPRIO = c.l "tq" := by
    show (c.l "tq" * 4 + j) / 4 = c.l "tq"; omega
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨c.l "l", scan_holds_r (by omega), ?_, ?_⟩⟩)))
  · rw [e]; exact (hS.rq (by omega)).symm
  · rw [e]; exact hS.rz hp

theorem done_claims {g : Store} {c : Cpu} (hp : c.pc = 304 ∨ c.pc = 311 ∨ c.pc = 315)
    (h0 : g "lts" (c.l "l") ≠ 0) {j : Nat} (hj : j < 4) :
    NFL n g c "head" (g "lts" (c.l "l") * 4 + j) := by
  have e : (g "lts" (c.l "l") * 4 + j) / Concurrency.Turnstile2.NPRIO = g "lts" (c.l "l") := by
    show (g "lts" (c.l "l") * 4 + j) / 4 = g "lts" (c.l "l"); omega
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨c.l "l",
    relHolds (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega), ?_, ?_⟩⟩)))
  · rw [e]
  · rw [e]; exact h0

/-- Another CPU's clauses across a store to a level head it does not
claim. -/
theorem ECpu.frameH {g : Store} {c : Cpu} {i v : Nat} (h : ECpu g c) (hS : ScanCpu g c)
    (hnc : ¬ NFL n g c "head" i) : ECpu (g.set "head" i v) c := by
  have hne : ∀ x, NFL n g c "head" x → (g.set "head" i v) "head" x = g "head" x := fun x hx => by
    have : x ≠ i := fun e => hnc (e ▸ hx)
    simp [Store.set_def, this]
  have hl : (g.set "head" i v) "lts" = g "lts" := by funext y; simp [Store.set_def]
  refine ⟨h.e4, h.eq, fun hq j hj => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · have hq4 := h.eq hq
    rw [hne _ (scan_claims hS (by omega) (by omega))]; exact h.eb hq j hj
  · have hq4 := hS.rqp (by omega)
    have hp4 := hS.rp (by omega)
    rw [hne _ (scan_claims hS (by omega) (by unfold NPRIO Concurrency.Lend.NPRIO at hp4; omega))]
    exact h.eh hq
  · have hz := h.ez hq
    rw [hne _ (scan_claims hS (by omega) hz.1)]; exact hz
  · rw [hl]
    rcases h.ed hq with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · by_cases h0 : g "lts" (c.l "l") = 0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr fun j hj => by rw [hne _ (done_claims hq h0 hj)]; exact a j hj)

/-- Another CPU's clauses across a store to the `lts` word of a lock
whose chain it does not hold. -/
theorem ECpu.frameL {g : Store} {c : Cpu} {b v : Nat} (h : ECpu g c)
    (hne : ∀ b', Holds c b' → b' ≠ b) : ECpu (g.set "lts" b v) c := by
  have hh : (g.set "lts" b v) "head" = g "head" := by funext y; simp [Store.set_def]
  refine ⟨h.e4, h.eq, by rw [hh]; exact h.eb, by rw [hh]; exact h.eh, by rw [hh]; exact h.ez,
    fun hq => ?_⟩
  have := hne _ (relHolds (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega))
  rw [hh]
  simp only [Store.set_def, true_and, this, ↓reduceIte]
  exact h.ed hq

/-- The same of a step that writes no level head and no `lts` word. -/
theorem EInv.loc (hE : EInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "head" = s.g "head") (h2 : g' "lts" = s.g "lts") (hk : ECpu s.g c') :
    EInv { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  intro c
  show ECpu g' (upd s.cpu k c' c)
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hk.congr h1 h2
  · rw [upd_ne _ _ _ _ e]; exact (hE c).congr h1 h2

theorem neutral_e {k : Fin n} {v : Nat} {ins : Instr} (hE : EInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : snOK (s.cpu k).pc ins = true) :
    EInv (step prog s k v) := by
  simp only [snOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hE.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    ((hE k).keep (Wait.exec_id s.g (s.cpu k) v ins) (exec_frame _ _ _ _)
      (by simpa only [Bool.and_eq_true] using hq'))

theorem p73 : prog[73]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "self")) := by rw [progL.2]; rfl
theorem p197 : prog[197]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p208 : prog[208]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "o")) := by rw [progL.2]; rfl
theorem p272 : prog[272]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl

/-- A store to a level head: no other CPU claims the word
(concurrency/lendlock_tso.lean's `footprint`), and the storing CPU is
in no scan before or after. -/
theorem e_head (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (hE : EInv s) {k : Fin n} {v : Nat} {a e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "head" a) e))
    (ho : (s.cpu k).pc < 300) : EInv (step prog s k v) := by
  have hS := sinv_reach hr
  rw [step_plain hi rfl]
  intro c
  show ECpu (s.g.set "head" (a.eval (s.cpu k)) (e.eval (s.cpu k)))
    (upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } c)
  by_cases ec : c = k
  · subst ec; rw [upd_same]
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ <;>
      (exfalso; dsimp only at hq; omega)
  · rw [upd_ne _ _ _ _ ec]
    exact (hE c).frameH (hS c) ((footprint hn).apartAcc s hr k c (Ne.symm ec) _ _ hi rfl
      (show protW "head" by unfold protW; decide))

/-- A store to a lock's `lts` word, by a holder of its chain. -/
theorem e_lts (hI : Inv s) (hE : EInv s) {k : Fin n} {v : Nat} {e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "lts" (.var "l")) e))
    (hk : Holds (s.cpu k) ((s.cpu k).l "l")) (ho : (s.cpu k).pc < 300) :
    EInv (step prog s k v) := by
  rw [step_plain hi rfl]
  intro c
  show ECpu (s.g.set "lts" ((s.cpu k).l "l") (e.eval (s.cpu k)))
    (upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } c)
  by_cases ec : c = k
  · subst ec; rw [upd_same]
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ <;>
      (exfalso; dsimp only at hq; omega)
  · rw [upd_ne _ _ _ _ ec]
    exact (hE c).frameL fun b' hb' => holds_ne hI ec hb' hk

/-! ### The scan's own steps -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, each goal once: out of
force, or carried from the old pc's; what is left, in the order of
the fields, is what the step brings into force. -/
macro "ek " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).e4 (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eq (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eb (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eh (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).ez (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).ed (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left))

set_option hygiene false in
macro "eloc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hE.loc k rfl rfl ?_
  ek $hp))

set_option hygiene false in
macro "earm " hp:ident : tactic => `(tactic| (
  refine hE.loc k rfl rfl ?_
  ek $hp))

theorem e_301 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 301) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- The lock names no turnstile: the scan is over. -/
theorem e_303 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 303) :
    EInv (step prog s k v) := by
  have hrq := (hS k).rq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
    intro _; right; left
    show s.g "lts" ((s.cpu k).l "l") = 0
    rw [← hrq]; simpa using hc
  · earm hp

theorem e_306 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 306) :
    EInv (step prog s k v) := by
  eloc hp
  · intro _; simp [upd_apply]
  · intro _ j hj; simp [upd_apply] at hj

/-- The scan's test: past the last level every level was empty. -/
theorem e_307 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 307) :
    EInv (step prog s k v) := by
  have hrq := (hS k).rq (by omega)
  have h4 := (hE k).e4 (by omega)
  have hb := (hE k).eb (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
  · earm hp
    intro _; right; right
    intro j hj
    have hge : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
    show s.g "head" (s.g "lts" ((s.cpu k).l "l") * 4 + j) = 0
    rw [← hrq]; exact hb j (by omega)

theorem e_308 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 308) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- A level read: empty, and the scan goes on; or found. -/
theorem e_309 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 309) :
    EInv (step prog s k v) := by
  have hqp := (hS k).rqp (by omega)
  have h4 := (hE k).e4 (by omega)
  have hh := (hE k).eh hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
  · earm hp
    intro _
    refine ⟨by show (s.cpu k).l "q" < 4; omega, ?_⟩
    show s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0
    rw [← hh]; simpa using hc

theorem e_310 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 310) :
    EInv (step prog s k v) := by
  have hqp := (hS k).rqp (by omega)
  have hp4 := (hS k).rp (by omega)
  unfold NPRIO Concurrency.Lend.NPRIO at hp4
  eloc hp
  intro _; left; simp [upd_apply]; omega

theorem e_313 (hS : SInv s) (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 313) :
    EInv (step prog s k v) := by
  have hz := (hE k).ez (by omega)
  have hb := (hE k).eb (by omega)
  eloc hp
  · intro _; simp [upd_apply]; omega
  · intro _ j hj
    simp only [upd_apply] at hj ⊢
    simp at hj ⊢
    by_cases e : j = (s.cpu k).l "q"
    · rw [e]; exact hz.2
    · exact hb j (by omega)

theorem einv_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (hE : EInv s) (k : Fin n) (v : Nat) : EInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hE
  have hN : (s.cpu k).pc < 351 := by omega
  have hI := inv_reach hr
  have hS := sinv_reach hr
  cases hx : snPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblSn hN hx
    rw [← progL.2] at hi
    exact neutral_e hE hi ho
  | true =>
    simp only [snPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact e_lts hI hE (by rw [hp]; exact p66)
        (outHolds (show (30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33) ∨
          (37 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 218) by omega)) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p73) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p197) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p208) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p272) (by omega)
    · exact e_lts hI hE (by rw [hp]; exact p283)
        (relHolds (show 248 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343 by omega)) (by omega)
    · exact e_301 hS hE k v hp
    · exact e_303 hS hE k v hp
    · exact e_306 hS hE k v hp
    · exact e_307 hS hE k v hp
    · exact e_308 hS hE k v hp
    · exact e_309 hS hE k v hp
    · exact e_310 hS hE k v hp
    · exact e_313 hS hE k v hp

theorem einv_init : EInv (init n) := fun c => by
  constructor <;> intro hq <;> simp [init] at hq

/-- **The scan's invariant, of every reachable state.** -/
theorem einv_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    EInv s := by
  induction h with
  | refl => exact einv_init
  | next i v hr ih => exact einv_step hn hr ih i v

/-- **The release's second scan found a level, or nobody is enrolled
on the lock.** At its test of what the scan answered (315): the level
is below NPRIO, so that the release lends; or no thread's `on` word
names the lock. -/
theorem scan_finds (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 315) :
    (s.cpu k).l "p" < 4 ∨ ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" := by
  rcases (einv_reach hn h k).ed (Or.inr (Or.inr hp)) with a | a | a
  · exact Or.inl a
  · exact Or.inr (none_at hn h k (by omega) a)
  · refine Or.inr (fun τ hon => ?_)
    obtain ⟨-, p, hp4, hne⟩ := enrolled_queued hn h k hon (by omega)
    exact hne (a p hp4)

/-- info: 'Concurrency.LendLock.enrolled_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_queued

/-- info: 'Concurrency.LendLock.einv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms einv_reach

/-- info: 'Concurrency.LendLock.scan_finds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_finds

end Concurrency.LendLock
