-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_lists

/-!
# concurrency/lendlock_flag.lean

The lock's flag past the fast path, of concurrency/lendlock.lean's
listing (PLAN.md, "G8b", (i) and (ii)): the second layer of its
invariant, on the first (concurrency/lendlock_step.lean) and the
view of its queue (concurrency/lendlock_view_step.lean). Of every
state the listing reaches on at most four CPUs, under SC:

* `waiters_flagged`: while a thread is enrolled on a lock (its `on`
  word names it), the lock's flag is set. So a release of that lock
  does not return by its fast path, which is what a walker's
  candidate needs (PLAN.md, "G8a", (i)).
* `flag_while_lends`: while a lock's record lends, its flag is set
  (lendlock.lean's header, (2): the clause the wake's last
  instruction keeps, and why `countmore` fails).

The invariant (`FInv`). Two facts of the words: a lock that names a
turnstile has its flag set (`wf`), and so has a lock whose record
lends (`lf`). And per CPU (`FlagCpu`): the release's clear of the
flag (341) is of a lock that names no turnstile and lends to nobody
(`ltsZ`, `inhZ1`), which it knows from `more`: 0 only if the lock
named no turnstile when the wake read it or the wake took its last
sleeper (`moreZ`; from the view at 260 and at 335, turnstile2_inv.
lean's `tsLoaded` and `more91`), and only if the record read after
the wake lent to nobody (`iRead`, `inhZ`); a walk that stands at a
lock not the walker's own stands at a flagged one (`hopFlag`: its
thread sleeps there); and which lock a record's index is (`tsBlk`,
`tsX`, `tsRel`).

Why each holds across another CPU's write is the chain: a word of
lock `b` (`lts`, `inh`, the flag's clear) is written by a holder of
`b`'s chain, and the clauses that read it are a holder's.

The method is lendlock_step.lean's with the clauses' carry a Bool
by hand (`fOK`, `tblF`: 327 of 351 instructions); the other 24 a
case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- The per-CPU clauses. -/
structure FlagCpu (g : Store) (c : Cpu) : Prop where
  /-- The record's index is the lock: the CPU's own in the block's
  lend_return and in the release, the lock stood at in the walk. -/
  tsBlk : (41 ≤ c.pc ∧ c.pc ≤ 49) → c.l "ts" = c.l "l"
  tsX : (109 ≤ c.pc ∧ c.pc ≤ 157) → c.l "ts" = c.l "x"
  tsRel : (250 ≤ c.pc ∧ c.pc ≤ 341) → c.l "ts" = c.l "l"
  /-- Sleepers remain: the wake said so. -/
  more1 : (301 ≤ c.pc ∧ c.pc ≤ 334) → c.l "more" = 1
  /-- The lock names no turnstile: none was found, or the clear is
  about to be made. -/
  ltsZ : ((261 ≤ c.pc ∧ c.pc ≤ 262) ∨ c.pc = 341) → g "lts" (c.l "l") = 0
  moreZ : (336 ≤ c.pc ∧ c.pc ≤ 340) → c.l "more" = 0 → g "lts" (c.l "l") = 0
  /-- The record as the wake's end read it. -/
  iRead : c.pc = 337 → c.l "i" = g "inh" (c.l "l")
  inhZ : (339 ≤ c.pc ∧ c.pc ≤ 340) → c.l "more" = 0 → g "inh" (c.l "l") = 0
  inhZ1 : c.pc = 341 → g "inh" (c.l "l") = 0
  /-- A lock the walk has hopped to is flagged. -/
  hopFlag : hopOldP c.pc → c.l "x" ≠ c.l "l" → g "waiters" (c.l "x") = 1

/-- **The flag's invariant.** -/
structure FInv (s : Sys n) : Prop where
  wf : ∀ l, s.g "lts" l ≠ 0 → s.g "waiters" l = 1
  lf : ∀ l, s.g "inh" l ≠ 0 → s.g "waiters" l = 1
  cpu : ∀ c, FlagCpu s.g (s.cpu c)

/-! ## The table -/

def hopStay (p q : Nat) (d : Option String) : Bool :=
  !hopOldB q || (hopOldB p && d != some "x" && d != some "l")

/-- The instruction writes none of the three words and brings its
CPU into no clause's range, nor assigns a local a clause reads. -/
def fOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lts" && ins.keepsW "waiters" && ins.keepsW "inh" &&
  (ins.nextPcs p).all fun q =>
    stayOK (rg 41 49) ["ts", "l"] p q ins.def? && stayOK (rg 109 157) ["ts", "x"] p q ins.def? &&
    stayOK (rg 250 341) ["ts", "l"] p q ins.def? && stayOK (rg 301 334) ["more"] p q ins.def? &&
    stayOK (fun p => rg 261 262 p || p == 341) ["l"] p q ins.def? &&
    stayOK (rg 336 340) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 337) ["i", "l"] p q ins.def? &&
    stayOK (rg 339 340) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 341) ["l"] p q ins.def? && hopStay p q ins.def?

def fPcs : List Nat :=
  [30, 40, 47, 66, 81, 94, 108, 118, 134, 147, 213, 249, 256, 260, 262, 283, 300, 324, 335, 336,
   337, 338, 340, 341]

set_option maxRecDepth 100000 in
theorem tblF : allPcs progL.1 351 (fun p => fPcs.contains p) fOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the check. -/
theorem FlagCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : FlagCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (rg 41 49) ["ts", "l"] c.pc c'.pc d &&
      stayOK (rg 109 157) ["ts", "x"] c.pc c'.pc d &&
      stayOK (rg 250 341) ["ts", "l"] c.pc c'.pc d && stayOK (rg 301 334) ["more"] c.pc c'.pc d &&
      stayOK (fun p => rg 261 262 p || p == 341) ["l"] c.pc c'.pc d &&
      stayOK (rg 336 340) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 337) ["i", "l"] c.pc c'.pc d &&
      stayOK (rg 339 340) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 341) ["l"] c.pc c'.pc d && hopStay c.pc c'.pc d) = true) :
    FlagCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hm => ?_,
    fun hq => ?_, fun hq hm => ?_, fun hq => ?_, fun hh hne => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 41 49) k1 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsBlk (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 109 157) k2 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "x" (by simp))]; exact h.tsX (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 250 341) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsRel (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 301 334) k4 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.more1 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 261 262 p || p == 341) k5
      (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.ltsZ (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 336 340) k6 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.moreZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 337) k7 (by simpa using hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "l" (by simp))]; exact h.iRead (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 339 340) k8 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 341) k9 (by simpa using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ1 (by simpa using a1)
  · simp only [hopStay, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
      ne_eq] at k10
    rcases k10 with k10 | ⟨⟨b1, b2⟩, b3⟩
    · rw [hopOldB_true.2 hh] at k10; exact absurd k10 (by simp)
    · rw [hl _ b2, hl _ b3] at hne
      rw [hl _ b2]; exact h.hopFlag (hopOldB_true.1 b1) hne

/-- A CPU's clauses across another's write: the release's lock keeps
its `lts` word or has it cleared, and its `inh` word; a lock hopped
to keeps its flag or has it set. -/
theorem FlagCpu.frame {g g' : Store} {c : Cpu} (h : FlagCpu g c)
    (hL : relP c.pc → g' "lts" (c.l "l") = g "lts" (c.l "l") ∨ g' "lts" (c.l "l") = 0)
    (hI : relP c.pc → g' "inh" (c.l "l") = g "inh" (c.l "l"))
    (hW : hopOldP c.pc → c.l "x" ≠ c.l "l" →
      g' "waiters" (c.l "x") = g "waiters" (c.l "x") ∨ g' "waiters" (c.l "x") = 1) :
    FlagCpu g' c where
  tsBlk := h.tsBlk
  tsX := h.tsX
  tsRel := h.tsRel
  more1 := h.more1
  ltsZ := fun hp => by
    rcases hL (by unfold relP; omega) with e | e
    · rw [e]; exact h.ltsZ hp
    · exact e
  moreZ := fun hp hm => by
    rcases hL (by unfold relP; omega) with e | e
    · rw [e]; exact h.moreZ hp hm
    · exact e
  iRead := fun hp => by rw [hI (by unfold relP; omega)]; exact h.iRead hp
  inhZ := fun hp hm => by rw [hI (by unfold relP; omega)]; exact h.inhZ hp hm
  inhZ1 := fun hp => by rw [hI (by unfold relP; omega)]; exact h.inhZ1 hp
  hopFlag := fun hh hne => by
    rcases hW hh hne with e | e
    · rw [e]; exact h.hopFlag hh hne
    · exact e

theorem FlagCpu.congr {g g' : Store} {c : Cpu} (h : FlagCpu g c) (h1 : g' "lts" = g "lts")
    (h2 : g' "waiters" = g "waiters") (h3 : g' "inh" = g "inh") : FlagCpu g' c :=
  h.frame (fun _ => Or.inl (by rw [h1])) (fun _ => by rw [h3]) (fun _ _ => Or.inl (by rw [h2]))

/-- The invariant after a step of CPU `k`, from its parts. -/
theorem FInv.mk' (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hwf : ∀ l, g' "lts" l ≠ 0 → g' "waiters" l = 1)
    (hlf : ∀ l, g' "inh" l ≠ 0 → g' "waiters" l = 1)
    (hk : FlagCpu g' c') (ho : ∀ c, c ≠ k → FlagCpu g' (s.cpu c)) :
    FInv { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  wf := hwf
  lf := hlf
  cpu c := by
    show FlagCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ e]; exact ho c e

/-- The same of a step that writes none of the three words. -/
theorem FInv.loc (hF : FInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "lts" = s.g "lts") (h2 : g' "waiters" = s.g "waiters") (h3 : g' "inh" = s.g "inh")
    (hk : FlagCpu g' c') : FInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  FInv.mk' k (fun l => by rw [h1, h2]; exact hF.wf l) (fun l => by rw [h3, h2]; exact hF.lf l) hk
    (fun c _ => (hF.cpu c).congr h1 h2 h3)

theorem neutral_f {k : Fin n} {v : Nat} {ins : Instr} (hF : FInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : fOK (s.cpu k).pc ins = true) :
    FInv (step prog s k v) := by
  simp only [fOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hF.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)
    (((hF.cpu k).congr (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)).keep
      (exec_frame _ _ _ _) (by simpa only [Bool.and_eq_true] using hq'))

/-! ## The cases by name -/

theorem holds_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) {b b' : Nat}
    (hc : Holds (s.cpu c) b) (hk : Holds (s.cpu k) b') : b ≠ b' :=
  fun e => hck (h.chains.one c k b hc (e ▸ hk))

theorem relHolds {c : Cpu} (hp : relP c.pc) : Holds c (c.l "l") := Or.inl ⟨Or.inr hp, rfl⟩
theorem outHolds {c : Cpu} (hp : outerP c.pc) : Holds c (c.l "l") := Or.inl ⟨Or.inl hp, rfl⟩
theorem hopHolds {c : Cpu} (hh : hopOldP c.pc) (hne : c.l "x" ≠ c.l "l") : Holds c (c.l "x") :=
  Or.inr (Or.inr ⟨hh, hne, rfl⟩)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc: out of force, or
carried from the old pc's; what is left is what the step brings
into force. -/
macro "fk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; dsimp only at hq; omega)
    | (intro hh; unfold hopOldP at hh; dsimp only at hh; omega)
    | (intro hq
       have hf := (hF.cpu k).tsBlk (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).tsX (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).tsRel (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).more1 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).ltsZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).moreZ (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).iRead (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).inhZ (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).inhZ1 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hh hne
       have hf := (hF.cpu k).hopFlag (by unfold hopOldP at hh ⊢; dsimp only at hh; omega)
         (by simpa [upd_apply] using hne)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf))))

set_option hygiene false in
/-- A step that writes none of the three words: the goal is the
CPU's clauses at the new pc. -/
macro "floc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hF.loc k rfl rfl rfl ?_
  fk $hp))

theorem f_40 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) : FInv (step prog s k v) := by
  floc hp
  intro _; simp [upd_apply]

theorem f_108 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108) : FInv (step prog s k v) := by
  floc hp
  intro _; simp [upd_apply]

theorem f_249 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 249) : FInv (step prog s k v) := by
  floc hp
  intro _; simp [upd_apply]

theorem f_81 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) : FInv (step prog s k v) := by
  floc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

theorem f_94 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) : FInv (step prog s k v) := by
  exact ((h.cpu k).dead (Or.inl hp)).elim

theorem f_300 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 300) : FInv (step prog s k v) := by
  floc hp

theorem f_213 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 213) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (mI k)).pc = 122 := by
    rw [hC.mpc]; exact (phiM_at hp (by decide)).trans (by decide)
  have hml : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  obtain ⟨hts, ht0⟩ := (hC2 (mI k)).tsActive (Or.inr (Or.inr (Or.inr (by omega))))
  have hfl : s.g "waiters" ((s.cpu k).l "l2") = 1 := hF.wf _ (by
    rw [← hR.mem.lw "lts" (by decide), ← hml, hts]; exact ht0)
  floc hp
  intro _ _; simpa [upd_apply] using hfl

theorem f_260 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 260) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 50 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
    simpa [ρa] using hC.la "tq" (by rw [hp]; decide)
  have hld := (hC2 (aI k)).tsLoaded (Or.inr hp2)
  rw [hl, htq, hR.mem.lw "lts" (by decide)] at hld
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _; rw [hld]; simpa using hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp

theorem f_262 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 262) : FInv (step prog s k v) := by
  floc hp
  intro _ _; exact (hF.cpu k).ltsZ (Or.inl (by omega))

theorem f_335 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 335) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hm : (s2.cpu (aI k)).l "more" = (s.cpu k).l "more" := by
    simpa [ρa] using hC.la "more" (by rw [hp]; decide)
  have h91 := (hC2 (aI k)).more91 hp2
  rw [hl, hm, hR.mem.lw "lts" (by decide)] at h91
  step_simp hp prog_eq
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · simp only [hc, ↓reduceIte]
    refine hF.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
      (by funext x; simp [Store.set_def]) ?_
    fk hp
    intro _ hm0; simpa [Store.set_def] using h91.1 (by simpa [upd_apply] using hm0)
  · simp only [hc, ↓reduceIte]
    refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _ hm0; exact h91.1 (by simpa [upd_apply] using hm0)

theorem f_336 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 336) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  floc hp
  intro _; simp [upd_apply, hts]

theorem f_337 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 337) : FInv (step prog s k v) := by
  have hi := (hF.cpu k).iRead hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _ _; rw [← hi]; simpa using hc

theorem f_338 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 338) : FInv (step prog s k v) := by
  floc hp
  all_goals (intro _ hm; simp [upd_apply] at hm)

theorem f_340 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 340) : FInv (step prog s k v) := by
  have h1 := (hF.cpu k).moreZ (by omega)
  have h2' := (hF.cpu k).inhZ (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hm : (s.cpu k).l "more" = 0 := by simpa using hc
    refine hF.loc k rfl rfl rfl ?_
    fk hp
    · intro _; exact h1 hm
    · intro _; exact h2' hm
  · refine hF.loc k rfl rfl rfl ?_
    fk hp

theorem f_30 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) : FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_))
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · by_cases e : (s.cpu c).l "x" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])

theorem f_341 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 341) : FInv (step prog s k v) := by
  have hz := (hF.cpu k).ltsZ (Or.inr hp)
  have hi := (hF.cpu k).inhZ1 hp
  have hrel : Holds (s.cpu k) ((s.cpu k).l "l") := relHolds (by rw [hp]; decide)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_))
  · have hl' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "l" := fun e => hl' (e ▸ hz)
    simpa [Store.set_def, e] using hF.wf l hl'
  · have hl' : s.g "inh" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "l" := fun e => hl' (e ▸ hi)
    simpa [Store.set_def, e] using hF.lf l hl'
  · fk hp
  · have e := holds_ne h hck (hopHolds hh hne) hrel
    exact Or.inl (by simp [Store.set_def, e])

theorem f_66 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 66) : FInv (step prog s k v) := by
  have hfo := (h.cpu k).flagOuter (Or.inr (by omega))
  have hout : Holds (s.cpu k) ((s.cpu k).l "l") := outHolds (by rw [hp]; decide)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simpa [Store.set_def, e] using hfo
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hout
    exact Or.inl (by simp [Store.set_def, e])

theorem f_283 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 283) : FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])

theorem f_47 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact outHolds (by rw [hp]; decide)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

theorem f_118 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · rw [e]; exact outHolds (by rw [hp]; decide)
    · exact hopHolds (by rw [hp]; decide) e
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · rw [e]; exact (h.cpu k).flagOuter (Or.inr (by omega))
    · exact (hF.cpu k).hopFlag (by rw [hp]; decide) e
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

theorem f_134 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 134) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · rw [e]; exact outHolds (by rw [hp]; decide)
    · exact hopHolds (by rw [hp]; decide) e
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

theorem f_147 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 147) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · rw [e]; exact outHolds (by rw [hp]; decide)
    · exact hopHolds (by rw [hp]; decide) e
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · rw [e]; exact (h.cpu k).flagOuter (Or.inr (by omega))
    · exact (hF.cpu k).hopFlag (by rw [hp]; decide) e
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

theorem f_256 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 256) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact relHolds (by rw [hp]; decide)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

theorem f_324 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 324) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hhold : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact relHolds (by rw [hp]; decide)
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have hl2 : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hm : (s2.cpu (aI k)).l "more" = (s.cpu k).l "more" := by
    simpa [ρa] using hC.la "more" (by rw [hp]; decide)
  have h91 := (hC2 (aI k)).more91 hp2
  rw [hl2, hm, hR.mem.lw "lts" (by decide), (hF.cpu k).more1 (by omega)] at h91
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]; exact hF.wf _ (fun e => absurd (h91.2 e) (by decide))
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simpa [Store.set_def, e] using hl)
  · fk hp
  · have e := holds_ne h hck (relHolds hr) hhold
    simp [Store.set_def, e]

/-! ## Every step, every reachable state -/

theorem finv_step (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) : FInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hF
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : fPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblF hN hx
    rw [← progL.2] at hi
    exact neutral_f hF hi ho
  | true =>
    simp only [fPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp
    · exact f_30 h hT hR hF k v hp
    · exact f_40 h hT hR hF k v hp
    · exact f_47 h hT hR hF k v hp
    · exact f_66 h hT hR hF k v hp
    · exact f_81 h hT hR hF k v hp
    · exact f_94 h hT hR hF k v hp
    · exact f_108 h hT hR hF k v hp
    · exact f_118 h hT hR hF k v hp
    · exact f_134 h hT hR hF k v hp
    · exact f_147 h hT hR hF k v hp
    · exact f_213 h hT hR hF k v hp
    · exact f_249 h hT hR hF k v hp
    · exact f_256 h hT hR hF k v hp
    · exact f_260 h hT hR hF k v hp
    · exact f_262 h hT hR hF k v hp
    · exact f_283 h hT hR hF k v hp
    · exact f_300 h hT hR hF k v hp
    · exact f_324 h hT hR hF k v hp
    · exact f_335 h hT hR hF k v hp
    · exact f_336 h hT hR hF k v hp
    · exact f_337 h hT hR hF k v hp
    · exact f_338 h hT hR hF k v hp
    · exact f_340 h hT hR hF k v hp
    · exact f_341 h hT hR hF k v hp

theorem finv_init : FInv (init n) where
  wf := fun l hl => absurd rfl hl
  lf := fun l hl => absurd rfl hl
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init, hopOldP] at hq

/-- **The flag's invariant, of every reachable state.** -/
theorem finv_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    FInv s := by
  induction h with
  | refl => exact finv_init
  | next i v hr ih =>
    obtain ⟨hI, -, s2, hr2, hR⟩ := vinv_reach hn hr
    exact finv_step hI (Concurrency.Turnstile2.inv_reach hn hr2) hR ih i v

/-! ## The theorems -/

/-- While a thread is enrolled on a lock, the lock's flag is set. -/
def WaitersFlagged (s : Sys n) : Prop :=
  ∀ τ l, s.g "on" τ = l → l ≠ 0 → s.g "waiters" l = 1

/-- While a lock's record lends, the lock's flag is set. -/
def FlagWhileLends (s : Sys n) : Prop :=
  ∀ l, s.g "inh" l ≠ 0 → s.g "waiters" l = 1

theorem phiA_enrol : ∀ p, p < 351 → ((18 ≤ phiA p ∧ phiA p ≤ 30) ∨ phiA p = 32) →
    39 ≤ p ∧ p ≤ 75 := by
  decide +kernel

theorem phiA_big {p : Nat} (h : 351 ≤ p) : phiA p = 3 := by
  unfold phiA
  repeat rw [ifn _ _ _ (by omega)]

/-- **waiters_flagged**, past the fast path. A thread's `on` word
names a lock while its block has not linked it (the blocker holds
the lock's chain and set the flag: `flagOuter`), while a waker or a
mover has it off the lists (the lock still names its turnstile), or
while it is on the lock's lists (turnstile2_inv.lean's `onMem`: the
lock names a turnstile); and a lock that names a turnstile is
flagged (`FInv.wf`). -/
theorem waiters_flagged (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    WaitersFlagged s := by
  intro τ l hon hl0
  subst hon
  obtain ⟨hI, -, s2, hr, hR⟩ := vinv_reach hn h
  have hF := finv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hon2 : s2.g "on" τ = s.g "on" τ := hR.mem.lw "on" (by decide) τ
  have hlts : ∀ l, s2.g "lts" l = s.g "lts" l := hR.mem.lw "lts" (by decide)
  by_cases hu : ∃ c, Concurrency.Turnstile2.unlinked (s2.cpu c) τ
  · obtain ⟨c, ht, hc⟩ := hu
    have key : s2.g "lts" ((s2.cpu c).l "l") ≠ 0 ∧ s2.g "on" τ = (s2.cpu c).l "l" := by
      rcases hc with hc | hc | hc
      · obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inl (by omega)))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact (hC2 c).onPop (Or.inl hc)⟩
      · obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inl (by omega)))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact (hC2 c).onPop (Or.inr hc)⟩
      · unfold Concurrency.Turnstile2.moving at hc
        obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inr (Or.inr (by omega))))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact ((hC2 c).onT (by omega)).1⟩
    rw [← hon2, key.2]
    exact hF.wf _ (by rw [← hlts]; exact key.1)
  · by_cases he : ∃ c, Concurrency.Turnstile2.enrolling (s2.cpu c) τ
    · obtain ⟨c, hs, hc⟩ := he
      rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hC := hR.cpu j
        rw [hC.apc] at hc
        have hpj : 39 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 75 := by
          by_cases hN : (s.cpu j).pc < 351
          · exact phiA_enrol _ hN hc
          · rw [phiA_big (by omega)] at hc; omega
        have hpa : 18 ≤ (s2.cpu (aI j)).pc ∧ (s2.cpu (aI j)).pc ≤ 32 := by rw [hC.apc]; omega
        have hself := (hC2 (aI j)).self (by omega)
        have hons := (hC2 (aI j)).onSelf (by omega)
        have hl : (s2.cpu (aI j)).l "l" = (s.cpu j).l "l" := by
          simpa [ρa] using hC.la "l" (by simp [tracked, trA, lA, rg]; omega)
        rw [← hon2, ← hs, hself, hons, hl]
        exact (hI.cpu j).flagOuter (Or.inr (by omega))
      · have := phiM_range (s.cpu j)
        rw [(hR.cpu j).mpc] at hc; omega
    · have hne : s2.g "on" τ ≠ 0 := by rw [hon2]; exact hl0
      obtain ⟨a, -, -⟩ := hL.onMem τ hne (fun c hc => hu ⟨c, hc⟩) (fun c hc => he ⟨c, hc⟩)
      rw [hon2, hlts] at a
      exact hF.wf _ a

/-- **The flag while the record lends.** -/
theorem flag_while_lends (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    FlagWhileLends s :=
  (finv_reach hn h).lf

/-- info: 'Concurrency.LendLock.waiters_flagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiters_flagged

/-- info: 'Concurrency.LendLock.flag_while_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag_while_lends

end Concurrency.LendLock
