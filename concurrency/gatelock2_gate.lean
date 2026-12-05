-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_step

/-!
# concurrency/gatelock2_gate.lean

The gate word of concurrency/gatelock2.lean's listing, and the owner
word its shadow (Linear PEB-1144). A layer over the first invariant
(concurrency/gatelock2_inv.lean, proved by
concurrency/gatelock2_step.lean), which reads no gate word: there the
owner word is won by a compare-and-swap that may fail, as in the
lending listing. Here it is proved that it does not.

* `gate_shadow`: a lock that has an owner has that thread at its
  gate (`owner[y] ≠ 0 → gate[y] = owner[y]`).
* `gate_exclusive`: no two CPUs hold the gate of one lock, where
  holding is read off the pc and three locals (`GateHeld`): from
  the gate won, by the CPU's compare-and-swap or by a release's
  hand-off, to the owner word won; and in a release from the owner
  word cleared to the gate freed or handed on.
* `gate_held`: a CPU that holds a gate finds the gate word its
  thread's and the owner word free.
* `owner_cas_wins`: the acquire's one compare-and-swap of the owner
  word (254) finds the word free, so `old` is 0 at its test (255)
  and the two jumps of the lost arm (257, 258) are never reached:
  the outer loop of the acquire, kept for the contract's shape,
  runs once.
* `pop_holds_gate`, new with this listing: a CPU on the pop's side
  of the wake, from its read of the turnstile to its free or hand
  of the gate (461 to 465, 468 to 543, 545), HOLDS THE GATE; and
  `hg_tests_dead`: `hg` is not 0 anywhere on that side (461 to
  547), so its two tests of `hg` (464, 540) always go one way.

What differs from concurrency/gatelock_gate.lean: the wake's retake
of the gate (307). Won, the word was free, so the lock has no owner
and the CPU holds the gate from the test (308, `gateT`) on. Lost,
nothing is written and `hg` stays 0: the losing release holds no
gate through its walk. `GateHeld` gains the retake won.

The method is concurrency/lendlock2_flag.lean's: per-CPU clauses
(`GateCpu`), a table of the instructions that write neither word
and move their CPU into no clause's range (`gOK`, `tblG`), and a
case for each of the others (`gPcs`).

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)

variable {n : Nat} {s : Sys n}

/-- A range of the pc, as a Bool. -/
def rg (a b : Nat) (p : Nat) : Bool := decide (a ≤ p ∧ p ≤ b)

/-- The step from `p` to `q`, assigning `d`, enters no range `R` and
assigns none of `xs` inside it. -/
def stayOK (R : Nat → Bool) (xs : List String) (p q : Nat) (d : Option String) : Bool :=
  !R q || (R p && xs.all fun x => d != some x)

theorem stay_sound {R : Nat → Bool} {xs : List String} {p q : Nat} {d : Option String}
    (h : stayOK R xs p q d = true) (hq : R q = true) : R p = true ∧ ∀ x, x ∈ xs → d ≠ some x := by
  simp only [stayOK, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  exact h

/-! ## The clauses -/

/-- The gate of the CPU's lock is its thread's and the lock has no
owner. -/
abbrev GHeld (g : Store) (c : Cpu) : Prop :=
  g "gate" (c.l "l") = c.id + 1 ∧ g "owner" (c.l "l") = 0

def goZB (p : Nat) : Bool := p == 22 || p == 23 || rg 26 51 p || rg 54 252 p
def gWB (p : Nat) : Bool := p == 23 || p == 49
def gGB (p : Nat) : Bool := p == 21 || p == 253
def gHB (p : Nat) : Bool := p == 24 || p == 25 || rg 50 53 p || p == 254 || p == 309
def nvB (p : Nat) : Bool := p == 257 || p == 258
def gSB (p : Nat) : Bool := rg 282 306 p || rg 310 465 p || rg 468 543 p || p == 545
def hgZB (p : Nat) : Bool := rg 277 281 p || rg 307 309 p
def gTB (p : Nat) : Bool := p == 308
def hgKB (p : Nat) : Bool := rg 461 547 p
def hgPB (p : Nat) : Bool := p == 465 || rg 541 543 p || p == 545

/-- The per-CPU clauses of the gate. The CPU's thread is `c.id + 1`. -/
structure GateCpu (g : Store) (c : Cpu) : Prop where
  /-- `go` is 0 in the inner loop's body and through the block path. -/
  goZ : (c.pc = 22 ∨ c.pc = 23 ∨ (26 ≤ c.pc ∧ c.pc ≤ 51) ∨ (54 ≤ c.pc ∧ c.pc ≤ 252)) →
    c.l "go" = 0
  /-- At the two tests of the gate's compare-and-swap: won (`gt` is
  none) or handed (`gt` is the thread). -/
  gateW : (c.pc = 23 ∨ c.pc = 49) → (c.l "gt" = 0 ∨ c.l "gt" = c.id + 1) → GHeld g c
  /-- At the inner loop's jump and test, `go` says. -/
  gateG : (c.pc = 21 ∨ c.pc = 253) → c.l "go" ≠ 0 → GHeld g c
  /-- Past a test won, to the compare-and-swap of the owner word. -/
  gateH : (c.pc = 24 ∨ c.pc = 25 ∨ (50 ≤ c.pc ∧ c.pc ≤ 53) ∨ c.pc = 254 ∨ c.pc = 309) →
    GHeld g c
  /-- That compare-and-swap won. -/
  oldZ : c.pc = 255 → c.l "old" = 0
  never : (c.pc = 257 ∨ c.pc = 258) → False
  /-- A release, from the owner word cleared to the gate freed on
  the fast path. -/
  gateR : (272 ≤ c.pc ∧ c.pc ≤ 275) → GHeld g c
  /-- `hg` is 0 from the fast path's free of the gate to the second
  look's return, and at the wake's retake. -/
  hgZ : ((277 ≤ c.pc ∧ c.pc ≤ 281) ∨ (307 ≤ c.pc ∧ c.pc ≤ 309)) → c.l "hg" = 0
  /-- The slow path, to the gate freed or handed on, `hg` says. -/
  gateS : ((282 ≤ c.pc ∧ c.pc ≤ 306) ∨ (310 ≤ c.pc ∧ c.pc ≤ 465) ∨
      (468 ≤ c.pc ∧ c.pc ≤ 543) ∨ c.pc = 545) →
    c.l "hg" ≠ 0 → GHeld g c
  /-- The slow path writes the gate only if it holds it. -/
  hgP : (c.pc = 465 ∨ (541 ≤ c.pc ∧ c.pc ≤ 543) ∨ c.pc = 545) → c.l "hg" ≠ 0
  /-- The wake's retake of the gate won (`gt` is none): the word was
  free, so the lock had no owner. -/
  gateT : c.pc = 308 → c.l "gt" = 0 → GHeld g c
  /-- The pop's side of the wake is entered only with the gate in
  hand: its two tests of `hg` (464, 540) are dead. -/
  hgK : (461 ≤ c.pc ∧ c.pc ≤ 547) → c.l "hg" ≠ 0

/-- **The gate's invariant.** -/
structure GInv (s : Sys n) : Prop where
  /-- The owner word is the gate's shadow. -/
  gz : ∀ y, s.g "owner" y ≠ 0 → s.g "gate" y = s.g "owner" y
  cpu : ∀ c, GateCpu s.g (s.cpu c)

/-! ## The statements -/

/-- CPU `c` holds the gate of its lock `l`. -/
def GateHeld (c : Cpu) : Prop :=
  ((c.pc = 23 ∨ c.pc = 49) ∧ (c.l "gt" = 0 ∨ c.l "gt" = c.id + 1)) ∨
  ((c.pc = 21 ∨ c.pc = 253) ∧ c.l "go" ≠ 0) ∨
  (c.pc = 24 ∨ c.pc = 25 ∨ (50 ≤ c.pc ∧ c.pc ≤ 53) ∨ c.pc = 254 ∨ c.pc = 309) ∨
  (272 ≤ c.pc ∧ c.pc ≤ 275) ∨
  (((282 ≤ c.pc ∧ c.pc ≤ 306) ∨ (310 ≤ c.pc ∧ c.pc ≤ 465) ∨
      (468 ≤ c.pc ∧ c.pc ≤ 543) ∨ c.pc = 545) ∧ c.l "hg" ≠ 0) ∨
  (c.pc = 308 ∧ c.l "gt" = 0)

/-- A lock that has an owner has that thread at its gate. -/
def GateShadow (s : Sys n) : Prop :=
  ∀ y, s.g "owner" y ≠ 0 → s.g "gate" y = s.g "owner" y

/-- A CPU that holds a gate finds the word its thread's and the
owner word free. -/
def GateHeldFree (s : Sys n) : Prop :=
  ∀ c : Fin n, GateHeld (s.cpu c) →
    s.g "gate" ((s.cpu c).l "l") = c.val + 1 ∧ s.g "owner" ((s.cpu c).l "l") = 0

/-- No two CPUs hold the gate of one lock. -/
def GateExclusive (s : Sys n) : Prop :=
  ∀ c c' : Fin n, GateHeld (s.cpu c) → GateHeld (s.cpu c') →
    (s.cpu c).l "l" = (s.cpu c').l "l" → c = c'

/-- The acquire's one compare-and-swap of the owner word wins: the
word is free before it, `old` is 0 after it, and the lost arm's two
jumps are never reached. -/
def OwnerCasWins (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc = 254 → s.g "owner" ((s.cpu c).l "l") = 0) ∧
    ((s.cpu c).pc = 255 → (s.cpu c).l "old" = 0) ∧
    (s.cpu c).pc ≠ 257 ∧ (s.cpu c).pc ≠ 258

/-! ## The table -/

/-- An instruction that writes neither word and brings its CPU into
no clause's range, the locals a clause reads unassigned. -/
def gOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "gate" && ins.keepsW "owner" &&
  (ins.nextPcs p).all fun q =>
    stayOK goZB ["go"] p q ins.def? &&
    stayOK gWB ["gt", "l"] p q ins.def? &&
    stayOK gGB ["go", "l"] p q ins.def? &&
    stayOK gHB ["l"] p q ins.def? &&
    stayOK (fun p => p == 255) ["old"] p q ins.def? &&
    stayOK nvB [] p q ins.def? &&
    stayOK (rg 272 275) ["l"] p q ins.def? &&
    stayOK hgZB ["hg"] p q ins.def? &&
    stayOK gSB ["hg", "l"] p q ins.def? &&
    stayOK hgPB ["hg"] p q ins.def? &&
    stayOK gTB ["gt", "l"] p q ins.def? &&
    stayOK hgKB ["hg"] p q ins.def?

/-- The pcs the table does not take. -/
def gPcs : List Nat :=
  [20, 21, 22, 23, 25, 30, 48, 49, 53, 252, 254, 255, 271, 274, 275, 276, 281, 306, 307,
   308, 309, 312, 464, 465, 540, 543, 545]

set_option maxRecDepth 100000 in
theorem tblG : allPcs progL.1 598 (fun p => gPcs.contains p) gOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the table. -/
theorem GateCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : GateCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hk : (stayOK goZB ["go"] c.pc c'.pc d &&
      stayOK gWB ["gt", "l"] c.pc c'.pc d &&
      stayOK gGB ["go", "l"] c.pc c'.pc d &&
      stayOK gHB ["l"] c.pc c'.pc d &&
      stayOK (fun p => p == 255) ["old"] c.pc c'.pc d &&
      stayOK nvB [] c.pc c'.pc d &&
      stayOK (rg 272 275) ["l"] c.pc c'.pc d &&
      stayOK hgZB ["hg"] c.pc c'.pc d &&
      stayOK gSB ["hg", "l"] c.pc c'.pc d &&
      stayOK hgPB ["hg"] c.pc c'.pc d &&
      stayOK gTB ["gt", "l"] c.pc c'.pc d &&
      stayOK hgKB ["hg"] c.pc c'.pc d) = true) :
    GateCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩ := hk
  refine ⟨fun hq => ?_, fun hq hm => ?_, fun hq hm => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hm => ?_, fun hq => ?_,
    fun hq hm => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := goZB) k1 (by simpa [goZB, rg, or_assoc] using hq)
    rw [hl _ (a2 "go" (by simp))]; exact h.goZ (by simpa [goZB, rg, or_assoc] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := gWB) k2 (by simpa [gWB] using hq)
    rw [hl _ (a2 "gt" (by simp)), hid] at hm
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateW (by simpa [gWB] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := gGB) k3 (by simpa [gGB] using hq)
    rw [hl _ (a2 "go" (by simp))] at hm
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateG (by simpa [gGB] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := gHB) k4 (by simpa [gHB, rg, or_assoc] using hq)
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateH (by simpa [gHB, rg, or_assoc] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 255) k5 (by simpa using hq)
    rw [hl _ (a2 "old" (by simp))]; exact h.oldZ (by simpa using a1)
  · obtain ⟨a1, _⟩ := stay_sound (R := nvB) k6 (by simpa [nvB] using hq)
    exact h.never (by simpa [nvB] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 272 275) k7 (by simpa [rg] using hq)
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateR (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := hgZB) k8 (by simpa [hgZB, rg] using hq)
    rw [hl _ (a2 "hg" (by simp))]; exact h.hgZ (by simpa [hgZB, rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := gSB) k9 (by simpa [gSB, rg, or_assoc] using hq)
    rw [hl _ (a2 "hg" (by simp))] at hm
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateS (by simpa [gSB, rg, or_assoc] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := hgPB) k10 (by simpa [hgPB, rg, or_assoc] using hq)
    rw [hl _ (a2 "hg" (by simp))]; exact h.hgP (by simpa [hgPB, rg, or_assoc] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := gTB) k11 (by simpa [gTB] using hq)
    rw [hl _ (a2 "gt" (by simp))] at hm
    unfold GHeld
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.gateT (by simpa [gTB] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := hgKB) k12 (by simpa [hgKB, rg] using hq)
    rw [hl _ (a2 "hg" (by simp))]; exact h.hgK (by simpa [hgKB, rg] using a1)

/-- A CPU's clauses across another's write: what it holds it holds
after. -/
theorem GateCpu.frame {g g' : Store} {c : Cpu} (h : GateCpu g c)
    (hG : GHeld g c → GHeld g' c) : GateCpu g' c where
  goZ := h.goZ
  gateW := fun hp hm => hG (h.gateW hp hm)
  gateG := fun hp hm => hG (h.gateG hp hm)
  gateH := fun hp => hG (h.gateH hp)
  oldZ := h.oldZ
  never := h.never
  gateR := fun hp => hG (h.gateR hp)
  hgZ := h.hgZ
  gateS := fun hp hm => hG (h.gateS hp hm)
  hgP := h.hgP
  gateT := fun hp hm => hG (h.gateT hp hm)
  hgK := h.hgK

theorem GateCpu.congr {g g' : Store} {c : Cpu} (h : GateCpu g c) (h1 : g' "gate" = g "gate")
    (h2 : g' "owner" = g "owner") : GateCpu g' c :=
  h.frame (fun a => by unfold GHeld; rw [h1, h2]; exact a)

theorem GInv.mk' (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hgz : ∀ y, g' "owner" y ≠ 0 → g' "gate" y = g' "owner" y)
    (hk : GateCpu g' c') (ho : ∀ c, c ≠ k → GateCpu g' (s.cpu c)) :
    GInv { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  gz := hgz
  cpu c := by
    show GateCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ e]; exact ho c e

theorem GInv.loc (hG : GInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "gate" = s.g "gate") (h2 : g' "owner" = s.g "owner")
    (hk : GateCpu g' c') : GInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  GInv.mk' k (fun y => by rw [h1, h2]; exact hG.gz y) hk (fun c _ => (hG.cpu c).congr h1 h2)

theorem neutral_g {k : Fin n} {v : Nat} {ins : Instr} (hG : GInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : gOK (s.cpu k).pc ins = true) :
    GInv (step prog s k v) := by
  simp only [gOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hG.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    (((hG.cpu k).congr (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)).keep
      (exec_frame _ _ _ _) (Wait.exec_id s.g (s.cpu k) v ins)
      (by simpa only [Bool.and_eq_true] using hq'))

/-! ## The cases by name -/

/-- Two CPUs that hold gates hold the gates of two locks. -/
theorem held_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k)
    (hc : GHeld s.g (s.cpu c)) (hk : s.g "gate" ((s.cpu k).l "l") = (s.cpu k).id + 1) :
    (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => by
  have a := hc.1
  rw [e, hk, h.ids c, h.ids k] at a
  exact hck (Fin.ext (by omega))

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The clauses of CPU `k` after its step: the ones out of range at
the new pc gone, the ones in range before and after carried. What
is left is what the step enters. -/
macro "gk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; simp at hq; done)
    | (intro hq; dsimp only at hq; omega)
    | (intro hq
       have hf := (hG.cpu k).goZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).oldZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).hgZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).hgP (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).hgK (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hG.cpu k).gateT (by dsimp only at hq; omega)
         (by simpa [upd_apply] using hm)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).gateH (by dsimp only at hq; omega)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hG.cpu k).gateR (by dsimp only at hq; omega)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hG.cpu k).gateW (by dsimp only at hq; omega)
         (by simpa [upd_apply] using hm)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hG.cpu k).gateG (by dsimp only at hq; omega)
         (by simpa [upd_apply] using hm)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hG.cpu k).gateS (by dsimp only at hq; omega)
         (by simpa [upd_apply] using hm)
       first | (simp [GHeld, upd_apply, Store.set_def]; done)
             | simpa [GHeld, upd_apply, Store.set_def] using hf))))

set_option hygiene false in
macro "gloc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hG.loc k rfl rfl ?_
  gk $hp))

theorem g_20 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) :
    GInv (step prog s k v) := by
  gloc hp
  intro _ hm; exact absurd (by simp [upd_apply]) hm

theorem g_21 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21) :
    GInv (step prog s k v) := by
  have hg := (hG.cpu k).gateG (Or.inl hp)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _; simpa using hc
  · have h0 : (s.cpu k).l "go" ≠ 0 := by simpa using hc
    refine hG.loc k rfl rfl ?_
    gk hp
    intro _; simpa [GHeld, upd_apply] using hg h0

set_option hygiene false in
/-- The gate's compare-and-swap, at 22 and at 48. Won: the word was
free, so the lock had no owner. Lost to its own thread: the gate
was handed to it, and the lock, of a class above its stack's top,
is not one it owns. -/
macro "gcas_k " hp:ident : tactic => `(tactic| (
  have hc := h.cpu k
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := hc.selfId (by omega)
  have hnown : s.g "owner" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1 := fun e => by
    obtain ⟨t0, a, _⟩ := hc.ownsA (Or.inl (by omega)) _ e
    have b := (hc.tcK (Or.inl (by omega))).2 t0
    have c1 := hc.ncK (by omega)
    have c2 := hc.lAbove (by omega)
    omega
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · have ho : s.g "owner" ((s.cpu k).l "l") = 0 := Classical.byContradiction fun e => by
      have := hG.gz _ e; rw [h0] at this; exact e this.symm
    step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine GInv.mk' k (fun y hy => ?_) ?_ (fun c hck => (hG.cpu c).frame fun a => ?_)
    · have hy' : s.g "owner" y ≠ 0 := by simpa [Store.set_def] using hy
      have e : y ≠ (s.cpu k).l "l" := fun e => hy' (e ▸ ho)
      simpa [Store.set_def, e] using hG.gz y hy'
    · gk $hp
      intro _ _
      simp [GHeld, upd_apply, Store.set_def, hself, ho]
    · have e : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => by
        have := a.1; rw [e, h0] at this; omega
      simpa [GHeld, Store.set_def, e] using a
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hG.loc k rfl rfl ?_
    gk $hp
    intro _ hm
    have hm' : s.g "gate" ((s.cpu k).l "l") = (s.cpu k).id + 1 := by
      rcases (by simpa [upd_apply] using hm :
        s.g "gate" ((s.cpu k).l "l") = 0 ∨ s.g "gate" ((s.cpu k).l "l") = (s.cpu k).id + 1) with a | a
      · exact absurd a h0
      · exact a
    have ho : s.g "owner" ((s.cpu k).l "l") = 0 := Classical.byContradiction fun e => by
      have := hG.gz _ e; rw [hm'] at this; exact hnown this.symm
    simpa [GHeld, upd_apply] using And.intro hm' ho))

theorem g_22 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    GInv (step prog s k v) := by
  gcas_k hp

theorem g_48 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) :
    GInv (step prog s k v) := by
  gcas_k hp

set_option hygiene false in
/-- The test of the gate's compare-and-swap, at 23 and at 49. -/
macro "gwon_k " hp:ident : tactic => `(tactic| (
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (h.cpu k).selfId (by omega)
  have hw := (hG.cpu k).gateW (by omega)
  step_simp $hp prog_eq
  split <;> rename_i hc
  · have hm : (s.cpu k).l "gt" = 0 ∨ (s.cpu k).l "gt" = (s.cpu k).id + 1 := by
      simpa [hself] using hc
    refine hG.loc k rfl rfl ?_
    gk $hp
    intro _; simpa [GHeld, upd_apply] using hw hm
  · refine hG.loc k rfl rfl ?_
    gk $hp))

theorem g_23 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    GInv (step prog s k v) := by
  gwon_k hp

theorem g_49 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    GInv (step prog s k v) := by
  gwon_k hp

theorem g_25 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateH (by omega)
  gloc hp
  intro _ _; simpa [GHeld, upd_apply] using hh

theorem g_53 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateH (by omega)
  gloc hp
  intro _ _; simpa [GHeld, upd_apply] using hh

theorem g_30 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    GInv (step prog s k v) := by
  have hz := (hG.cpu k).goZ (by omega)
  gloc hp
  intro _ hm; exact absurd (by simpa [upd_apply] using hz) hm

theorem g_252 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 252) :
    GInv (step prog s k v) := by
  have hz := (hG.cpu k).goZ (by omega)
  gloc hp
  intro _ hm; exact absurd (by simpa [upd_apply] using hz) hm

/-- The owner word's compare-and-swap: the gate is the thread's, so
the word is free and the thread wins it. -/
theorem g_254 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 254) :
    GInv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (h.cpu k).selfId (by omega)
  obtain ⟨hg, h0⟩ := (hG.cpu k).gateH (by omega)
  step_simp hp prog_eq
  simp only [h0, ↓reduceIte]
  refine GInv.mk' k (fun y hy => ?_) ?_ (fun c hck => (hG.cpu c).frame fun a => ?_)
  · by_cases e : y = (s.cpu k).l "l"
    · simp [Store.set_def, e, hself, hg]
    · simpa [Store.set_def, e] using hG.gz y (by simpa [Store.set_def, e] using hy)
  · gk hp
  · have e := held_ne h hck a hg
    simpa [GHeld, Store.set_def, e] using a

theorem g_255 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 255) :
    GInv (step prog s k v) := by
  have hz := (hG.cpu k).oldZ hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
  · exact absurd hz (by simpa using hc)

/-- The release's clear of the owner word: the lock was the
thread's, so its gate is, and now the lock has no owner. -/
theorem g_271 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 271) :
    GInv (step prog s k v) := by
  have hr := (h.cpu k).relL (by omega)
  have hto : s.g "owner" ((s.cpu k).l "l") = (s.cpu k).id + 1 := by
    rw [hr.1]; exact (h.cpu k).topOwned (Or.inl (by omega)) (hr.1 ▸ hr.2)
  have hg : s.g "gate" ((s.cpu k).l "l") = (s.cpu k).id + 1 := by
    rw [hG.gz _ (by omega), hto]
  step_simp hp prog_eq
  refine GInv.mk' k (fun y hy => ?_) ?_ (fun c hck => (hG.cpu c).frame fun a => ?_)
  · by_cases e : y = (s.cpu k).l "l"
    · simp [Store.set_def, e] at hy
    · simpa [Store.set_def, e] using hG.gz y (by simpa [Store.set_def, e] using hy)
  · gk hp
    intro _; simp [GHeld, upd_apply, Store.set_def, hg]
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact ⟨by simpa [Store.set_def] using a.1, by simp [Store.set_def, e]⟩
    · simpa [GHeld, Store.set_def, e] using a

theorem g_274 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 274) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateR (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _ _; simpa [GHeld, upd_apply] using hh

set_option hygiene false in
/-- A write of the gate by the CPU that holds it (`hh`): the lock
has no owner, and no other CPU holds this gate. -/
macro "gput_k " hp:ident : tactic => `(tactic| (
  obtain ⟨hg, h0⟩ := hh
  step_simp $hp prog_eq
  refine GInv.mk' k (fun y hy => ?_) ?_ (fun c hck => (hG.cpu c).frame fun a => ?_)
  · have hy' : s.g "owner" y ≠ 0 := by simpa [Store.set_def] using hy
    have e : y ≠ (s.cpu k).l "l" := fun e => hy' (e ▸ h0)
    simpa [Store.set_def, e] using hG.gz y hy'
  · gk $hp
  · have e := held_ne h hck a hg
    simpa [GHeld, Store.set_def, e] using a))

theorem g_275 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 275) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateR (by omega)
  gput_k hp

theorem g_465 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 465) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))
  gput_k hp

theorem g_543 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 543) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))
  gput_k hp

theorem g_545 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 545) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))
  gput_k hp

theorem g_276 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 276) :
    GInv (step prog s k v) := by
  gloc hp
  intro _; simp [upd_apply]

theorem g_281 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 281) :
    GInv (step prog s k v) := by
  have hz := (hG.cpu k).hgZ (by omega)
  gloc hp
  intro _ hm; exact absurd (by simpa [upd_apply] using hz) hm

theorem g_306 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 306) :
    GInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _; simpa using hc
  · refine hG.loc k rfl rfl ?_
    gk hp

/-- The wake's retake of the gate (307). Won: the word was free, so
the lock had no owner. Lost: nothing is written and `gt` is not
none. -/
theorem g_307 (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 307) :
    GInv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (h.cpu k).selfOff (by omega)
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · have ho : s.g "owner" ((s.cpu k).l "l") = 0 := Classical.byContradiction fun e => by
      have := hG.gz _ e; rw [h0] at this; exact e this.symm
    step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine GInv.mk' k (fun y hy => ?_) ?_ (fun c hck => (hG.cpu c).frame fun a => ?_)
    · have hy' : s.g "owner" y ≠ 0 := by simpa [Store.set_def] using hy
      have e : y ≠ (s.cpu k).l "l" := fun e => hy' (e ▸ ho)
      simpa [Store.set_def, e] using hG.gz y hy'
    · gk hp
      intro _ _
      simp [GHeld, upd_apply, Store.set_def, hself, ho]
    · have e : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => by
        have := a.1; rw [e, h0] at this; omega
      simpa [GHeld, Store.set_def, e] using a
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hG.loc k rfl rfl ?_
    gk hp
    intro _ hm
    exact absurd (by simpa [upd_apply] using hm) h0

theorem g_308 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 308) :
    GInv (step prog s k v) := by
  have hw := (hG.cpu k).gateT hp
  have hz := (hG.cpu k).hgZ (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _; simpa [GHeld, upd_apply] using hw (by simpa using hc)
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _ hm; exact absurd (by simpa [upd_apply] using hz) hm

theorem g_309 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 309) :
    GInv (step prog s k v) := by
  have hh := (hG.cpu k).gateH (by omega)
  gloc hp

theorem g_312 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 312) :
    GInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk hp
  · refine hG.loc k rfl rfl ?_
    gk hp
    intro _; simpa using hc

set_option hygiene false in
/-- The slow path's two tests of `hg`. -/
macro "ghg_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  split <;> rename_i hc
  · refine hG.loc k rfl rfl ?_
    gk $hp
  · refine hG.loc k rfl rfl ?_
    gk $hp))

theorem g_464 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 464) :
    GInv (step prog s k v) := by
  ghg_k hp

theorem g_540 (hG : GInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 540) :
    GInv (step prog s k v) := by
  ghg_k hp

/-! ## Every step, every reachable state -/

theorem ginv_step (h : Inv s) (hG : GInv s) (k : Fin n) (v : Nat) :
    GInv (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hG
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : gPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblG hN hx
    rw [← progL.2] at hi
    exact neutral_g hG hi ho
  | true =>
    simp only [gPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact g_20 hG k v hp
    · exact g_21 hG k v hp
    · exact g_22 h hG k v hp
    · exact g_23 h hG k v hp
    · exact g_25 hG k v hp
    · exact g_30 hG k v hp
    · exact g_48 h hG k v hp
    · exact g_49 h hG k v hp
    · exact g_53 hG k v hp
    · exact g_252 hG k v hp
    · exact g_254 h hG k v hp
    · exact g_255 hG k v hp
    · exact g_271 h hG k v hp
    · exact g_274 hG k v hp
    · exact g_275 h hG k v hp
    · exact g_276 hG k v hp
    · exact g_281 hG k v hp
    · exact g_306 hG k v hp
    · exact g_307 h hG k v hp
    · exact g_308 hG k v hp
    · exact g_309 hG k v hp
    · exact g_312 hG k v hp
    · exact g_464 hG k v hp
    · exact g_465 h hG k v hp
    · exact g_540 hG k v hp
    · exact g_543 h hG k v hp
    · exact g_545 h hG k v hp

theorem ginv_init : GInv (init n) where
  gz := fun y hy => absurd rfl hy
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init] at hq

/-- **The gate's invariant, of every reachable state.** -/
theorem ginv_reach (h : Reach prog (init n) s) : GInv s := by
  induction h with
  | refl => exact ginv_init
  | next i v hr ih => exact ginv_step (inv_reach hr) ih i v

/-! ## The theorems -/

theorem GateHeld.held {g : Store} {c : Cpu} (h : GateCpu g c) (hc : GateHeld c) : GHeld g c := by
  rcases hc with ⟨hp, hm⟩ | ⟨hp, hm⟩ | hp | hp | ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact h.gateW hp hm
  · exact h.gateG hp hm
  · exact h.gateH hp
  · exact h.gateR hp
  · exact h.gateS hp hm
  · exact h.gateT hp hm

/-- **The owner word is the gate's shadow.** -/
theorem gate_shadow (h : Reach prog (init n) s) : GateShadow s :=
  (ginv_reach h).gz

/-- **A gate held is the thread's, and its lock has no owner.** -/
theorem gate_held (h : Reach prog (init n) s) : GateHeldFree s := fun c hc => by
  obtain ⟨a1, a2⟩ := hc.held ((ginv_reach h).cpu c)
  rw [(inv_reach h).ids c] at a1
  exact ⟨a1, a2⟩

/-- **One holder to a gate.** -/
theorem gate_exclusive (h : Reach prog (init n) s) : GateExclusive s := fun c c' hc hc' e => by
  have a := (gate_held h c hc).1
  have b := (gate_held h c' hc').1
  rw [e, b] at a
  exact Fin.ext (by omega)

/-- **The one compare-and-swap of the owner word wins.** -/
theorem owner_cas_wins (h : Reach prog (init n) s) : OwnerCasWins s := fun c => by
  have hc := (ginv_reach h).cpu c
  exact ⟨fun hp => (hc.gateH (by omega)).2, hc.oldZ,
    fun hp => hc.never (Or.inl hp), fun hp => hc.never (Or.inr hp)⟩

/-- A CPU on the pop's side of the wake, to its free or hand of the
gate, holds the gate of its lock. -/
def PopHoldsGate (s : Sys n) : Prop :=
  ∀ c : Fin n, ((461 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 465) ∨
      (468 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 543) ∨ (s.cpu c).pc = 545) →
    s.g "gate" ((s.cpu c).l "l") = c.val + 1 ∧ s.g "owner" ((s.cpu c).l "l") = 0

/-- **Every pop is made with the gate in hand.** -/
theorem pop_holds_gate (h : Reach prog (init n) s) : PopHoldsGate s := fun c hp => by
  have hc := (ginv_reach h).cpu c
  obtain ⟨a1, a2⟩ := hc.gateS (by omega) (hc.hgK (by omega))
  rw [(inv_reach h).ids c] at a1
  exact ⟨a1, a2⟩

/-- **The pop's two tests of `hg` are dead**: `hg` is not 0 on the
pop's side of the wake. -/
theorem hg_tests_dead (h : Reach prog (init n) s) (c : Fin n)
    (hp : 461 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 547) : (s.cpu c).l "hg" ≠ 0 :=
  ((ginv_reach h).cpu c).hgK hp

/-- info: 'Concurrency.GateLock2.pop_holds_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_holds_gate

/-- info: 'Concurrency.GateLock2.gate_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gate_shadow

/-- info: 'Concurrency.GateLock2.gate_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gate_exclusive

/-- info: 'Concurrency.GateLock2.owner_cas_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_cas_wins

end Concurrency.GateLock2
