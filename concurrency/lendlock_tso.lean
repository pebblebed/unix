-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_tso_scan
import concurrency.turnstile2_tso

/-!
# concurrency/lendlock_tso.lean

concurrency/lendlock.lean's listing under x86-TSO (PLAN.md, "G8j";
model/DRF.lean's footprint form, as concurrency/turnstile2_tso.lean
is that family's). Proofs only: the listing, its statements and its
emitted bytes are as they were.

The words stored plainly are lendlock.lean's `plainWords` (`protW`):
the queue's (`lts`, `sobj`, `cnt`, `head`, `tail`, `tnext`, `tprev`,
`tpri`), a thread's turnstile `ts` and a CPU's `blk`. Every other
write is a read-modify-write, which drains the buffer.

The footprint (`Pend`). A CPU may have pending the words it claims
(`NFL`), in the claims of turnstile2_tso.lean's `NF` said of this
listing: the `lts` word of every lock whose chain it holds
(lendlock_inv.lean's `Holds`: its own lock's from the acquire's serve
through the block, the released lock's through the wake, the hop's
in the walk); the thread words of every thread whose `on` names
such a lock, and of the thread its wake has unlinked (280 to 335,
`popL`); the turnstile words (`sobj`, `cnt`, the levels' `head` and
`tail`) of such a lock's turnstile and of a claimed thread's; and
its own `blk`. So each plainly stored queue word of lock `b` is
written at a pc where the CPU holds `b`'s chain (`store_claimed`;
`store_holds`: every plain store is at such a pc), and two CPUs'
claims are apart because one CPU holds a chain (`Chains.one`), a
thread names one lock, an unlinked thread is one waker's and the live
threads' turnstiles are one to one but at the swap.

How apartness is had. Not by stating those facts of this listing
again: concurrency/lendlock_view_step.lean relates every reachable
state to a reachable state of turnstile2.lean's program with two
agents to a CPU (`vinv_reach`), and turnstile2_tso.lean proves there
that two agents' claims are apart (`nf_apart`). A CPU's claims here
are its two agents' claims there (`nfl_fwd`; `nfl_back` the other
way), so two CPUs' footprints are apart, and so are one CPU's
footprint and another's access to a plain word: every such access is
its agent's access to the same word, which that program's text puts
in the agent's claims (`t2_access`), but for the turnstile's first
exchange at pc 2 (turnstile2_tso.lean's `first_apart`) and five
reads no agent makes, the two scans of the level heads (95, 101,
302, 308), whose turnstile is the scanned lock's by
lendlock_tso_scan.lean, and the walk's read of `tpri` at 183, under
the hop's chain with the thread asleep there (the view's `OnK`).

`blk`: CPU `c` stores `blk[c]` at 216 and exchanges `state` at 217,
which drains; no instruction of the listing reads it (`blk_unread`),
so no CPU reads it at all, with a store pending or not. It is the
CPU's own word in the footprint.

The checks over the listing are the kernel's, by index, in one
`decide +kernel` each: which pc makes which agent's access
(`tblAcc`), which instructions write `on`, `lts` or `ts` (`tblW`),
which keep a CPU's claims across its own step (`tblOwn`), where the
plain stores are (`tblSt`, `tblHold`), where the agents' pcs are
(`tblRole`). Each runs down the listing once; the twenty pcs argued
by name read their instruction from a lemma each (`p2` to `p308`).

What is proved, for every x86-TSO state `T` the listing reaches on at
most four CPUs (n + n ≤ NTHREADS, the view's bound), of `T.view`, the
state with every store buffer drained, with `T`'s own pcs and locals
(model/DRF.lean's `drf_tso_foot`; turnstile2_tso.lean's form):

* `lendlock_view_tso`: `T.view` is a state the listing reaches under
  SC. `sc_to_tso` carries any theorem of every SC-reachable state to
  `T.view` in one line (below, "For the later grains").
* G8a's theorems: `mutual_exclusion_tso`, `release_by_owner_tso`,
  `owner_on_stack_tso`, `chain_exclusive_tso`, `two_chains_tso`,
  `no_self_wait_tso`, `flag_under_chain_tso`.
* G8b's: `wake_finds_blocked_tso`, `queue_lists_tso`,
  `waiters_flagged_tso`, `flag_while_lends_tso`.
* `pending_tso`: a buffer holds only its CPU's claims; `unprot_tso`:
  a word not stored plainly is in memory as the view has it (the
  lock's owner word, the flag, the record, `on`, `state`).

For the later grains (G8c onward). A theorem `foo : Reach prog (init
n) s → P s` of this listing gives its x86-TSO form in one line:

    theorem foo_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
        (h : ReachT prog (initT n) T) : P T.view :=
      sc_to_tso hn (fun _ hs => foo hs) h

or, where `foo` itself carries the bound, `fun _ hs => foo hn hs`.

What it does not cover: the words are the drained memory's, and a
reader outside the listing is outside the theorem; one thread per
CPU and the C compiler, as in model/DRF.lean. The bound on CPUs is
the view's, which G8a's own theorems do not have. No hardware
assumption is added.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-! ## The words stored plainly -/

def protW (x : String) : Prop := plainWords.contains x = true

theorem protW_t2 {x : String} (h : protW x) : Concurrency.Turnstile2.protW x := by
  simp only [protW, plainWords, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Concurrency.Turnstile2.protW; decide)

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## The claims -/

/-- The thread the wake has unlinked: `t`, but from the second scan
to the swap, where the scan finds the partner in `t` and keeps the
thread in `wk` (turnstile2_inv.lean's `poppedT`). -/
def popL (c : Cpu) : Nat := if 290 ≤ c.pc ∧ c.pc ≤ 298 then c.l "wk" else c.l "t"

/-- The threads a CPU claims: those whose `on` names a lock whose
chain it holds, and the one its wake has unlinked. -/
def ClaimL (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  (∃ b, Holds c b ∧ g "on" τ = b) ∨ ((280 ≤ c.pc ∧ c.pc ≤ 335) ∧ τ = popL c)

/-- The turnstiles a CPU claims: a held lock's, a claimed thread's. -/
def TClaimL (g : Store) (c : Cpu) (u : Nat) : Prop :=
  (∃ b, Holds c b ∧ g "lts" b = u ∧ u ≠ 0) ∨ ∃ τ, ClaimL g c τ ∧ g "ts" τ = u

/-- The words a CPU claims. -/
def NFL (n : Nat) (g : Store) (c : Cpu) (w : String) (x : Nat) : Prop :=
  (w = "lts" ∧ Holds c x) ∨
  (w = "blk" ∧ (x = c.id ∨ x = n + c.id)) ∨
  ((w = "tnext" ∨ w = "tprev" ∨ w = "tpri" ∨ w = "ts") ∧ ClaimL g c x) ∨
  ((w = "sobj" ∨ w = "cnt") ∧ TClaimL g c x) ∨
  ((w = "head" ∨ w = "tail") ∧ TClaimL g c (x / Concurrency.Turnstile2.NPRIO))

/-- **The footprint**: what CPU `j`'s buffer may hold. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop := NFL n s.g (s.cpu j) w x

theorem pend_prot {s : Sys n} {j : Fin n} {w : String} {x : Nat} (h : Pend s j w x) : protW w := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  all_goals unfold protW
  · decide
  · decide
  · rcases hw with rfl | rfl | rfl | rfl <;> decide
  · rcases hw with rfl | rfl <;> decide
  · rcases hw with rfl | rfl <;> decide

/-! ## The listing's text -/

/-- The writes to the words the claims read. -/
def wPcs : List Nat := [2, 38, 66, 279, 283, 296, 297]

set_option maxRecDepth 100000 in
theorem tblW : allPcs progL.1 351 (fun p => wPcs.contains p)
    (fun _ ins => ins.keepsW "on" && ins.keepsW "lts" && ins.keepsW "ts") = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every plain store is one an agent makes, or the CPU's `blk`. -/
theorem tblSt : allPcs progL.1 351 (fun _ => false)
    (fun p ins => match ins with
      | .store .. => aPcs.contains p || mPcs.contains p || p == 216
      | .switch .. | .ctxinit .. => false
      | _ => true) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Read by no instruction: the one access to `blk` is the store at
216. -/
theorem blk_text : allPcs progL.1 351 (fun _ => false)
    (fun p ins => match ins.ref? with
      | some r => r.name != "blk" || p == 216
      | none => true) = true := by
  decide +kernel

/-- The pc's access to a plain word is the same word's access by an
agent of the CPU, at the agent's pc, but at the hand-proved pcs. -/
def accB (p : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | some r => !plainWords.contains r.name || [2, 95, 101, 183, 302, 308].contains p ||
      (phiA p != 2 && rOK trA p true r &&
        match t2L.1[phiA p]? with
        | some i2 => i2.ref? == some (rnR ρa r)
        | none => false) ||
      (!hopOldB p && phiM0 p != 2 && rOK trM p false r &&
        match t2L.1[phiM0 p]? with
        | some i2 => i2.ref? == some (rnR ρm r)
        | none => false)
  | none => true

set_option maxRecDepth 100000 in
theorem tblAcc : allPcs progL.1 351 (fun _ => false) accB = true := by
  decide +kernel

/-- The local `popL` reads at a pc. -/
def popVar (p : Nat) : String := if 290 ≤ p ∧ p ≤ 298 then "wk" else "t"

/-- Across a CPU's own step, the chains it holds are held, with the
locals that name them, and so is the thread its wake has unlinked. -/
def ownB (p : Nat) (ins : Instr) : Bool :=
  ins.drains ||
  (ins.plain && ins.keepsW "on" && ins.keepsW "lts" && ins.keepsW "ts" &&
   (ins.nextPcs p).all fun q =>
    (!(decide (outerP p ∨ relP p)) || (decide (outerP q ∨ relP q) && ins.def? != some "l")) &&
    (!(decide (hopNewP p)) || (decide (hopNewP q) && ins.def? != some "l2")) &&
    (!(decide (hopOldP p)) ||
      (decide (hopOldP q) && ins.def? != some "x" && ins.def? != some "l")) &&
    (!(rg 280 335 p) || (rg 280 335 q && popVar q == popVar p && ins.def? != some (popVar p))))

def ownPcs : List Nat := [66, 82, 88, 160, 213, 283, 289, 296, 297, 298]

set_option maxRecDepth 100000 in
theorem tblOwn : allPcs progL.1 351 (fun p => ownPcs.contains p) ownB = true := by
  decide +kernel

/-! ## The agents' pcs, by table -/

def inC (p : Nat) : Bool := decide ((14 ≤ p ∧ p ≤ 40) ∨ (48 ≤ p ∧ p ≤ 123))

/-- What the agents' pc maps say, at one pc. -/
abbrev roleP (p : Nat) : Prop :=
  ((outerP p ∨ relP p) ↔ inC (phiA p) = true) ∧
  (¬ hopOldP p → ((hopNewP p ∨ p = 182) ↔ inC (phiM0 p) = true)) ∧
  (hopOldP p → inC (phiM0 p) = false) ∧
  ((280 ≤ p ∧ p ≤ 335) ↔ (71 ≤ phiA p ∧ phiA p ≤ 92)) ∧
  ((280 ≤ p ∧ p ≤ 335) → ((81 ≤ phiA p ∧ phiA p ≤ 89) ↔ (290 ≤ p ∧ p ≤ 298))) ∧
  (phiA p = 2 → p = 2)

set_option maxRecDepth 100000 in
theorem tblRole : (List.range 351).all (fun p => decide (roleP p)) = true := by
  decide +kernel

structure RoleF (p : Nat) : Prop where
  a : (outerP p ∨ relP p) ↔ inC (phiA p) = true
  m : ¬ hopOldP p → ((hopNewP p ∨ p = 182) ↔ inC (phiM0 p) = true)
  mo : hopOldP p → inC (phiM0 p) = false
  pop : (280 ≤ p ∧ p ≤ 335) ↔ (71 ≤ phiA p ∧ phiA p ≤ 92)
  popw : (280 ≤ p ∧ p ≤ 335) → ((81 ≤ phiA p ∧ phiA p ≤ 89) ↔ (290 ≤ p ∧ p ≤ 298))
  two : phiA p = 2 → p = 2

theorem roleF (p : Nat) : RoleF p := by
  by_cases hp : p < 351
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      of_decide_eq_true (List.all_eq_true.1 tblRole p (List.mem_range.2 hp))
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have ha := phiA_big (p := p) (by omega)
    have hm := phiM0_big (p := p) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ha, hm, inC] <;> simp <;> omega

/-! ## The view, and what it gives -/

/-- A reachable state, seen: the first invariant, the view and
turnstile2.lean's invariant and facts of the state seen, the walk's
read, the scans. -/
structure Seen (s : Sys n) (S : Sys (n + n)) (W : Nat → List Nat) : Prop where
  inv : Inv s
  rel : Rel s S
  t2 : Concurrency.Turnstile2.Inv S
  reach : Reach Concurrency.Turnstile2.prog (init (n + n)) S
  lists : Concurrency.Turnstile2.ListsOK S W
  cpu : ∀ c, Concurrency.Turnstile2.CpuOK S.g W (S.cpu c)
  off : Concurrency.Turnstile2.AwakeOff S
  aux : ∀ c, Concurrency.Turnstile2.Aux S.g (S.cpu c)
  onK : ∀ c, OnK s.g (s.cpu c)
  scan : SInv s

theorem seen (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    ∃ S W, Seen s S W := by
  obtain ⟨hI, hK, S, hr, hR⟩ := vinv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach hn hr
  obtain ⟨W, hL, hC⟩ := hT.lists
  exact ⟨S, W, hI, hR, hT, hr, hL, hC, Concurrency.Turnstile2.awake_off hn hr, Concurrency.Turnstile2.aux_reach hn hr, hK, sinv_reach h⟩

/-- An agent of CPU `k`. -/
def Ag (k : Fin n) (A : Fin (n + n)) : Prop := A = aI k ∨ A = mI k

theorem ag_ne {i j : Fin n} (hij : i ≠ j) {A B : Fin (n + n)} (hA : Ag i A) (hB : Ag j B) :
    A ≠ B := by
  rintro rfl
  rcases hA with rfl | rfl <;> rcases hB with e | e
  · exact hij (aI_inj e)
  · exact aI_ne_mI _ _ e
  · exact aI_ne_mI _ _ e.symm
  · exact hij (mI_inj e)

section seen
variable {S : Sys (n + n)} {W : Nat → List Nat} (hs : Seen s S W)
include hs

theorem apc (k : Fin n) : (S.cpu (aI k)).pc = phiA (s.cpu k).pc := (hs.rel.cpu k).apc

theorem a_loc (k : Fin n) {x : String} (h : tracked trA (s.cpu k).pc x = true) :
    (S.cpu (aI k)).l (ρa x) = (s.cpu k).l x := (hs.rel.cpu k).la x h

theorem m_loc (k : Fin n) {x : String} (h : tracked trM (s.cpu k).pc x = true) :
    (S.cpu (mI k)).l (ρm x) = (s.cpu k).l x := (hs.rel.cpu k).lm x h

theorem g_on (x : Nat) : S.g "on" x = s.g "on" x := hs.rel.mem.lw "on" (by decide) x
theorem g_lts (x : Nat) : S.g "lts" x = s.g "lts" x := hs.rel.mem.lw "lts" (by decide) x

omit hs in
theorem inCrit_of {c : Cpu} (h : inC c.pc = true) : Concurrency.Turnstile2.inCrit c := by
  simpa [inC, Concurrency.Turnstile2.inCrit] using h

omit hs in
theorem inC_of {c : Cpu} (h : Concurrency.Turnstile2.inCrit c) : inC c.pc = true := by
  simpa [inC, Concurrency.Turnstile2.inCrit] using h

/-- A chain the CPU holds is held by one of its agents, as that
agent's lock. -/
theorem holds_agent {k : Fin n} {b : Nat} (hb : Holds (s.cpu k) b) :
    ∃ A, Ag k A ∧ Concurrency.Turnstile2.inCrit (S.cpu A) ∧ (S.cpu A).l "l" = b := by
  have hC := hs.rel.cpu k
  rcases hb with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, hne, rfl⟩
  · refine ⟨aI k, Or.inl rfl, inCrit_of (by rw [apc hs]; exact (roleF _).a.1 hp), ?_⟩
    have := a_loc hs k (x := "l") (by
      simp only [tracked, trA, lA, rg, List.any_cons, List.any_nil, beq_self_eq_true,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      unfold outerP relP at hp; omega)
    simpa [ρa] using this
  · have hno : ¬ hopOldP (s.cpu k).pc := by unfold hopNewP at hp; unfold hopOldP; omega
    refine ⟨mI k, Or.inr rfl, inCrit_of ?_, ?_⟩
    · rw [hC.mpc, phiM_eq hno]; exact ((roleF _).m hno).1 (Or.inl hp)
    · have := m_loc hs k (x := "l2") (by
        simp only [tracked, trM, bM, rg, List.any_cons, List.any_nil, beq_self_eq_true,
          Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        unfold hopNewP at hp; omega)
      simpa [ρm] using this
  · have hpc : (S.cpu (mI k)).pc = 122 ∨ (S.cpu (mI k)).pc = 123 := by
      rw [hC.mpc]; unfold phiM; simp only [hp, hne, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]; split <;> simp
    refine ⟨mI k, Or.inr rfl, by unfold Concurrency.Turnstile2.inCrit; omega, ?_⟩
    have hk2 := hs.cpu (mI k)
    have e1 := hC.mx hp hne
    have e2 := hk2.bChain (by omega)
    have hr := hk2.lRange (by omega)
    have hx := (hs.inv.cpu k).xB (by unfold hopOldP at hp; omega)
    exact chain_inj hx.2 _ hr.1 hr.2 (e2.symm.trans e1)

/-- From 280 to 335 the thread's agent is at the wake's 71 to 92,
with the CPU's unlinked thread its own. -/
theorem popped_agent {k : Fin n} (hp : 280 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 335) :
    (71 ≤ (S.cpu (aI k)).pc ∧ (S.cpu (aI k)).pc ≤ 92) ∧
      popL (s.cpu k) = Concurrency.Turnstile2.poppedT (S.cpu (aI k)) := by
  have hr := roleF (s.cpu k).pc
  refine ⟨by rw [apc hs]; exact hr.pop.1 hp, ?_⟩
  unfold popL Concurrency.Turnstile2.poppedT
  rw [apc hs]
  by_cases hw : 290 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298
  · rw [ite_t hw, ite_t ((hr.popw hp).2 hw)]
    have := a_loc hs k (x := "wk") (by
      simp only [tracked, trA, rg, List.any_cons, List.any_nil, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; simp; omega)
    simpa [ρa] using this.symm
  · rw [ite_f hw, ite_f (fun h => hw ((hr.popw hp).1 h))]
    have := a_loc hs k (x := "t") (by
      simp only [tracked, trA, rg, List.any_cons, List.any_nil, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; simp; omega)
    simpa [ρa] using this.symm

/-- A thread that names a lock is a real one. -/
theorem on_real {τ : Nat} (h0 : S.g "on" τ ≠ 0) : τ ≤ n := by
  by_cases hl : Concurrency.Turnstile2.live S τ
  · obtain ⟨c, e, _⟩ := hl
    rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [aI] at e; omega
    · have hr := phiM_range (s.cpu j)
      rw [← (hs.rel.cpu j).mpc] at hr
      have := hs.off (mI j) (by omega)
      rw [e] at this; exact absurd this h0
  · exact absurd (hs.lists.ownDead τ hl).2 h0

/-- A thread an agent claims is real. -/
theorem claim_real {A : Fin (n + n)} {τ : Nat} (h : Concurrency.Turnstile2.Claim S A τ) : τ ≤ n := by
  rcases h with ⟨hc, hon | ⟨hp, rfl⟩⟩
  · refine on_real hs ?_
    rw [hon]; have := Concurrency.Turnstile2.l_pos hs.cpu A hc; omega
  · exact popped_real hs.rel hs.lists A (by unfold Concurrency.Turnstile2.popping; omega)

theorem g_ts {A : Fin (n + n)} {τ : Nat} (h : Concurrency.Turnstile2.Claim S A τ) : S.g "ts" τ = s.g "ts" τ :=
  hs.rel.mem.ts τ (claim_real hs h)

/-! ### Forward: a CPU's claims are its agents' -/

theorem claimL_fwd {k : Fin n} {τ : Nat} (h : ClaimL s.g (s.cpu k) τ) :
    ∃ A, Ag k A ∧ Concurrency.Turnstile2.Claim S A τ := by
  rcases h with ⟨b, hb, hon⟩ | ⟨hp, rfl⟩
  · obtain ⟨A, hA, hc, hl⟩ := holds_agent hs hb
    exact ⟨A, hA, hc, Or.inl (by rw [g_on hs, hon, hl])⟩
  · obtain ⟨hr, he⟩ := popped_agent hs hp
    exact ⟨aI k, Or.inl rfl, by unfold Concurrency.Turnstile2.inCrit; omega, Or.inr ⟨hr, he⟩⟩

theorem tclaimL_fwd {k : Fin n} {u : Nat} (h : TClaimL s.g (s.cpu k) u) :
    ∃ A, Ag k A ∧ Concurrency.Turnstile2.TClaim S A u := by
  rcases h with ⟨b, hb, hl, h0⟩ | ⟨τ, hτ, hu⟩
  · obtain ⟨A, hA, hc, he⟩ := holds_agent hs hb
    exact ⟨A, hA, hc, Or.inl ⟨by rw [he, g_lts hs, hl], h0⟩⟩
  · obtain ⟨A, hA, hc⟩ := claimL_fwd hs hτ
    exact ⟨A, hA, hc.1, Or.inr ⟨τ, hc, by rw [g_ts hs hc, hu]⟩⟩

theorem nfl_fwd {k : Fin n} {w : String} {x : Nat} (h : NFL n s.g (s.cpu k) w x) :
    ∃ A, Ag k A ∧ Concurrency.Turnstile2.NF S A w x := by
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, hx | hx⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩
  · obtain ⟨A, hA, hc, hl⟩ := holds_agent hs hb
    exact ⟨A, hA, Or.inl ⟨rfl, hc, hl.symm⟩⟩
  · exact ⟨aI k, Or.inl rfl, Or.inr (Or.inl ⟨rfl, by rw [hx, (hs.rel.cpu k).aid]⟩)⟩
  · exact ⟨mI k, Or.inr rfl, Or.inr (Or.inl ⟨rfl, by rw [hx, (hs.rel.cpu k).mid]⟩)⟩
  · obtain ⟨A, hA, hc⟩ := claimL_fwd hs hc
    exact ⟨A, hA, Concurrency.Turnstile2.nf_thr hw hc⟩
  · obtain ⟨A, hA, hc⟩ := tclaimL_fwd hs hc
    exact ⟨A, hA, Concurrency.Turnstile2.nf_ts hw hc⟩
  · obtain ⟨A, hA, hc⟩ := tclaimL_fwd hs hc
    exact ⟨A, hA, Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hc⟩)))⟩

/-! ### Back: an agent's claims are its CPU's -/

theorem role_back {k : Fin n} {A : Fin (n + n)} (hA : Ag k A) (hc : Concurrency.Turnstile2.inCrit (S.cpu A)) :
    Holds (s.cpu k) ((S.cpu A).l "l") := by
  have hC := hs.rel.cpu k
  rcases hA with rfl | rfl
  · have hp := (roleF (s.cpu k).pc).a.2 (by rw [← apc hs]; exact inC_of hc)
    have := a_loc hs k (x := "l") (by
      simp only [tracked, trA, lA, rg, List.any_cons, List.any_nil, beq_self_eq_true,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      unfold outerP relP at hp; omega)
    simp only [ρa] at this; simp at this
    rw [this]; exact Or.inl ⟨hp, rfl⟩
  · by_cases hh : hopOldP (s.cpu k).pc ∧ (s.cpu k).l "x" ≠ (s.cpu k).l "l"
    · have hpc : (S.cpu (mI k)).pc = 122 ∨ (S.cpu (mI k)).pc = 123 := by
        rw [hC.mpc]; unfold phiM; simp only [hh, ne_eq, not_false_eq_true, and_self,
          ↓reduceIte]; split <;> simp
      have hk2 := hs.cpu (mI k)
      have e1 := hC.mx hh.1 hh.2
      have e2 := hk2.bChain (by omega)
      have hr := hk2.lRange (by omega)
      have hx := (hs.inv.cpu k).xB (by unfold hopOldP at hh; omega)
      rw [chain_inj hx.2 _ hr.1 hr.2 (e2.symm.trans e1)]; exact hopHolds hh.1 hh.2
    · have hpm : phiM (s.cpu k) = phiM0 (s.cpu k).pc := by
        unfold phiM; rw [ite_f hh]
      have hin := inC_of hc
      rw [hC.mpc, hpm] at hin
      by_cases ho : hopOldP (s.cpu k).pc
      · rw [(roleF _).mo ho] at hin; exact absurd hin (by simp)
      · rcases ((roleF _).m ho).2 hin with hp | hp
        · have := m_loc hs k (x := "l2") (by
            simp only [tracked, trM, bM, rg, List.any_cons, List.any_nil, beq_self_eq_true,
              Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
            unfold hopNewP at hp; omega)
          simp only [ρm] at this; simp at this
          rw [this]; exact Or.inr (Or.inl ⟨hp, rfl⟩)
        · exact ((hs.inv.cpu k).dead (Or.inr hp)).elim

theorem claim_back {k : Fin n} {A : Fin (n + n)} (hA : Ag k A) {τ : Nat}
    (h : Concurrency.Turnstile2.Claim S A τ) : ClaimL s.g (s.cpu k) τ := by
  rcases h with ⟨hc, hon | ⟨hp, rfl⟩⟩
  · exact Or.inl ⟨_, role_back hs hA hc, by rw [← g_on hs, hon]⟩
  · rcases hA with rfl | rfl
    · have hr := (roleF (s.cpu k).pc).pop.2 (by rw [← apc hs]; exact hp)
      exact Or.inr ⟨hr, (popped_agent hs hr).2.symm⟩
    · have := phiM_range (s.cpu k)
      rw [← (hs.rel.cpu k).mpc] at this; omega

theorem tclaim_back {k : Fin n} {A : Fin (n + n)} (hA : Ag k A) {u : Nat}
    (h : Concurrency.Turnstile2.TClaim S A u) : TClaimL s.g (s.cpu k) u := by
  rcases h with ⟨hc, ⟨hl, h0⟩ | ⟨τ, hτ, hu⟩⟩
  · exact Or.inl ⟨_, role_back hs hA hc, by rw [← g_lts hs, hl], h0⟩
  · exact Or.inr ⟨τ, claim_back hs hA hτ, by rw [← g_ts hs hτ, hu]⟩

theorem nfl_back {k : Fin n} {A : Fin (n + n)} (hA : Ag k A) {w : String} {x : Nat}
    (h : Concurrency.Turnstile2.NF S A w x) : NFL n s.g (s.cpu k) w x := by
  rcases h with ⟨rfl, hc, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩
  · exact Or.inl ⟨rfl, role_back hs hA hc⟩
  · rcases hA with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, Or.inl (hs.rel.cpu k).aid⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (hs.rel.cpu k).mid⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hw, claim_back hs hA hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, tclaim_back hs hA hc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, tclaim_back hs hA hc⟩)))

end seen

/-! ## The instructions argued by name -/

theorem p2 : prog[2]? = some (.xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1))) := by
  rw [progL.2]; rfl
theorem p38 : prog[38]? = some (.xchg "_" (Ref.at "on" (.var "self")) (.var "l")) := by
  rw [progL.2]; rfl
theorem p82 : prog[82]? = some (.br .tt 215) := by rw [progL.2]; rfl
theorem p88 : prog[88]? = some (.br (.ne (.var "x") (.var "l")) 93) := by rw [progL.2]; rfl
theorem p101 : prog[101]? = some (.load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4))
    (.var "q")))) := by rw [progL.2]; rfl
theorem p160 : prog[160]? = some (.br (.ne (.var "x") (.var "l")) 165) := by rw [progL.2]; rfl
theorem p183 : prog[183]? = some (.load "q" (Ref.at "tpri" (.var "o"))) := by rw [progL.2]; rfl
theorem p213 : prog[213]? = some (.assign "x" (.var "l2")) := by rw [progL.2]; rfl
theorem p216 : prog[216]? = some (.store (Ref.at "blk" .cpu) (.var "ch")) := by rw [progL.2]; rfl
theorem p279 : prog[279]? = some (.xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0)) := by
  rw [progL.2]; rfl
theorem p289 : prog[289]? = some (.assign "wk" (.var "t")) := by rw [progL.2]; rfl
theorem p296 : prog[296]? = some (.store (Ref.at "ts" (.var "wk")) (.var "m")) := by
  rw [progL.2]; rfl
theorem p297 : prog[297]? = some (.store (Ref.at "ts" (.var "t")) (.var "tq")) := by
  rw [progL.2]; rfl
theorem p298 : prog[298]? = some (.assign "t" (.var "wk")) := by rw [progL.2]; rfl
theorem p308 : prog[308]? = some (.load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4))
    (.var "q")))) := by rw [progL.2]; rfl

theorem ins_eq {p : Nat} {ins ins' : Instr} (h : prog[p]? = some ins) (h' : prog[p]? = some ins') :
    ins = ins' := by rw [h] at h'; exact Option.some.inj h'

theorem pc_lt {k : Fin n} {ins : Instr} (h : prog[(s.cpu k).pc]? = some ins) :
    (s.cpu k).pc < 351 := by
  have := (List.getElem?_eq_some_iff.1 h).1; rwa [prog_length] at this

/-! ## A CPU's claims, kept -/

theorem NFL.of {g g' : Store} {c c' : Cpu} {w : String} {x : Nat}
    (hH : ∀ b, Holds c b → Holds c' b) (hid : c'.id = c.id)
    (hC : ∀ τ, ClaimL g c τ → ClaimL g' c' τ) (hT : ∀ u, TClaimL g c u → TClaimL g' c' u)
    (h : NFL n g c w x) : NFL n g' c' w x := by
  rcases h with ⟨hw, hb⟩ | ⟨hw, hx⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩
  · exact Or.inl ⟨hw, hH _ hb⟩
  · exact Or.inr (Or.inl ⟨hw, by rw [hid]; exact hx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hw, hC _ h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hT _ h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hT _ h⟩)))

/-- The claims across a change of memory that touches no claimed
`on` or `ts` word and no held lock's `lts` word that names a
turnstile. -/
theorem NFL.frame {g g' : Store} {c : Cpu} {w : String} {x : Nat}
    (hon : ∀ τ, (∃ b, Holds c b ∧ g "on" τ = b) → g' "on" τ = g "on" τ)
    (hlts : ∀ b, Holds c b → g "lts" b ≠ 0 → g' "lts" b = g "lts" b)
    (hts : ∀ τ, ClaimL g c τ → g' "ts" τ = g "ts" τ) (h : NFL n g c w x) : NFL n g' c w x := by
  have hC : ∀ τ, ClaimL g c τ → ClaimL g' c τ := by
    rintro τ (⟨b, hb, e⟩ | hp)
    · exact Or.inl ⟨b, hb, by rw [hon τ ⟨b, hb, e⟩, e]⟩
    · exact Or.inr hp
  refine NFL.of (fun _ h => h) rfl hC ?_ h
  rintro u (⟨b, hb, e, h0⟩ | ⟨τ, hτ, e⟩)
  · exact Or.inl ⟨b, hb, by rw [hlts b hb (by rw [e]; exact h0), e], h0⟩
  · exact Or.inr ⟨τ, hC τ hτ, by rw [hts τ hτ, e]⟩

theorem popL_var (c : Cpu) : popL c = c.l (popVar c.pc) := by
  unfold popL popVar; split <;> rfl

/-- The claims across a step that writes none of the words they read
and keeps the chains and the unlinked thread. -/
theorem NFL.mono {g : Store} {c c' : Cpu} {w : String} {x : Nat}
    (hH : ∀ b, Holds c b → Holds c' b)
    (hP : (280 ≤ c.pc ∧ c.pc ≤ 335) → (280 ≤ c'.pc ∧ c'.pc ≤ 335) ∧ popL c' = popL c)
    (hid : c'.id = c.id) (h : NFL n g c w x) : NFL n g c' w x := by
  have hC : ∀ τ, ClaimL g c τ → ClaimL g c' τ := by
    rintro τ (⟨b, hb, e⟩ | ⟨hp, rfl⟩)
    · exact Or.inl ⟨b, hH b hb, e⟩
    · exact Or.inr ⟨(hP hp).1, (hP hp).2.symm⟩
  refine NFL.of hH hid hC ?_ h
  rintro u (⟨b, hb, e, h0⟩ | ⟨τ, hτ, e⟩)
  · exact Or.inl ⟨b, hH b hb, e, h0⟩
  · exact Or.inr ⟨τ, hC τ hτ, e⟩

/-- The table's conditions on one step, sound. -/
theorem holds_keep {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : ((!(decide (outerP c.pc ∨ relP c.pc)) ||
        (decide (outerP c'.pc ∨ relP c'.pc) && d != some "l")) &&
      (!(decide (hopNewP c.pc)) || (decide (hopNewP c'.pc) && d != some "l2")) &&
      (!(decide (hopOldP c.pc)) ||
        (decide (hopOldP c'.pc) && d != some "x" && d != some "l"))) = true) :
    ∀ b, Holds c b → Holds c' b := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  rintro b (⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, hne, rfl⟩)
  · rcases k1 with k1 | ⟨k1, k1'⟩
    · exact absurd hp k1
    · exact Or.inl ⟨k1, (hl _ k1').symm⟩
  · rcases k2 with k2 | ⟨k2, k2'⟩
    · exact absurd hp k2
    · exact Or.inr (Or.inl ⟨k2, (hl _ k2').symm⟩)
  · rcases k3 with k3 | ⟨⟨k3, k3'⟩, k3''⟩
    · exact absurd hp k3
    · refine Or.inr (Or.inr ⟨k3, by rw [hl _ k3', hl _ k3'']; exact hne, (hl _ k3').symm⟩)

theorem pop_keep {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (!(rg 280 335 c.pc) || (rg 280 335 c'.pc && popVar c'.pc == popVar c.pc &&
      d != some (popVar c.pc))) = true) :
    (280 ≤ c.pc ∧ c.pc ≤ 335) → (280 ≤ c'.pc ∧ c'.pc ≤ 335) ∧ popL c' = popL c := by
  intro hp
  simp only [rg, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hk
  rcases hk with hk | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd hp hk
  · exact ⟨h1, by rw [popL_var, popL_var, h2, hl _ h3]⟩

theorem store_cpu {g : Store} {c : Cpu} {v : Nat} {r : Ref} {e : Expr} :
    (execInstr g c v (.store r e)).2.pc = c.pc + 1 ∧ (execInstr g c v (.store r e)).2.l = c.l ∧
      (execInstr g c v (.store r e)).2.id = c.id := ⟨rfl, rfl, rfl⟩

theorem NFL.of2 {g g' : Store} {c c' : Cpu} {w : String} {x : Nat}
    (hH : ∀ b, Holds c b → Holds c' b) (hid : c'.id = c.id) (hon : ∀ τ, g' "on" τ = g "on" τ)
    (hP : (280 ≤ c.pc ∧ c.pc ≤ 335) → (280 ≤ c'.pc ∧ c'.pc ≤ 335) ∧ popL c' = popL c)
    (hT : (∀ τ, ClaimL g c τ → ClaimL g' c' τ) → ∀ u, TClaimL g c u → TClaimL g' c' u)
    (h : NFL n g c w x) : NFL n g' c' w x := by
  have hC : ∀ τ, ClaimL g c τ → ClaimL g' c' τ := by
    rintro τ (⟨b, hb, e⟩ | ⟨hp, rfl⟩)
    · exact Or.inl ⟨b, hH b hb, by rw [hon]; exact e⟩
    · exact Or.inr ⟨(hP hp).1, (hP hp).2.symm⟩
  exact NFL.of hH hid hC (hT hC) h

/-! ## Accesses -/

section seen2
variable {S : Sys (n + n)} {W : Nat → List Nat} (hs : Seen s S W)
include hs

/-- An agent's access to a plain word is to a word it claims
(turnstile2.lean's text: a store, a load of `ldList`, or pc 2). -/
theorem t2_access {A : Fin (n + n)} {i2 : Instr} {r : Ref}
    (hi : Concurrency.Turnstile2.prog[(S.cpu A).pc]? = some i2) (hrf : i2.ref? = some r) (hp : Concurrency.Turnstile2.protW r.name)
    (h2 : (S.cpu A).pc ≠ 2) : Concurrency.Turnstile2.NF S A r.name (r.eval (S.cpu A)) := by
  have ht := Concurrency.Turnstile2.text_at hi
  simp only [Concurrency.Turnstile2.textB, hrf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht.1.2 with ((hnp | hst) | h2') | hld
  · simp only [Bool.not_eq_true'] at hnp
    exact absurd hp (by unfold Concurrency.Turnstile2.protW; rw [hnp]; decide)
  · obtain ⟨r', e', rfl⟩ := Instr.isStore_eq hst
    simp only [Instr.ref?, Option.some.injEq] at hrf
    subst hrf
    exact Concurrency.Turnstile2.pend_nf hs.cpu (hs.aux A) (Concurrency.Turnstile2.store_in_pend hs.lists hs.cpu (hs.aux A) hi)
  · exact absurd h2' h2
  · cases i2 with
    | load x r' =>
      simp only [Instr.ref?, Option.some.injEq] at hrf
      subst hrf
      exact Concurrency.Turnstile2.load_nf hs.lists hs.cpu (by simpa using hld)
    | _ => simp at hld

omit hs in
theorem t2L_eq : Concurrency.Turnstile2.prog = t2L.1 := t2L.2

/-- The five reads no agent makes, as claims of the reading CPU. -/
theorem hand_nfl {i : Fin n} {ins : Instr} {r : Ref} (hi : prog[(s.cpu i).pc]? = some ins)
    (hrf : ins.ref? = some r)
    (hp : (s.cpu i).pc = 95 ∨ (s.cpu i).pc = 101 ∨ (s.cpu i).pc = 183 ∨ (s.cpu i).pc = 302 ∨
      (s.cpu i).pc = 308) :
    NFL n s.g (s.cpu i) r.name (r.eval (s.cpu i)) := by
  have hk := hs.inv.cpu i
  have hc := hs.scan i
  rcases hp with hp | hp | hp | hp | hp
  · cases ins_eq hi (by rw [hp]; exact p95)
    simp only [Instr.ref?, Option.some.injEq] at hrf; subst hrf
    refine Or.inl ⟨rfl, ?_⟩
    simp only [Ref.eval_at, Expr.eval]
    by_cases hx : (s.cpu i).l "x" = (s.cpu i).l "l"
    · rw [hx]; exact outHolds (by unfold outerP; omega)
    · exact hopHolds (by unfold hopOldP; omega) hx
  · cases ins_eq hi (by rw [hp]; exact p101)
    simp only [Instr.ref?, Option.some.injEq] at hrf; subst hrf
    have hq := hk.qP (by omega)
    have hpp := hk.pB (by omega)
    have hw := hc.wq (by omega)
    have hz := hc.wz (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨_, scan_holds_w (by omega), ?_⟩⟩)))
    simp only [Ref.eval_at, Expr.eval, Concurrency.Turnstile2.NPRIO]
    simp only [NPRIO, Concurrency.Lend.NPRIO] at hpp
    refine ⟨?_, by omega⟩
    rw [← hw]; omega
  · cases ins_eq hi (by rw [hp]; exact p183)
    simp only [Instr.ref?, Option.some.injEq] at hrf; subst hrf
    refine Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨(s.cpu i).l "l2",
      Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩), ?_⟩⟩))
    simp only [Ref.eval_at, Expr.eval]
    exact (hs.onK i).2 (by omega)
  · cases ins_eq hi (by rw [hp]; exact p302)
    simp only [Instr.ref?, Option.some.injEq] at hrf; subst hrf
    exact Or.inl ⟨rfl, relHolds (by unfold relP; omega)⟩
  · cases ins_eq hi (by rw [hp]; exact p308)
    simp only [Instr.ref?, Option.some.injEq] at hrf; subst hrf
    have hq := hc.rqp (by omega)
    have hpp := hc.rp (by omega)
    have hw := hc.rq (by omega)
    have hz := hc.rz (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨_, scan_holds_r (by omega), ?_⟩⟩)))
    simp only [Ref.eval_at, Expr.eval, Concurrency.Turnstile2.NPRIO]
    simp only [NPRIO, Concurrency.Lend.NPRIO] at hpp
    refine ⟨?_, by omega⟩
    rw [← hw]; omega

/-- Every access to a plain word but the turnstile's first exchange is
to a word one of the accessing CPU's agents claims. -/
theorem access_nf {i : Fin n} {ins : Instr} {r : Ref} (hi : prog[(s.cpu i).pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name) (h2 : (s.cpu i).pc ≠ 2) :
    ∃ A, Ag i A ∧ Concurrency.Turnstile2.NF S A r.name (r.eval (s.cpu i)) := by
  obtain ⟨ins', hi', ho⟩ := allPcs_get tblAcc (pc_lt hi) rfl
  rw [← progL.2] at hi'
  cases ins_eq hi hi'
  simp only [accB, hrf, Bool.or_eq_true, Bool.not_eq_true'] at ho
  rcases ho with ((h1 | h1) | h1) | h1
  · unfold protW at hp; rw [hp] at h1; exact absurd h1 (by simp)
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at h1
    have : (s.cpu i).pc = 95 ∨ (s.cpu i).pc = 101 ∨ (s.cpu i).pc = 183 ∨ (s.cpu i).pc = 302 ∨
        (s.cpu i).pc = 308 := by omega
    exact nfl_fwd hs (hand_nfl hs hi hrf this)
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨hne, hok⟩, hm⟩ := h1
    split at hm
    · rename_i i2 heq
      simp only [beq_iff_eq] at hm
      have hC := hs.rel.cpu i
      have hi2 : Concurrency.Turnstile2.prog[(S.cpu (aI i)).pc]? = some i2 := by rw [hC.apc, t2L_eq]; exact heq
      obtain ⟨he, hn⟩ := ref_rn hC.la (fun _ => hC.aid) hok
      have := t2_access hs hi2 hm (by rw [hn]; exact protW_t2 hp) (by rw [hC.apc]; exact hne)
      rw [he, hn] at this
      exact ⟨aI i, Or.inl rfl, this⟩
    · exact absurd hm (by simp)
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1
    obtain ⟨⟨⟨hho, hne⟩, hok⟩, hm⟩ := h1
    split at hm
    · rename_i i2 heq
      simp only [beq_iff_eq] at hm
      have hC := hs.rel.cpu i
      have hpm : (S.cpu (mI i)).pc = phiM0 (s.cpu i).pc := by rw [hC.mpc]; exact phiM_at rfl hho
      have hi2 : Concurrency.Turnstile2.prog[(S.cpu (mI i)).pc]? = some i2 := by rw [hpm, t2L_eq]; exact heq
      obtain ⟨he, hn⟩ := ref_rn hC.lm (fun h => by simp at h) hok
      have := t2_access hs hi2 hm (by rw [hn]; exact protW_t2 hp) (by rw [hpm]; exact hne)
      rw [he, hn] at this
      exact ⟨mI i, Or.inr rfl, this⟩
    · exact absurd hm (by simp)

end seen2

/-! ## Across a step -/

theorem step_frame {k : Fin n} {v : Nat} {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins)
    (hpl : ins.plain = true) {w : String} {y : Nat}
    (hw : ∀ r, ins.wref? = some r → ¬ (w = r.name ∧ y = r.eval (s.cpu k))) :
    (step prog s k v).g w y = s.g w y := by
  rw [step_plain hi hpl]; exact Wait.exec_g_frame ins s.g (s.cpu k) v hw

/-- Another CPU's claims across a write of one word: a claimed `on`
or `ts` word, or a held lock's `lts` word, is not the one written. -/
theorem keep_other_w {k : Fin n} {v : Nat} {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins)
    (hpl : ins.plain = true) {r : Ref} (hr : ins.wref? = some r) {c : Cpu} {w : String} {x : Nat}
    (hon : r.name = "on" → ¬ ∃ b, Holds c b ∧ s.g "on" (r.eval (s.cpu k)) = b)
    (hlts : r.name = "lts" → ∀ b, Holds c b → b ≠ r.eval (s.cpu k))
    (hts : r.name = "ts" → ¬ ClaimL s.g c (r.eval (s.cpu k)))
    (h : NFL n s.g c w x) : NFL n (step prog s k v).g c w x := by
  have hw : ∀ w0 y, (w0 = r.name → y ≠ r.eval (s.cpu k)) → (step prog s k v).g w0 y = s.g w0 y :=
    fun w0 y hne => step_frame hi hpl fun r' hr' ⟨e1, e2⟩ => by
      rw [hr] at hr'; cases hr'; exact hne e1 e2
  refine NFL.frame (fun τ hτ => hw _ _ fun e1 e2 => hon e1.symm (e2 ▸ hτ))
    (fun b hb _ => hw _ _ fun e1 e2 => hlts e1.symm b hb e2)
    (fun τ hτ => hw _ _ fun e1 e2 => hts e1.symm (e2 ▸ hτ)) h

section seen3
variable {S : Sys (n + n)} {W : Nat → List Nat} (hs : Seen s S W)
include hs

theorem not_claimed {j k : Fin n} (hjk : j ≠ k) {A : Fin (n + n)} (hA : Ag k A) {τ : Nat}
    (hk : Concurrency.Turnstile2.Claim S A τ) : ¬ ClaimL s.g (s.cpu j) τ := fun hj => by
  obtain ⟨B, hB, hc⟩ := claimL_fwd hs hj
  exact Concurrency.Turnstile2.claim_apart hs.t2 hs.lists hs.cpu (ag_ne hjk hB hA) hc hk

theorem holds_pos {k : Fin n} {b : Nat} (hb : Holds (s.cpu k) b) : 1 ≤ b := by
  obtain ⟨A, -, hc, hl⟩ := holds_agent hs hb
  rw [← hl]; exact Concurrency.Turnstile2.l_pos hs.cpu A hc

theorem a_l {k : Fin n} (h : lA (s.cpu k).pc = true) : (S.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
  simpa [ρa] using a_loc hs k (x := "l") (by simp [tracked, trA, h])

theorem a_t {k : Fin n} (h : 265 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 335) :
    (S.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
  simpa [ρa] using a_loc hs k (x := "t") (by
    simp only [tracked, trA, rg, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]; simp; omega)

theorem a_wk {k : Fin n} (h : 290 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) :
    (S.cpu (aI k)).l "w" = (s.cpu k).l "wk" := by
  simpa [ρa] using a_loc hs k (x := "wk") (by
    simp only [tracked, trA, rg, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]; simp; omega)

theorem a_tq {k : Fin n} (h : 260 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 300) :
    (S.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
  simpa [ρa] using a_loc hs k (x := "tq") (by
    simp only [tracked, trA, rg, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]; simp; omega)

omit hs in
theorem lA_of {p : Nat} (h : (24 ≤ p ∧ p ≤ 35) ∨ (37 ≤ p ∧ p ≤ 224) ∨ (242 ≤ p ∧ p ≤ 344)) :
    lA p = true := by
  simp only [lA, rg, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- **Another CPU's step keeps a CPU's claims.** -/
theorem keep_other {j k : Fin n} (hjk : j ≠ k) (v : Nat) {w : String} {x : Nat}
    (hp : Pend s j w x) : Pend (step prog s k v) j w x := by
  unfold Pend at hp ⊢
  rw [step_cpu_ne s k j v hjk]
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hp
  cases hw : wPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblW (by omega) hw
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    have hk : ∀ w0, (w0 = "on" ∨ w0 = "lts" ∨ w0 = "ts") → ∀ y,
        (step prog s k v).g w0 y = s.g w0 y := by
      rintro w0 (rfl | rfl | rfl) y <;>
        exact step_keepsW (fun i hi' => by rw [hi] at hi'; cases hi'; assumption) y
    exact NFL.frame (fun τ _ => hk _ (Or.inl rfl) τ) (fun b _ _ => hk _ (Or.inr (Or.inl rfl)) b)
      (fun τ _ => hk _ (Or.inr (Or.inr rfl)) τ) hp
  | true =>
  have hC := hs.rel.cpu k
  simp only [wPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hw
  rcases hw with hq | hq | hq | hq | hq | hq | hq
  · -- 2: the turnstile's first exchange, of a thread not yet live
    refine keep_other_w (by rw [hq]; exact p2) rfl rfl (fun h => by simp at h)
      (fun h => by simp at h) (fun _ hc => ?_) hp
    obtain ⟨B, -, hcl⟩ := claimL_fwd hs hc
    obtain ⟨c', e, h3⟩ := Concurrency.Turnstile2.claim_live hs.lists hs.cpu hcl
    simp only [Ref.eval_at, Expr.eval, hs.inv.ids k] at e
    rcases agent_cases c' with ⟨j', rfl⟩ | ⟨j', rfl⟩
    · have : j' = k := Fin.ext (by simp only [aI] at e; omega)
      subst this
      rw [apc hs, hq] at h3; simp [phiA] at h3
    · simp only [mI] at e; omega
  · -- 38: a block's exchange on its own thread's `on`, which is 0
    refine keep_other_w (by rw [hq]; exact p38) rfl rfl (fun _ => ?_) (fun h => by simp at h)
      (fun h => by simp at h) hp
    rintro ⟨b, hb, hon⟩
    have hz := hs.off (aI k) (by rw [apc hs, hq]; decide)
    simp only [aI] at hz
    rw [g_on hs, ← hs.inv.ids k, ← (hs.inv.cpu k).selfId (by omega)] at hz
    simp only [Ref.eval_at, Expr.eval] at hon
    have := holds_pos hs hb; omega
  · -- 66: the block's donation, under its own lock's chain
    exact keep_other_w (by rw [hq]; exact p66) rfl rfl (fun h => by simp at h)
      (fun _ b hb => by exact holds_ne hs.inv hjk hb (outHolds (c := s.cpu k) (by unfold outerP; omega)))
      (fun h => by simp at h) hp
  · -- 279: the wake's exchange on `on`, of its own lock's thread
    refine keep_other_w (by rw [hq]; exact p279) rfl rfl (fun _ => ?_) (fun h => by simp at h)
      (fun h => by simp at h) hp
    rintro ⟨b, hb, hon⟩
    have hpa : (S.cpu (aI k)).pc = 70 := by rw [apc hs, hq]; rfl
    have h70 := (hs.cpu (aI k)).onPop (Or.inr ⟨by omega, by omega⟩)
    rw [a_t hs (k := k) (by omega), a_l hs (k := k) (lA_of (by omega)), g_on hs] at h70
    simp only [Ref.eval_at, Expr.eval] at hon
    rw [h70] at hon
    exact holds_ne hs.inv hjk hb (relHolds (c := s.cpu k) (by unfold relP; omega)) hon.symm
  · -- 283: the last sleeper's turnstile handed back
    exact keep_other_w (by rw [hq]; exact p283) rfl rfl (fun h => by simp at h)
      (fun _ b hb => by exact holds_ne hs.inv hjk hb (relHolds (c := s.cpu k) (by unfold relP; omega)))
      (fun h => by simp at h) hp
  · -- 296: the woken thread's turnstile, the woken thread its waker's
    refine keep_other_w (by rw [hq]; exact p296) rfl rfl (fun h => by simp at h)
      (fun h => by simp at h) (fun _ => ?_) hp
    obtain ⟨hr, he⟩ := popped_agent hs (k := k) (by omega)
    have hpl : popL (s.cpu k) = (s.cpu k).l "wk" := by unfold popL; rw [ite_t (by omega)]
    simp only [Ref.eval_at, Expr.eval]
    exact not_claimed hs hjk (Or.inl rfl) (Concurrency.Turnstile2.claim_pop hr (by rw [← he, hpl]))
  · -- 297: the partner's turnstile, the partner asleep on the lock
    refine keep_other_w (by rw [hq]; exact p297) rfl rfl (fun h => by simp at h)
      (fun h => by simp at h) (fun _ => ?_) hp
    have hpa : (S.cpu (aI k)).pc = 88 := by rw [apc hs, hq]; rfl
    have := Concurrency.Turnstile2.claim_t88 hs.lists hs.cpu hpa
    rw [a_t hs (k := k) (by omega)] at this
    simp only [Ref.eval_at, Expr.eval]
    exact not_claimed hs hjk (Or.inl rfl) this

end seen3

section seen4
variable {S : Sys (n + n)} {W : Nat → List Nat} (hs : Seen s S W)
include hs

omit hs in
/-- The CPU after one of its own plain instructions, and memory. -/
theorem own_eq {k : Fin n} {v : Nat} {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins)
    (hpl : ins.plain = true) {w : String} {x : Nat} :
    Pend (step prog s k v) k w x ↔
      NFL n (execInstr s.g (s.cpu k) v ins).1 (execInstr s.g (s.cpu k) v ins).2 w x := by
  unfold Pend; rw [step_plain hi hpl]; simp only [upd_same]

theorem claim_popped {k : Fin n} (hp : 280 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 335) :
    Concurrency.Turnstile2.Claim S (aI k) (popL (s.cpu k)) := by
  obtain ⟨hr, he⟩ := popped_agent hs hp
  exact Concurrency.Turnstile2.claim_pop hr he

/-- **A CPU's own step that does not drain keeps its claims.** -/
theorem keep_own {k : Fin n} {v : Nat} {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins)
    (hdr : ins.drains = false) {w : String} {x : Nat} (hp : Pend s k w x) :
    Pend (step prog s k v) k w x := by
  have hN := pc_lt hi
  unfold Pend at hp
  cases ho : ownPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins', hi', hk⟩ := allPcs_get tblOwn hN ho
    rw [← progL.2] at hi'
    cases ins_eq hi hi'
    simp only [ownB, hdr, Bool.false_or] at hk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      List.all_eq_true] at hk
    obtain ⟨⟨⟨⟨hpl, h1⟩, h2⟩, h3⟩, hq⟩ := hk
    rw [own_eq hi hpl]
    have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    rw [Bool.and_eq_true] at hq'
    have hm := NFL.frame (g' := (execInstr s.g (s.cpu k) v ins).1)
      (fun τ _ => by rw [exec_keepsW h1]) (fun b _ _ => by rw [exec_keepsW h2])
      (fun τ _ => by rw [exec_keepsW h3]) hp
    refine NFL.mono (holds_keep (exec_frame _ _ _ _) ?_) (pop_keep (exec_frame _ _ _ _) hq'.2)
      (Wait.exec_id _ _ _ _) hm
    exact hq'.1
  | true =>
  have hk := hs.inv.cpu k
  simp only [ownPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at ho
  rcases ho with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · -- 66: the donation, to a lock that named no turnstile
    cases ins_eq hi (by rw [hq]; exact p66)
    rw [own_eq hi rfl]
    have h23 := ((hs.cpu (aI k)).tsOwn (by rw [apc hs, hq]; rfl)).2
    rw [a_l hs (k := k) (lA_of (by omega)), g_lts hs] at h23
    have hm := NFL.frame (g' := s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "tq"))
      (fun τ _ => by simp) (fun b _ hb0 => by
        by_cases e : b = (s.cpu k).l "l"
        · subst e; exact absurd h23 hb0
        · simp [Store.set_def, e]) (fun τ _ => by simp) hp
    refine NFL.mono (c := s.cpu k) (holds_keep (c := s.cpu k) (d := none) (fun _ _ => rfl) ?_) (fun h => by omega) rfl hm
    simp only [execInstr, hq]; decide
  · -- 82: the walk's loop head, always taken on
    cases ins_eq hi (by rw [hq]; exact p82)
    rw [own_eq hi rfl]
    refine NFL.mono (g := s.g) (c := s.cpu k) (holds_keep (exec_frame _ _ _ _) ?_) (fun h => by omega) rfl hp
    simp only [execInstr, Cond.eval, ↓reduceIte, hq]; decide
  · -- 88: the walk's branch; the hop's chain is dropped only when it is the lock's own
    cases ins_eq hi (by rw [hq]; exact p88)
    rw [own_eq hi rfl]
    refine NFL.mono (g := s.g) (c := s.cpu k) ?_ (fun h => by omega) rfl hp
    rintro b (⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr, hne, rfl⟩)
    · refine Or.inl ⟨?_, rfl⟩
      simp only [execInstr, Cond.eval, Expr.eval]
      rcases Bool.eq_false_or_eq_true ((s.cpu k).l "x" != (s.cpu k).l "l") with hb | hb <;>
        simp only [hb, ↓reduceIte, hq] <;> simp <;> unfold outerP <;> omega
    · unfold hopNewP at hr; omega
    · refine Or.inr (Or.inr ⟨?_, hne, rfl⟩)
      simp only [execInstr, Cond.eval, Expr.eval, bne_iff_ne, ne_eq, hne, not_false_eq_true,
        ↓reduceIte, hq]; unfold hopOldP; omega
  · -- 160: the same
    cases ins_eq hi (by rw [hq]; exact p160)
    rw [own_eq hi rfl]
    refine NFL.mono (g := s.g) (c := s.cpu k) ?_ (fun h => by omega) rfl hp
    rintro b (⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr, hne, rfl⟩)
    · refine Or.inl ⟨?_, rfl⟩
      simp only [execInstr, Cond.eval, Expr.eval]
      rcases Bool.eq_false_or_eq_true ((s.cpu k).l "x" != (s.cpu k).l "l") with hb | hb <;>
        simp only [hb, ↓reduceIte, hq] <;> simp <;> unfold outerP <;> omega
    · unfold hopNewP at hr; omega
    · refine Or.inr (Or.inr ⟨?_, hne, rfl⟩)
      simp only [execInstr, Cond.eval, Expr.eval, bne_iff_ne, ne_eq, hne, not_false_eq_true,
        ↓reduceIte, hq]; unfold hopOldP; omega
  · -- 213: the hop's chain becomes the chain of the lock stood at
    cases ins_eq hi (by rw [hq]; exact p213)
    rw [own_eq hi rfl]
    have hne := hk.hopNe (by omega)
    refine NFL.mono (g := s.g) (c := s.cpu k) ?_ (fun h => by omega) rfl hp
    rintro b (⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr, _, rfl⟩)
    · refine Or.inl ⟨?_, by simp [execInstr, upd_apply]⟩
      simp only [execInstr, hq]; decide
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · simp only [execInstr, hq]; decide
      · simp only [execInstr, Expr.eval, upd_apply]; simpa using hne
      · simp [execInstr, Expr.eval, upd_apply]
    · unfold hopOldP at hr; omega
  · -- 283: the lock's turnstile handed back to the last sleeper, whose it is
    cases ins_eq hi (by rw [hq]; exact p283)
    rw [own_eq hi rfl]
    have hpa : (S.cpu (aI k)).pc = 74 := by rw [apc hs, hq]; rfl
    have hk2 := hs.cpu (aI k)
    have e1 := hk2.lastKeeps (by omega)
    have e2 := (hk2.tsActive (by omega)).1
    have hcl : Concurrency.Turnstile2.Claim S (aI k) ((S.cpu (aI k)).l "t") :=
      Concurrency.Turnstile2.claim_pop (by omega)
        (by unfold Concurrency.Turnstile2.poppedT; rw [ite_f (by omega)])
    rw [g_ts hs hcl, a_t hs (k := k) (by omega)] at e1
    rw [g_lts hs, a_l hs (k := k) (lA_of (by omega))] at e2
    obtain ⟨hpc, hl, hid⟩ := store_cpu (c := s.cpu k) (g := s.g) (v := v)
      (r := Ref.at "lts" (.var "l")) (e := .sym "TURNSTILE_NONE" 0)
    have hH := holds_keep (c := s.cpu k) (d := none) (fun y _ => by rw [hl]) (by rw [hpc, hq]; decide)
    have hpop : popL (execInstr s.g (s.cpu k) v
        (.store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0))).2 = (s.cpu k).l "t" := by
      unfold popL; rw [hpc, hl, hq]; simp
    refine NFL.of2 hH hid (fun τ => by simp [execInstr])
      (fun _ => ⟨by rw [hpc]; omega, by rw [hpop]; unfold popL; rw [hq]; simp⟩) ?_ hp
    intro hC
    rintro u (⟨b, hb, e, h0⟩ | ⟨τ, hτ, e⟩)
    · by_cases eb : b = (s.cpu k).l "l"
      · subst eb
        refine Or.inr ⟨(s.cpu k).l "t", Or.inr ⟨by rw [hpc]; omega, hpop.symm⟩, ?_⟩
        simp [execInstr, Ref.eval_at, Expr.eval]; rw [e1, ← e2, e]
      · exact Or.inl ⟨b, hH b hb, by simp [execInstr, Ref.eval_at, Expr.eval, eb]; exact e, h0⟩
    · exact Or.inr ⟨τ, hC τ hτ, by simpa [execInstr] using e⟩
  · -- 289: the woken thread kept in `wk`
    cases ins_eq hi (by rw [hq]; exact p289)
    rw [own_eq hi rfl]
    refine NFL.mono (g := s.g) (c := s.cpu k) (holds_keep (exec_frame _ _ _ _) (by simp only [execInstr, hq]; decide))
      (fun _ => ⟨by simp only [execInstr, hq]; omega, ?_⟩) rfl hp
    unfold popL; simp only [execInstr, hq]; simp [upd_apply, Expr.eval]
  · -- 296: the woken thread's word takes the partner's turnstile
    cases ins_eq hi (by rw [hq]; exact p296)
    rw [own_eq hi rfl]
    have hpa : (S.cpu (aI k)).pc = 87 := by rw [apc hs, hq]; rfl
    have hk2 := hs.cpu (aI k)
    have e1 := hk2.carries (by omega)
    have e2 := hk2.tsActive (by omega)
    have hw : Concurrency.Turnstile2.poppedT (S.cpu (aI k)) = (s.cpu k).l "wk" := by
      unfold Concurrency.Turnstile2.poppedT; rw [ite_t (by omega), a_wk hs (k := k) (by omega)]
    have hcl : Concurrency.Turnstile2.Claim S (aI k) ((s.cpu k).l "wk") :=
      Concurrency.Turnstile2.claim_pop (by omega) hw.symm
    rw [hw, g_ts hs hcl, a_tq hs (k := k) (by omega)] at e1
    rw [g_lts hs, a_l hs (k := k) (lA_of (by omega)), a_tq hs (k := k) (by omega)] at e2
    obtain ⟨hpc, hl, hid⟩ := store_cpu (c := s.cpu k) (g := s.g) (v := v)
      (r := Ref.at "ts" (.var "wk")) (e := .var "m")
    have hH := holds_keep (c := s.cpu k) (d := none) (fun y _ => by rw [hl]) (by rw [hpc, hq]; decide)
    refine NFL.of2 hH hid (fun τ => by simp [execInstr])
      (fun _ => ⟨by rw [hpc]; omega, by unfold popL; rw [hpc, hl, hq]; simp⟩) ?_ hp
    intro hC
    rintro u (⟨b, hb, e, h0⟩ | ⟨τ, hτ, e⟩)
    · exact Or.inl ⟨b, hH b hb, by simpa [execInstr] using e, h0⟩
    · by_cases eτ : τ = (s.cpu k).l "wk"
      · subst eτ
        refine Or.inl ⟨(s.cpu k).l "l", hH _ (relHolds (by unfold relP; omega)), ?_, ?_⟩
        · simp [execInstr]; rw [e2.1, ← e1, e]
        · rw [← e, e1]; exact e2.2
      · exact Or.inr ⟨τ, hC τ hτ, by simp [execInstr, Ref.eval_at, Expr.eval, eτ]; exact e⟩
  · -- 297: the partner's word takes the lock's turnstile
    cases ins_eq hi (by rw [hq]; exact p297)
    rw [own_eq hi rfl]
    have hpa : (S.cpu (aI k)).pc = 88 := by rw [apc hs, hq]; rfl
    have hk2 := hs.cpu (aI k)
    obtain ⟨e1, e2⟩ := hk2.p87 hpa
    have hw : Concurrency.Turnstile2.poppedT (S.cpu (aI k)) = (s.cpu k).l "wk" := by
      unfold Concurrency.Turnstile2.poppedT; rw [ite_t (by omega), a_wk hs (k := k) (by omega)]
    have hclw : Concurrency.Turnstile2.Claim S (aI k) ((s.cpu k).l "wk") :=
      Concurrency.Turnstile2.claim_pop (by omega) hw.symm
    have hclt := Concurrency.Turnstile2.claim_t88 hs.lists hs.cpu hpa
    have hon0 := hk2.onClr (by omega)
    have hont := Concurrency.Turnstile2.t88_on hs.lists hs.cpu (c := aI k) (by omega)
    have hl0 := Concurrency.Turnstile2.l_pos hs.cpu (aI k) hclt.1
    rw [hw] at hon0
    rw [a_wk hs (k := k) (by omega), g_ts hs hclw] at e1
    rw [g_ts hs hclt, a_t hs (k := k) (by omega)] at e2
    rw [a_t hs (k := k) (by omega)] at hont
    have hne : (s.cpu k).l "t" ≠ (s.cpu k).l "wk" := by
      intro e; rw [e] at hont; omega
    obtain ⟨hpc, hl, hid⟩ := store_cpu (c := s.cpu k) (g := s.g) (v := v)
      (r := Ref.at "ts" (.var "t")) (e := .var "tq")
    have hH := holds_keep (c := s.cpu k) (d := none) (fun y _ => by rw [hl]) (by rw [hpc, hq]; decide)
    have hpop : popL (execInstr s.g (s.cpu k) v
        (.store (Ref.at "ts" (.var "t")) (.var "tq"))).2 = (s.cpu k).l "wk" := by
      unfold popL; rw [hpc, hl, hq]; simp
    refine NFL.of2 hH hid (fun τ => by simp [execInstr])
      (fun _ => ⟨by rw [hpc]; omega, by rw [hpop]; unfold popL; rw [hq]; simp⟩) ?_ hp
    intro hC
    rintro u (⟨b, hb, e, h0⟩ | ⟨τ, hτ, e⟩)
    · exact Or.inl ⟨b, hH b hb, by simpa [execInstr] using e, h0⟩
    · by_cases eτ : τ = (s.cpu k).l "t"
      · subst eτ
        refine Or.inr ⟨(s.cpu k).l "wk", Or.inr ⟨by rw [hpc]; omega, hpop.symm⟩, ?_⟩
        simp [execInstr, Ref.eval_at, Expr.eval, Ne.symm hne]; rw [e1, ← e2, e]
      · exact Or.inr ⟨τ, hC τ hτ, by simp [execInstr, Ref.eval_at, Expr.eval, eτ]; exact e⟩
  · -- 298: the woken thread back in `t`
    cases ins_eq hi (by rw [hq]; exact p298)
    rw [own_eq hi rfl]
    refine NFL.mono (g := s.g) (c := s.cpu k) (holds_keep (exec_frame _ _ _ _) (by simp only [execInstr, hq]; decide))
      (fun _ => ⟨by simp only [execInstr, hq]; omega, ?_⟩) rfl hp
    unfold popL; simp only [execInstr, hq]; simp [upd_apply, Expr.eval]

/-- A plain store's word is a word its CPU claims. -/
theorem store_nfl {k : Fin n} {r : Ref} {e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store r e)) :
    NFL n s.g (s.cpu k) r.name (r.eval (s.cpu k)) := by
  have hN := pc_lt hi
  obtain ⟨ins', hi', ho⟩ := allPcs_get tblSt hN rfl
  rw [← progL.2] at hi'
  cases ins_eq hi hi'
  simp only [Bool.or_eq_true, beq_iff_eq] at ho
  rcases ho with (ha | hm) | h216
  · obtain ⟨ins', hi', ho⟩ := allPcs_get tblA hN (by rw [ha]; rfl)
    rw [← progL.2] at hi'
    cases ins_eq hi hi'
    simp only [aTab, aOK, opsOK, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨⟨⟨-, hok⟩, -⟩, -⟩, -⟩, ht⟩ := ho
    have hC := hs.rel.cpu k
    have hi2 : Concurrency.Turnstile2.prog[(S.cpu (aI k)).pc]? = some (.store (rnR ρa r) (rnE ρa e)) := by
      rw [hC.apc, t2L_eq]; exact ht
    have := Concurrency.Turnstile2.pend_nf hs.cpu (hs.aux _) (Concurrency.Turnstile2.store_in_pend hs.lists hs.cpu (hs.aux _) hi2)
    obtain ⟨he, hn⟩ := ref_rn hC.la (fun _ => hC.aid) hok
    rw [he, hn] at this
    exact nfl_back hs (Or.inl rfl) this
  · obtain ⟨ins', hi', ho⟩ := allPcs_get tblM hN (by rw [hm]; rfl)
    rw [← progL.2] at hi'
    cases ins_eq hi hi'
    simp only [mTab, mOK, opsOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
    obtain ⟨⟨⟨⟨⟨⟨-, hok⟩, -⟩, -⟩, hho⟩, -⟩, ht⟩ := ho
    have hC := hs.rel.cpu k
    have hi2 : Concurrency.Turnstile2.prog[(S.cpu (mI k)).pc]? = some (.store (rnR ρm r) (rnE ρm e)) := by
      rw [hC.mpc, phiM_at rfl hho, t2L_eq]; exact ht
    have := Concurrency.Turnstile2.pend_nf hs.cpu (hs.aux _) (Concurrency.Turnstile2.store_in_pend hs.lists hs.cpu (hs.aux _) hi2)
    obtain ⟨he, hn⟩ := ref_rn hC.lm (fun h => by simp at h) hok
    rw [he, hn] at this
    exact nfl_back hs (Or.inr rfl) this
  · cases ins_eq hi (by rw [h216]; exact p216)
    exact Or.inr (Or.inl ⟨rfl, Or.inl (by simp [Ref.eval_at, Expr.eval])⟩)

end seen4

/-! ## The footprint -/

theorem no_switch {pc : Nat} {a b : Expr} (h : prog[pc]? = some (.switch a b)) : False := by
  have hN : pc < 351 := by have := (List.getElem?_eq_some_iff.1 h).1; rwa [prog_length] at this
  obtain ⟨ins', hi', ho⟩ := allPcs_get tblSt hN rfl
  rw [← progL.2, h] at hi'
  cases Option.some.inj hi'
  simp at ho

/-- **The footprint discipline** of the listing, on at most four
CPUs: every plain store's word is one its CPU claims, a CPU's claims
only grow until it drains and are kept by other CPUs' steps, and two
CPUs' claims, and one CPU's claims and another's access to a plain
word, are apart. -/
theorem footprint (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) : Footprint (n := n) prog protW Pend where
  plain := fun pc r e hins => by
    have := List.all_eq_true.1 prog_storeKinds _ (List.mem_of_getElem? hins)
    simpa [protW] using this
  pendProt := fun s j w x hp => pend_prot hp
  noSwitch := fun s _ k a b hins => (no_switch hins).elim
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    obtain ⟨S, W, hs⟩ := seen hn hr
    exact keep_own hs hins hdr hp
  keepOther := fun s hr k j v hjk w x hp => by
    obtain ⟨S, W, hs⟩ := seen hn hr
    exact keep_other hs hjk v hp
  stored := fun s hr k v r e hins => by
    obtain ⟨S, W, hs⟩ := seen hn hr
    exact keep_own hs hins rfl (store_nfl hs hins)
  apartPend := fun s hr i j hij w x hi hj => by
    obtain ⟨S, W, hs⟩ := seen hn hr
    obtain ⟨A, hA, ha⟩ := nfl_fwd hs hi
    obtain ⟨B, hB, hb⟩ := nfl_fwd hs hj
    exact Concurrency.Turnstile2.nf_apart hs.t2 hs.lists hs.cpu (ag_ne hij hA hB) ha hb
  apartAcc := fun s hr i j hij ins r hins hrf hp hj => by
    obtain ⟨S, W, hs⟩ := seen hn hr
    obtain ⟨B, hB, hb⟩ := nfl_fwd hs hj
    by_cases h2 : (s.cpu i).pc = 2
    · cases ins_eq hins (by rw [h2]; exact p2)
      simp only [Instr.ref?, Option.some.injEq] at hrf
      subst hrf
      simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hb
      rw [← (hs.rel.cpu i).aid] at hb
      exact Concurrency.Turnstile2.first_apart hs.t2 hs.lists hs.cpu hs.off (ag_ne hij (Or.inl rfl) hB)
        (by rw [apc hs, h2]; rfl) hb
    · obtain ⟨A, hA, ha⟩ := access_nf hs hins hrf hp h2
      exact Concurrency.Turnstile2.nf_apart hs.t2 hs.lists hs.cpu (ag_ne hij hA hB) ha hb

/-! ## The theorems under x86-TSO -/

section tso
variable {T : SysT n}

/-- **The drained view of every x86-TSO state the listing reaches is a
state it reaches under SC.** -/
theorem lendlock_view_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view :=
  (drf_tso_foot (footprint hn) h).1

/-- **One step from SC to x86-TSO**: a theorem of every state the
listing reaches under SC holds of the drained view of every state it
reaches under x86-TSO. -/
theorem sc_to_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) {Q : Sys n → Prop}
    (hq : ∀ s, Reach prog (init n) s → Q s) (h : ReachT prog (initT n) T) : Q T.view :=
  hq _ (lendlock_view_tso hn h)

/-- A buffer holds only its CPU's claims. -/
theorem pending_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    BufIn Pend T :=
  (drf_tso_foot (footprint hn) h).2

/-- A word not stored plainly is in memory as the view has it. -/
theorem unprot_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) {w : String}
    (hw : ¬ protW w) (x : Nat) : T.g w x = T.view.g w x := by
  have := drf_tso_foot (footprint hn) h
  simp only [SysT.view]
  exact (drainAll_at _ _ _ _ fun j e he ⟨h1, _⟩ => hw (h1 ▸ pend_prot (this.2 j e he))).symm

/-! G8a's theorems (concurrency/lendlock_step.lean). -/

theorem mutual_exclusion_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    MutualExclusion T.view := sc_to_tso hn (fun _ hs => mutual_exclusion hs) h
theorem release_by_owner_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    ReleaseByOwner T.view := sc_to_tso hn (fun _ hs => release_by_owner hs) h
theorem owner_on_stack_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    OwnerOnStack T.view := sc_to_tso hn (fun _ hs => owner_on_stack hs) h
theorem chain_exclusive_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    ChainExclusive T.view := sc_to_tso hn (fun _ hs => chain_exclusive hs) h
theorem two_chains_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    TwoChains T.view := sc_to_tso hn (fun _ hs => two_chains hs) h
theorem no_self_wait_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    NoSelfWait T.view := sc_to_tso hn (fun _ hs => no_self_wait hs) h
theorem flag_under_chain_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    FlagUnderChain T.view := sc_to_tso hn (fun _ hs => flag_under_chain hs) h

/-! G8b's (concurrency/lendlock_lists.lean, lendlock_flag.lean). -/

theorem wake_finds_blocked_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    WakeFindsBlocked T.view := sc_to_tso hn (fun _ hs => wake_finds_blocked hn hs) h
theorem queue_lists_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    QueueLists T.view := sc_to_tso hn (fun _ hs => queue_lists hn hs) h
theorem waiters_flagged_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    WaitersFlagged T.view := sc_to_tso hn (fun _ hs => waiters_flagged hn hs) h
theorem flag_while_lends_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    FlagWhileLends T.view := sc_to_tso hn (fun _ hs => flag_while_lends hn hs) h

end tso

/-! ## The footprint, said of the listing -/

set_option maxRecDepth 100000 in
theorem tblHold : allPcs progL.1 351 (fun _ => false)
    (fun p ins => match ins with
      | .store .. => decide ((outerP p ∨ relP p) ∨ hopNewP p)
      | _ => true) = true := by
  decide +kernel

/-- Every plain store is made holding a chain: its own lock's in the
block, the released lock's in the wake, the hop's in the move. -/
theorem store_holds {k : Fin n} {r : Ref} {e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store r e)) : ∃ b, Holds (s.cpu k) b := by
  have hN := pc_lt hi
  obtain ⟨ins', hi', ho⟩ := allPcs_get tblHold hN rfl
  rw [← progL.2] at hi'
  cases ins_eq hi hi'
  simp only [decide_eq_true_eq] at ho
  rcases ho with ho | ho
  · exact ⟨_, Or.inl ⟨ho, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl ⟨ho, rfl⟩)⟩

/-- **Each plainly stored word is the storing CPU's**: a word of a lock
whose chain it holds (the lock's `lts`, its turnstile's, its sleepers'),
of the thread its wake unlinked, or its own `blk`. -/
theorem store_claimed (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) {k : Fin n}
    {r : Ref} {e : Expr} (hi : prog[(s.cpu k).pc]? = some (.store r e)) :
    NFL n s.g (s.cpu k) r.name (r.eval (s.cpu k)) := by
  obtain ⟨S, W, hs⟩ := seen hn h
  exact store_nfl hs hi

/-- `blk` is read by no instruction: its one access is the store at
216, whose CPU drains at 217. -/
theorem blk_unread {p : Nat} {ins : Instr} {r : Ref} (hi : prog[p]? = some ins)
    (hr : ins.ref? = some r) (hb : r.name = "blk") : p = 216 := by
  have hN : p < 351 := by have := (List.getElem?_eq_some_iff.1 hi).1; rwa [prog_length] at this
  obtain ⟨ins', hi', ho⟩ := allPcs_get blk_text hN rfl
  rw [← progL.2, hi] at hi'
  cases Option.some.inj hi'
  simp only [hr, hb, bne_self_eq_false, Bool.false_or, beq_iff_eq] at ho
  exact ho

/-- info: 'Concurrency.LendLock.footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms footprint

end Concurrency.LendLock
