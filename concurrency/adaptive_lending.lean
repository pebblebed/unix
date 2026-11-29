-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_apart
import concurrency.lendlock2_equiv
import concurrency.lendlock2_progress
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_lending.lean

The lending bodies stand behind the adaptive lock's contract
(Linear PEB-1098, stages one and two): `lending_behind`
(`LendingOwes.behind`) and `lending_taken` (`LendingOwes.taken`),
for concurrency/lendlock2.lean's acquire and release renamed apart
(`lendAcquire`, `lendRelease`) and embedded in `lendProg`
(`Apart.progApart`). A leaf beside adaptive_present.lean, which has
the same of the present bodies.
STAGE TWO OF THREE: `behind` and `taken` are proved here, and
`lending_prog_bodies` ties `lendAcquire` / `lendRelease` directly
to `lendProg`. `lent` (Stage 3: the holder's off-CPU bound `lendD`)
is not here, and priority lending is OFF in the kernel.
`lockContract`, every client of the tree and adaptive.c are of the
present bodies, as they were.

What is proved.

* `lendContract_ok`: the lending acquire and release, each as a
  program of its own (229 and 115 instructions), refine the SAME
  abstract bodies every client is proved against (`absAcquire`, a
  compare-and-swap loop on the owner word; `absRelease`, one
  exchange of it), by maps of the present shape. The owner word is
  written at three instructions and no other: the acquire's two
  compare-and-swaps, each standing at the abstract one, and the
  release's exchange. The turnstile, the chain and its lock, the
  thread record's enrolment count and level, the loans and the walk
  are stutters over the lock's own names. One evaluation in the
  kernel of the two bodies; no client is in it.
* `lending_behind`: `Behind` of them, whole. Beside the check: the
  present private names are still private; every instruction of the
  lending acquire stands at one of the abstract acquire's eight
  (`acq_in`) and every instruction of the lending release after its
  exchange at the pc that follows (`rel_tail`), which is what the
  lifetime hypothesis reads (concurrency/adaptive_outlive.lean); and
  neither body writes the interrupt flag (`unmasked`).
* `lending_client`: so every client's refinement with the lending
  bodies inlined follows from one pass over its ABSTRACT program,
  for the names the lending bodies add (`respects lendKeep`); no
  check of the program with the lending bodies is run.
  `counter_lending` and `mutual_exclusion_lending` are the first
  client carried so: the counter of adaptive_spec.lean with the
  lending bodies, 353 instructions of which none is examined.
* `lending_prog_bodies`: `lendProg` (`Apart.progApart`, 412
  instructions) literally embeds `compile lendAcquire 15` at pcs
  15..243 and `compile lendRelease 256` at pcs 256..370, closing
  Stage 1's gap between the renamed bodies and the verification
  harness (`concurrency/lendlock2_equiv.lean`).
* `lending_taken`: `Live lendProg lendSound lendWant lendAw
  (lendAcqMax n)`, which is `LendingOwes.taken` of
  concurrency/adaptive_contract.lean — from any reachable state on
  `n ≤ MAX_CPUS` CPUs, while lock `l` is wanted (`lendWant`), the
  CPUs awaited by `lendAw S D l` take at most `lendAcqMax n S D`
  steps between them before `l` is taken (`lending_want_exit`),
  with non-vacuity (`lending_acq_awaited`, `lending_asleep_want`).

THE BODIES ENTER RENAMED APART (concurrency/lendlock2_apart.lean):
their 28 locals and 18 words beyond the present private ones are
`ll_<name>`, so that no client's name is among them, and the
turnstile's own `self` is a local of the turnstile's.

WHAT WAS FOUND, as a theorem: `as_they_stand`. lendlock2's bodies
with no name changed, every name they add taken as private, fail the
check at exactly one instruction each: the first of
`turnstile_block` (the acquire's instruction 31) and of
`turnstile_wakeone` (the release's 18), `self = current[cpu]`, a
write of the kept local `self` where the abstract body has none.
Nothing else in either body is other than the abstract instruction
or a stutter. lendlock2_apart.lean's `selfApart` is the mend, on the
bodies' side; no statement of the contract changed.

What this does NOT say. Nothing of the priority lent: `lent`
(Stage 3, bounding the holder's stretch `D` off its CPU by
`lendD R T`).
-/

set_option warningAsError true
/- The checks below evaluate two bodies of 229 and 115 instructions. -/
set_option maxRecDepth 100000

namespace Concurrency.Adaptive.Spec
open Model Model.Call

/-! ## The contract's data for the lending bodies -/

/-- The lending acquire and release, renamed apart. -/
abbrev lendAcquire : Stmt := Concurrency.LendLock2.Apart.acquire
abbrev lendRelease : Stmt := Concurrency.LendLock2.Apart.release

/-- The pc map of the lending acquire onto `absAcquire`'s eight
instructions, in the present map's shape: the fast path's six
instructions at themselves; the spin and the chain's function (six
instructions where the present one is one) at the loop's back jump,
7; the chain lock's acquire through the loop's head, 2, to the
compare-and-swap, 3, where the second compare-and-swap stands; its
test at 4; the chain's release and the return at 5; and the block,
199 instructions with the walk, at 7. -/
def lendAcquireMap : List Nat :=
  [0, 1, 2, 3, 4, 5] ++ List.replicate 11 7 ++ [2] ++ List.replicate 8 3 ++ [4, 5, 5, 5] ++
    List.replicate 199 7

/-- The pc map of the lending release: the exchange, then 114
stutters at the abstract body's end. -/
def lendReleaseMap : List Nat := 0 :: List.replicate 114 1

/-- The lock's own locals with the lending bodies: the present ones
and the lending bodies' 29. -/
def lendLocals : List String :=
  privateLocals ++ Concurrency.LendLock2.Apart.addedLocals.map Concurrency.LendLock2.Apart.ownL ++
    ["ll_tself"]

/-- The lock's own words with the lending bodies: the present ones
and the lending bodies' 18. -/
def lendWords : List String :=
  privateWords ++ Concurrency.LendLock2.Apart.addedWords.map Concurrency.LendLock2.Apart.ownW

theorem lendLocals_eq : lendLocals =
    ["st", "b", "tk", "sv", "st2", "w", "more", "cnt", "t", "m", "wo", "_",
     "ll_cs", "ll_kc", "ll_oc", "ll_ts", "ll_i", "ll_e", "ll_q", "ll_bk", "ll_ln", "ll_r", "ll_p",
     "ll_tq", "ll_tl", "ll_c", "ll_x", "ll_ch", "ll_o", "ll_h", "ll_ok", "ll_e0", "ll_l2", "ll_sc",
     "ll_mc", "ll_ml", "ll_e1", "ll_n", "ll_pv", "ll_wk", "ll_tself"] := by decide

theorem lendWords_eq : lendWords =
    ["waiters", "state", "onts", "nwait", "blk", "lk_next", "lk_owner",
     "ll_ep", "ll_cls", "ll_tchain", "ll_on", "ll_inh", "ll_tepri", "ll_back", "ll_base", "ll_lent",
     "ll_lts", "ll_ts", "ll_sobj", "ll_tnext", "ll_tail", "ll_tprev", "ll_head", "ll_tpri",
     "ll_cnt"] := by decide

/-- The contract with the lending bodies behind it: the same two
calls with the same abstract bodies. -/
def lendContract : Contract :=
  contractWith lendAcquire lendRelease lendAcquireMap lendReleaseMap lendWords lendLocals

/-! ## The one check, and `Behind` -/

/-- **The lending bodies refine the abstract ones**, of the lock
alone: each, as a program of its own, stutter-refines its abstract
body by its map. -/
theorem lendContract_ok : lendContract.ok = true := by decide +kernel

/-- The lending bodies meet the lock's side. -/
theorem lending_callee : Callee lendContract where
  calls := rfl
  bodies := lendContract_ok
  words := fun _ h => List.mem_append_left _ h
  locals := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

/-- **The lending acquire and release stand behind the adaptive
lock's contract**: `LendingOwes.behind`. -/
theorem lending_behind :
    Behind lendAcquire lendRelease lendAcquireMap lendReleaseMap lendWords lendLocals where
  callee := lending_callee
  acq_in := by decide +kernel
  rel_tail := by decide +kernel
  unmasked := by decide +kernel

/-- Neither lending body writes the interrupt flag: entered
unmasked, unmasked at every instruction, the walk and the block
included. Where the block sleeps the scheduler's entry masks and
restores, inside a primitive, as under the present bodies. -/
theorem lending_acquire_unmasked : Files.Unmasked.Unmasked (compile lendAcquire 0) :=
  Files.Unmasked.unmasked_of_free lending_behind.unmasked.1

theorem lending_release_unmasked : Files.Unmasked.Unmasked (compile lendRelease 0) :=
  Files.Unmasked.unmasked_of_free lending_behind.unmasked.2

/-! ## What a client owes, and has -/

/-- What a client's projection keeps under the lending bodies: every
word and local but the lock's own, the lending bodies' among them. -/
def lendKeep : RMap :=
  { keepW := fun w => !lendWords.contains w
    keepL := fun x => !lendLocals.contains x
    φ := id }

/-- The pass the lending contract asks of a client is a pass over
its abstract program with the lock's names alone. -/
theorem respects_lendKeep (sA : Stmt) (P : List Instr) :
    respects (lendContract.rmap sA) P = respects lendKeep P := by
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi lendKeep (lendContract.phi sA) ins)

/-- **Every client, by one pass.** A client whose abstract program
reads nothing that is the lock's own, the lending bodies' names
among them, refines itself with the lending bodies inlined; no
instruction of that program is examined. -/
theorem lending_client (sA : Stmt) (hr : respects lendKeep (compile sA 0) = true) :
    simOK (lendContract.rmap sA) (compile (lendContract.inline sA) 0) (compile sA 0) = true :=
  lending_behind.client sA ((respects_lendKeep sA _).trans hr)

/-- The frame at the lending bodies: every state a client reaches
with them projects to a state it reaches with the abstract ones. -/
theorem lending_frame (sA : Stmt) (hr : respects lendKeep (compile sA 0) = true) {n : Nat}
    {s : Sys n} (hreach : Reach (compile (lendContract.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧
      (lendContract.rmap sA).absS s = (lendContract.rmap sA).projS s' :=
  lending_callee.frame sA ((respects_lendKeep sA _).trans hr) hreach

/-! ## The first client: the counter under the lending lock -/

/-- The counter's one pass, for the lending bodies' names. -/
theorem counter_respects_lending : respects lendKeep progA = true := by decide

/-- The counter with the lending bodies inlined. -/
def progL : List Instr := compile (lendContract.inline counterA) 0

theorem progL_length : progL.length = 353 := by decide +kernel

/-- The counter with the lending bodies refines the counter over the
specification, by the contract. -/
theorem counter_lending : simOK (lendContract.rmap counterA) progL progA = true :=
  lending_client counterA counter_respects_lending

/-- No two CPUs are in the counter's critical section of one lock,
in the program that inlines the LENDING acquire and release: the
abstract counter's theorem, carried by the contract. The section is
said through the map, as adaptive_call.lean's `critC` is. -/
theorem mutual_exclusion_lending {n : Nat} {s : Sys n} (h : Reach progL (init n) s) (c c' : Fin n)
    (hc : 13 ≤ (lendContract.rmap counterA).φ (s.cpu c).pc ∧
      (lendContract.rmap counterA).φ (s.cpu c).pc ≤ 15)
    (hc' : 13 ≤ (lendContract.rmap counterA).φ (s.cpu c').pc ∧
      (lendContract.rmap counterA).φ (s.cpu c').pc ≤ 15)
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ := lending_frame counterA counter_respects_lending h
  have hi := inv_reach hr
  have hpc := refines_pc (lendContract.rmap counterA) he c
  have hpc' := refines_pc (lendContract.rmap counterA) he c'
  have hl1 := refines_local (lendContract.rmap counterA) he c (x := "l") (by decide)
  have hl2 := refines_local (lendContract.rmap counterA) he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · rw [hpc] at hc; exact Or.inr (Or.inr ⟨hc.1, by omega⟩)
  · rw [hpc'] at hc'; exact Or.inr (Or.inr ⟨hc'.1, by omega⟩)

/-! ## The bodies as they stand in lendlock2.lean do not fit -/

/-- The instructions of a callee's real body that neither stutter
nor match, under a contract's names and the callee's map. -/
def misfits (K : Contract) (sp : Spec) : List Nat :=
  (List.range (compile sp.conc 0).length).filter fun p =>
    match (compile sp.conc 0)[p]? with
    | some ins =>
      !(stutterOK (K.rmapOf sp.phi0) p ins || matchOK (K.rmapOf sp.phi0) (compile sp.abs 0) p ins)
    | none => false

/-- lendlock2's bodies with no name changed, every name they add
private. -/
def rawContract : Contract :=
  contractWith Concurrency.LendLock2.acquire Concurrency.LendLock2.release lendAcquireMap
    lendReleaseMap (privateWords ++ Concurrency.LendLock2.Apart.addedWords)
    (privateLocals ++ Concurrency.LendLock2.Apart.addedLocals)

/-- **The finding.** As they stand, lendlock2's bodies fail the
contract's check at one instruction each, the turnstile's read of
the current thread into the kept local `self`, and at no other. -/
theorem as_they_stand :
    misfits rawContract ⟨absAcquire, Concurrency.LendLock2.acquire, lendAcquireMap⟩ = [31] ∧
    misfits rawContract ⟨absRelease, Concurrency.LendLock2.release, lendReleaseMap⟩ = [18] ∧
    (compile Concurrency.LendLock2.acquire 0)[31]? =
      some (.load "self" (Concurrency.LendLock2.curOf .cpu)) ∧
    (compile Concurrency.LendLock2.release 0)[18]? =
      some (.load "self" (Concurrency.LendLock2.curOf .cpu)) ∧
    rawContract.ok = false := by decide +kernel

/-- Renamed apart, none. -/
theorem apart_fits :
    misfits lendContract ⟨absAcquire, lendAcquire, lendAcquireMap⟩ = [] ∧
    misfits lendContract ⟨absRelease, lendRelease, lendReleaseMap⟩ = [] := by decide +kernel

/-! ## Bounded lock-taking liveness (`LendingOwes.taken`) -/

/-- The lending lock's verification harness with `lendAcquire` and `lendRelease`
embedded verbatim (`concurrency/lendlock2_equiv.lean`). -/
abbrev lendProg : List Instr := Concurrency.LendLock2.Apart.progApart

/-- **Bodies tied to the verification harness.** `lendProg` literally contains
`compile lendAcquire 15` at pcs `15..243` and `compile lendRelease 256` at pcs
`256..370`. -/
theorem lending_prog_bodies :
    (lendProg.drop 15).take 229 = compile lendAcquire 15 ∧
    (lendProg.drop 256).take 115 = compile lendRelease 256 :=
  Concurrency.LendLock2.Apart.progApart_bodies

/-- The symbolic bound on awaited steps to take a wanted lock (`Lending.acqMax`). -/
abbrev lendAcqMax (n S D : Nat) : Nat := Concurrency.LendLock2.ACQ_MAX n S D

/-- State projection from `lendProg` (`progApart`, with `ll_`-prefixed names)
back to `lendlock2.prog`'s vocabulary. -/
def unren {n : Nat} (sA : Sys n) : Sys n where
  g w i := sA.g (Concurrency.LendLock2.Apart.ownW w) i
  cpu c :=
    { pc := (sA.cpu c).pc
      id := (sA.cpu c).id
      l := fun x => (sA.cpu c).l (Concurrency.LendLock2.Apart.ownL x) }
  ctx := sA.ctx

/-- Sound starting states of `lendProg`: at most `MAX_CPUS = 8` CPUs and
reachable from `init n`. -/
def lendSound {n : Nat} (sA : Sys n) : Prop :=
  n ≤ Concurrency.LendLock2.MAX_CPUS ∧ Reach lendProg (init n) sA

/-- Lock `l` is wanted and not yet taken in `lendProg` (`GoodOp`, `NoNest`,
some CPU in `adaptive_acquire(l)`, no CAS has yet won `l`). -/
def lendWant {n : Nat} (sA : Sys n) (l : Nat) : Prop :=
  Concurrency.LendLock2.Want (unren sA) l

/-- Which CPU `m` is awaited on for lock `l` to be taken in `lendProg`. -/
def lendAw {n : Nat} (S D l : Nat) (sA : Sys n) (m : Fin n) : Prop :=
  Concurrency.LendLock2.AAw S D l (unren sA) m

/-- Two states agreeing on every shared word, every CPU's `pc` and `id`, and
every local other than `"self"` and `"tself"`. -/
private structure SameNonSelf {n : Nat} (s1 s2 : Sys n) : Prop where
  g : s1.g = s2.g
  pc : ∀ c, (s1.cpu c).pc = (s2.cpu c).pc
  id : ∀ c, (s1.cpu c).id = (s2.cpu c).id
  loc : ∀ c x, x ≠ "self" → x ≠ "tself" → (s1.cpu c).l x = (s2.cpu c).l x

private theorem equiv_sameNonSelf {n : Nat} {s sA : Sys n}
    (hE : Concurrency.LendLock2.Apart.Equiv s sA) : SameNonSelf (unren sA) s where
  g := funext fun w => funext fun i => hE.mem w i
  pc := hE.pc
  id := hE.id
  loc := hE.loc

private theorem same_pushing {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.pushing (s1.cpu c) ↔ Concurrency.LendLock2.pushing (s2.cpu c) := by
  unfold Concurrency.LendLock2.pushing
  rw [h.pc c, h.loc c "old" (by decide) (by decide)]

private theorem same_acq {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) :
    Concurrency.LendLock2.acq s1 l ↔ Concurrency.LendLock2.acq s2 l := by
  unfold Concurrency.LendLock2.acq
  constructor <;> rintro ⟨c, hl, hp, ho⟩ <;> refine ⟨c, ?_, ?_, ?_⟩
  · rw [← h.loc c "l" (by decide) (by decide)]; exact hl
  · rw [← h.pc c]; exact hp
  · rw [← h.loc c "old" (by decide) (by decide)]; exact ho
  · rw [h.loc c "l" (by decide) (by decide)]; exact hl
  · rw [h.pc c]; exact hp
  · rw [h.loc c "old" (by decide) (by decide)]; exact ho

private theorem same_want {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) :
    Concurrency.LendLock2.Want s1 l ↔ Concurrency.LendLock2.Want s2 l := by
  have hG : Concurrency.LendLock2.GoodOp s1 ↔ Concurrency.LendLock2.GoodOp s2 := by
    unfold Concurrency.LendLock2.GoodOp
    constructor <;> intro hg c hp ht
    · rw [← h.loc c "op" (by decide) (by decide)]
      exact hg c (by rw [h.pc c]; exact hp) (by rw [h.loc c "top" (by decide) (by decide)]; exact ht)
    · rw [h.loc c "op" (by decide) (by decide)]
      exact hg c (by rw [← h.pc c]; exact hp) (by rw [← h.loc c "top" (by decide) (by decide)]; exact ht)
  have hN : Concurrency.LendLock2.NoNest s1 l ↔ Concurrency.LendLock2.NoNest s2 l := by
    unfold Concurrency.LendLock2.NoNest
    constructor <;> intro hn c ho ⟨h1, h2, h3⟩
    · exact hn c (by rw [h.g]; exact ho)
        ⟨by rw [h.pc c]; exact h1, by rw [h.pc c]; exact h2, fun hp => h3 ((same_pushing h c).1 hp)⟩
    · exact hn c (by rw [← h.g]; exact ho)
        ⟨by rw [← h.pc c]; exact h1, by rw [← h.pc c]; exact h2, fun hp => h3 ((same_pushing h c).2 hp)⟩
  have hW : (∃ c, Concurrency.LendLock2.wants (s1.cpu c) l) ↔
      (∃ c, Concurrency.LendLock2.wants (s2.cpu c) l) := by
    unfold Concurrency.LendLock2.wants
    constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, ?_⟩
    · rwa [h.loc c "l" (by decide) (by decide), h.pc c, h.loc c "old" (by decide) (by decide)] at hc
    · rwa [← h.loc c "l" (by decide) (by decide), ← h.pc c, ← h.loc c "old" (by decide) (by decide)] at hc
  constructor <;> intro hw
  · exact ⟨hw.lock, hG.1 hw.good, hN.1 hw.nest, hW.1 hw.some, mt (same_acq h l).2 hw.fresh⟩
  · exact ⟨hw.lock, hG.2 hw.good, hN.2 hw.nest, hW.2 hw.some, mt (same_acq h l).1 hw.fresh⟩

private theorem same_holds {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) (b : Nat) :
    Concurrency.LendLock2.Holds (s1.cpu c) b ↔ Concurrency.LendLock2.Holds (s2.cpu c) b := by
  unfold Concurrency.LendLock2.Holds Concurrency.LendLock2.outerP Concurrency.LendLock2.relP
    Concurrency.LendLock2.hopNewP Concurrency.LendLock2.hopOldP
  rw [h.pc c, h.loc c "oc" (by decide) (by decide), h.loc c "ch" (by decide) (by decide)]

private theorem same_holdsHop {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) (b : Nat) :
    Concurrency.LendLock2.holdsHop (s1.cpu c) b ↔ Concurrency.LendLock2.holdsHop (s2.cpu c) b := by
  unfold Concurrency.LendLock2.holdsHop Concurrency.LendLock2.hopNewP Concurrency.LendLock2.hopOldP
  rw [h.pc c, h.loc c "ch" (by decide) (by decide)]

private theorem same_wch {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.wch (s1.cpu c) = Concurrency.LendLock2.wch (s2.cpu c) := by
  unfold Concurrency.LendLock2.wch Concurrency.LendLock2.hopP
  rw [h.pc c, h.loc c "ch" (by decide) (by decide), h.loc c "b" (by decide) (by decide)]

private theorem same_unserved {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.unserved s1.g (s1.cpu c) ↔ Concurrency.LendLock2.unserved s2.g (s2.cpu c) := by
  unfold Concurrency.LendLock2.unserved Concurrency.LendLock2.waitP
  rw [h.g, h.pc c, same_wch h c, h.loc c "tk" (by decide) (by decide)]

private theorem same_serving {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) (b : Nat) :
    Concurrency.LendLock2.serving s1.g (s1.cpu c) b ↔ Concurrency.LendLock2.serving s2.g (s2.cpu c) b := by
  unfold Concurrency.LendLock2.serving Concurrency.LendLock2.waitP
  rw [same_holds h c b, h.g, h.pc c, same_wch h c, h.loc c "tk" (by decide) (by decide)]

private theorem same_staleHop {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.staleHop s1 (s1.cpu c) ↔ Concurrency.LendLock2.staleHop s2 (s2.cpu c) := by
  unfold Concurrency.LendLock2.staleHop Concurrency.LendLock2.staleHopP
  simp only [h.g, h.pc c, h.loc c "ch" (by decide) (by decide), h.loc c "o" (by decide) (by decide),
    h.loc c "e0" (by decide) (by decide), h.loc c "ml" (by decide) (by decide),
    h.loc c "l2" (by decide) (by decide), h.loc c "e1" (by decide) (by decide)]
  constructor <;> rintro (⟨h1, h2, h3 | ⟨h3, h4⟩⟩ | h5 | h6)
  · exact Or.inl ⟨h1, h2, Or.inl h3⟩
  · exact Or.inl ⟨h1, h2, Or.inr ⟨h3, fun j ej => by rw [← h.pc j]; exact h4 j ej⟩⟩
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h6)
  · exact Or.inl ⟨h1, h2, Or.inl h3⟩
  · exact Or.inl ⟨h1, h2, Or.inr ⟨h3, fun j ej => by rw [h.pc j]; exact h4 j ej⟩⟩
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h6)

private theorem same_own {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.own n s1 (s1.cpu c) = Concurrency.LendLock2.own n s2 (s2.cpu c) := by
  unfold Concurrency.LendLock2.own Concurrency.LendLock2.dyn Concurrency.LendLock2.tHop
    Concurrency.LendLock2.curCh Concurrency.LendLock2.t183 Concurrency.LendLock2.tSpin
    Concurrency.LendLock2.spinCh Concurrency.LendLock2.notice Concurrency.LendLock2.tPre
  rw [propext (same_staleHop h c)]
  simp only [h.g, h.pc c, h.loc c "b" (by decide) (by decide), h.loc c "q" (by decide) (by decide),
    h.loc c "p" (by decide) (by decide), h.loc c "l" (by decide) (by decide),
    h.loc c "ch" (by decide) (by decide), h.loc c "oc" (by decide) (by decide),
    h.loc c "sv" (by decide) (by decide), h.loc c "tk" (by decide) (by decide)]

private theorem same_hopOwn {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.hopOwn s1.g (s1.cpu c) = Concurrency.LendLock2.hopOwn s2.g (s2.cpu c) := by
  unfold Concurrency.LendLock2.hopOwn Concurrency.LendLock2.tSpin
    Concurrency.LendLock2.spinCh Concurrency.LendLock2.notice
  simp only [h.g, h.pc c, h.loc c "p" (by decide) (by decide), h.loc c "q" (by decide) (by decide),
    h.loc c "ch" (by decide) (by decide), h.loc c "b" (by decide) (by decide),
    h.loc c "sv" (by decide) (by decide), h.loc c "tk" (by decide) (by decide)]

private theorem same_rank {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) :
    ∀ d (c : Fin n),
      Concurrency.LendLock2.rank d s1 (s1.cpu c) = Concurrency.LendLock2.rank d s2 (s2.cpu c)
  | 0, c => same_own h c
  | d + 1, c => by
    unfold Concurrency.LendLock2.rank
    rw [same_own h c, same_wch h c, h.loc c "tk" (by decide) (by decide)]
    simp only [same_unserved h c]
    split
    · congr 1
      unfold cpuSum
      congr 1
      apply List.map_congr_left
      intro k _
      unfold Concurrency.LendLock2.cost
      rw [same_hopOwn h k]
      simp only [same_holds h k, same_holdsHop h k, same_rank h d k,
        h.g, h.pc k, same_wch h k, h.loc k "tk" (by decide) (by decide)]
    · rfl

private theorem same_aw {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) :
    ∀ d (j m : Fin n), Concurrency.LendLock2.aw d s1 j m ↔ Concurrency.LendLock2.aw d s2 j m
  | 0, j, m => by unfold Concurrency.LendLock2.aw; rw [same_unserved h j]
  | d + 1, j, m => by
    unfold Concurrency.LendLock2.aw
    simp only [same_unserved h j, same_wch h j]
    split
    · constructor
      · rintro ⟨k, hk, ha⟩
        exact ⟨k, (same_serving h k _).1 hk, (same_aw h d k m).1 ha⟩
      · rintro ⟨k, hk, ha⟩
        exact ⟨k, (same_serving h k _).2 hk, (same_aw h d k m).2 ha⟩
    · exact Iff.rfl

private theorem same_bcand {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) (c : Fin n) :
    Concurrency.LendLock2.bcand s1 l c ↔ Concurrency.LendLock2.bcand s2 l c := by
  have hAwake : Concurrency.LendLock2.awake s1.g (s1.cpu c) l ↔
      Concurrency.LendLock2.awake s2.g (s2.cpu c) l := by
    unfold Concurrency.LendLock2.awake
    rw [h.g, h.pc c, h.id c, h.loc c "l" (by decide) (by decide), h.loc c "old" (by decide) (by decide)]
  have hRelA : Concurrency.LendLock2.relActive (s1.cpu c) ↔
      Concurrency.LendLock2.relActive (s2.cpu c) := by
    unfold Concurrency.LendLock2.relActive
    rw [h.pc c, h.loc c "w" (by decide) (by decide), h.loc c "tq" (by decide) (by decide)]
  have hOwes : Concurrency.LendLock2.owes s1 l ↔ Concurrency.LendLock2.owes s2 l := by
    unfold Concurrency.LendLock2.owes Concurrency.LendLock2.ent
    simp only [h.g]
    constructor
    · rintro (h1 | ⟨j, hj, hjl⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨j, ?_, by rw [← h.loc j "l" (by decide) (by decide)]; exact hjl⟩
        rwa [h.pc j, h.loc j "old" (by decide) (by decide)] at hj
    · rintro (h1 | ⟨j, hj, hjl⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨j, ?_, by rw [h.loc j "l" (by decide) (by decide)]; exact hjl⟩
        rwa [← h.pc j, ← h.loc j "old" (by decide) (by decide)] at hj
  unfold Concurrency.LendLock2.bcand Concurrency.LendLock2.relReady
  rw [hAwake, hRelA, hOwes, h.pc c, h.loc c "l" (by decide) (by decide)]

private theorem same_brk {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.brk s1 (s1.cpu c) = Concurrency.LendLock2.brk s2 (s2.cpu c) := by
  unfold Concurrency.LendLock2.brk
  simp only [h.pc c, h.loc c "st2" (by decide) (by decide), same_rank h _ c]

private theorem same_aaw {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2)
    (S D l : Nat) (m : Fin n) :
    Concurrency.LendLock2.AAw S D l s1 m ↔ Concurrency.LendLock2.AAw S D l s2 m := by
  have hHoldAw : ∀ k, Concurrency.LendLock2.holdAw s1 k m ↔ Concurrency.LendLock2.holdAw s2 k m := by
    intro k
    unfold Concurrency.LendLock2.holdAw Concurrency.LendLock2.LAw
    simp only [h.pc k, same_aw h _ k m]
  have hBaw : ∀ k, Concurrency.LendLock2.baw s1 k m ↔ Concurrency.LendLock2.baw s2 k m := by
    intro k
    unfold Concurrency.LendLock2.baw Concurrency.LendLock2.LAw
    simp only [h.pc k, same_aw h _ k m]
  unfold Concurrency.LendLock2.AAw
  simp only [h.g]
  constructor
  · rintro (⟨k, ho, ha⟩ | ⟨h0, c, hc, hmin, hb⟩)
    · exact Or.inl ⟨k, ho, (hHoldAw k).1 ha⟩
    · refine Or.inr ⟨h0, c, (same_bcand h l c).1 hc, fun c' hc' => ?_, (hBaw c).1 hb⟩
      rw [← same_brk h c, ← same_brk h c']
      exact hmin c' ((same_bcand h l c').2 hc')
  · rintro (⟨k, ho, ha⟩ | ⟨h0, c, hc, hmin, hb⟩)
    · exact Or.inl ⟨k, ho, (hHoldAw k).2 ha⟩
    · refine Or.inr ⟨h0, c, (same_bcand h l c).2 hc, fun c' hc' => ?_, (hBaw c).2 hb⟩
      rw [same_brk h c, same_brk h c']
      exact hmin c' ((same_bcand h l c').1 hc')

/-- **The lending lock's bounded lock-taking liveness (`LendingOwes.taken`).**
From any reachable state of `lendProg` on `n ≤ MAX_CPUS` CPUs, while lock `l`
is wanted (`lendWant`), the CPUs awaited by `lendAw S D l` take at most
`lendAcqMax n S D` steps between them before `l` is taken. -/
theorem lending_taken {n : Nat} :
    Live (n := n) lendProg lendSound lendWant lendAw (lendAcqMax n) :=
  Concurrency.LendLock2.Apart.equiv_live
    (fun h => Concurrency.LendLock2.inv_reach h.2)
    Concurrency.LendLock2.acquire_bounded_from
    (fun h => by
      obtain ⟨s0, hr0, hE0⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd h.2
      exact ⟨s0, ⟨h.1, hr0⟩, hE0⟩)
    (fun hE => same_want (equiv_sameNonSelf hE) _)
    (fun hE => same_aaw (equiv_sameNonSelf hE) _ _ _ _)

/-- Every reachable `lendWant` state has an awaited CPU (`lendAw`). -/
theorem lending_acq_awaited {n : Nat} {sA : Sys n} (hS : lendSound sA) (S D : Nat) {l : Nat}
    (hW : lendWant sA l) : ∃ m : Fin n, lendAw S D l sA m := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hWs : Concurrency.LendLock2.Want s l := (same_want (equiv_sameNonSelf hE) l).1 hW
  obtain ⟨m, hm⟩ := Concurrency.LendLock2.acq_awaited hS.1 hr S D hWs
  exact ⟨m, (same_aaw (equiv_sameNonSelf hE) S D l m).2 hm⟩

/-- A step of `lendProg` that preserves `GoodOp` and ends `lendWant` is a
compare-and-swap that takes `l` (`acq`). -/
theorem lending_want_exit {n : Nat} {sA : Sys n} (hS : lendSound sA) {l : Nat}
    (hW : lendWant sA l) (k : Fin n) (v : Nat)
    (hg : Concurrency.LendLock2.GoodOp (unren (step lendProg sA k v)))
    (hd : ¬ lendWant (step lendProg sA k v) l) :
    Concurrency.LendLock2.acq (unren (step lendProg sA k v)) l := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hE' := Concurrency.LendLock2.Apart.equiv_step (Concurrency.LendLock2.inv_reach hr) hE k v
  have hSame := equiv_sameNonSelf hE
  have hSame' := equiv_sameNonSelf hE'
  have hWs : Concurrency.LendLock2.Want s l := (same_want hSame l).1 hW
  have hgs : Concurrency.LendLock2.GoodOp (step Concurrency.LendLock2.prog s k v) := by
    intro c hp ht
    rw [← hSame'.loc c "op" (by decide) (by decide)]
    exact hg c (by rw [hSame'.pc c]; exact hp)
      (by rw [hSame'.loc c "top" (by decide) (by decide)]; exact ht)
  have hds : ¬ Concurrency.LendLock2.Want (step Concurrency.LendLock2.prog s k v) l :=
    fun hw => hd ((same_want hSame' l).2 hw)
  exact (same_acq hSame' l).2 (Concurrency.LendLock2.want_exit hr hWs k v hgs hds)

/-- **Non-vacuity on `lendProg`**: on 2 CPUs, `lendProg` reaches a sound state
satisfying `lendWant sA 1` where CPU 0 is asleep in the turnstile (`pc = 238`,
`BLOCKED`, `ll_on[1] = 1`) and CPU 1 holds lock 1 off-CPU (`pc = 382`,
`owner[1] = 2`, `ll_inh[1] = 2`). -/
theorem lending_asleep_want :
    ∃ sA : Sys 2, lendSound sA ∧ lendWant sA 1 ∧
      (sA.cpu ⟨0, by omega⟩).pc = 238 ∧
      sA.g "state" 1 = Concurrency.LendLock2.BLOCKED ∧
      sA.g "ll_on" 1 = 1 ∧
      (sA.cpu ⟨1, by omega⟩).pc = 382 ∧
      sA.g "owner" 1 = 2 ∧
      sA.g "ll_inh" 1 = 2 := by
  obtain ⟨hS, hW⟩ := Concurrency.LendLock2.asleep_want
  obtain ⟨hp0, _, hst, hon, hp1, ho1, _, hinh⟩ := Concurrency.LendLock2.block_reached
  obtain ⟨sA, hrA, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_fwd hS.2
  refine ⟨sA, ⟨hS.1, hrA⟩, (same_want (equiv_sameNonSelf hE) 1).2 hW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE.pc]; exact hp0
  · rw [show "state" = Concurrency.LendLock2.Apart.ownW "state" by decide, hE.mem]; exact hst
  · rw [show "ll_on" = Concurrency.LendLock2.Apart.ownW "on" by decide, hE.mem]; exact hon
  · rw [hE.pc]; exact hp1
  · rw [show "owner" = Concurrency.LendLock2.Apart.ownW "owner" by decide, hE.mem]; exact ho1
  · rw [show "ll_inh" = Concurrency.LendLock2.Apart.ownW "inh" by decide, hE.mem]; exact hinh

/-- info: 'Concurrency.Adaptive.Spec.lending_behind' depends on axioms: [propext] -/
#guard_msgs in #print axioms lending_behind

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_lending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_lending

/-- info: 'Concurrency.Adaptive.Spec.lending_prog_bodies' depends on axioms: [propext] -/
#guard_msgs in #print axioms lending_prog_bodies

/-- info: 'Concurrency.Adaptive.Spec.lending_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_taken

/-- info: 'Concurrency.Adaptive.Spec.lending_asleep_want' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_asleep_want

end Concurrency.Adaptive.Spec
