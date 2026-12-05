-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_apart
import concurrency.lendlock2_equiv
import concurrency.lendlock2_progress
import concurrency.lendlock2_chain
import concurrency.lendlock2_lent
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_lending.lean

The lending bodies stand behind the adaptive lock's contract
(Linear PEB-1098, stages one, two, and three): `lending_behind`
(`LendingOwes.behind`), `lending_taken` (`LendingOwes.taken`), and
`lending_lent` (`LendingOwes.lent`), assembled into `lendingLock n`
and `lending_owes : LendingOwes (lendingLock n)`, for
concurrency/lendlock2.lean's acquire and release renamed apart
(`lendAcquire`, `lendRelease`) and embedded in `lendProg`
(`Apart.progApart`). A leaf beside adaptive_present.lean, which has
the same of concurrency/adaptive.lean's bodies, the previous lock's.
Since the lending switch (PEB-1099) the bodies here are the
kernel's: concurrency/lendlock2_gen.lean prints lendlock2.c and
imports this module. `lockContract` (adaptive_call.lean) is still of
the previous bodies; a client's theorems over the lending ones are
its `_lend` module's, by `lendContract`.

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
  CPUs awaited by `lendAw S D l` take at most `lendAcqMax n S D =
  NCLASS * (ACQ_MAX n S D + 8)` steps between them. THE HOLDER OF
  `l` MAY ITSELF BE INSIDE AN ACQUIRE of another lock, and that
  lock's holder of a third (Linear PEB-1139;
  concurrency/lendlock2_chain.lean, whose head says what `lendWant`
  assumes): `lendWant` ends where a compare-and-swap has just taken
  `l` or a lock down the chain of such holders while its waiter
  still wants it (`lending_want_exit`), which further down is a
  barge; it is NOT promised that `l` is taken within a bound if
  other CPUs barge on the chain's locks, and that is false of this
  lock. Non-vacuity: `lending_acq_awaited`, `lending_asleep_want`,
  and `lending_nest_want`, a reached state whose holder waits.
  `lending_taken_unnested` is the theorem as it stood before, of
  the states whose holder is inside no acquire (`lendWantFlat`),
  with their smaller bound `lendAcqMaxFlat n S D = ACQ_MAX n S D`.
* `lending_lent`: `LendingOwes.lent` of
  concurrency/adaptive_contract.lean — from any reachable state on
  `n ≤ MAX_CPUS` CPUs, while lock `l` has a sleeper and an off-CPU
  holder (`lendHolderOff`), awaited steps under `lendAwD R T l` are
  at most `lendD n R T = LEND_BOOST_MAX n + 1` (zero dependence on
  threads strictly below the best sleeper's effective priority), with
  non-vacuity (`lending_lent_awaited`, `lending_holderOff_reached`).
  `lent` alone is the LOCK-SIDE HALF: `R` and `T` are in no term of
  `lendD`, and the holder's return is one step of its own CPU. That
  the holder's thread is then picked is the scheduler's
  (`Scheduler.Whole4.prio_bounded`, `scheduler/whole4_prio.lean`,
  `PRIO_MAX n T R A`); the two are joined, under a stated
  interface, by `lending_joined`
  (`concurrency/adaptive_lending_join.lean`, Linear PEB-1138).
  Beside it, `LendLock2.LendBoosted.epri` (`lendlock2_lent.lean`)
  connects `LendBoosted` to `Lend.best ≤ tpri[sleeper]`.
* `lending_owes`: `LendingOwes (lendingLock n)` whole — all three
  obligations (`behind`, `taken`, `lent`) discharged on `lendingLock n`.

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

/-- The symbolic bound on awaited steps to take a wanted lock
(`Lending.acqMax`), the holders' nested acquires included. -/
abbrev lendAcqMax (n S D : Nat) : Nat := Concurrency.LendLock2.ACQ_CHAIN_MAX n S D

/-- The bound where no holder is inside an acquire. -/
abbrev lendAcqMaxFlat (n S D : Nat) : Nat := Concurrency.LendLock2.ACQ_MAX n S D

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

/-- Lock `l` is wanted in `lendProg` and neither it nor a lock down
the chain of its holders has just been taken (`GoodOp`, some CPU in
`adaptive_acquire(l)`, `Fresh`). The holder of `l` may be inside an
acquire. -/
def lendWant {n : Nat} (sA : Sys n) (l : Nat) : Prop :=
  Concurrency.LendLock2.WantN (unren sA) l

/-- Which CPU `m` is awaited on for lock `l` in `lendProg`: the one
awaited for the last lock of `l`'s chain. -/
def lendAw {n : Nat} (S D l : Nat) (sA : Sys n) (m : Fin n) : Prop :=
  Concurrency.LendLock2.NAw S D l (unren sA) m

/-- `lendWant` as it was before the chain: with `NoNest`, false where
the holder of `l` is inside an acquire. -/
def lendWantFlat {n : Nat} (sA : Sys n) (l : Nat) : Prop :=
  Concurrency.LendLock2.Want (unren sA) l

/-- The awaited CPU of `lendWantFlat`. -/
def lendAwFlat {n : Nat} (S D l : Nat) (sA : Sys n) (m : Fin n) : Prop :=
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

private theorem same_symm {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) :
    SameNonSelf s2 s1 :=
  ⟨h.g.symm, fun c => (h.pc c).symm, fun c => (h.id c).symm,
    fun c x h1 h2 => (h.loc c x h1 h2).symm⟩

private theorem same_nest15 {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) :
    Concurrency.LendLock2.nest15 (s1.cpu c) ↔ Concurrency.LendLock2.nest15 (s2.cpu c) := by
  unfold Concurrency.LendLock2.nest15
  rw [h.pc c, same_pushing h c]

private theorem same_hop {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {l l' : Nat}
    (hh : Concurrency.LendLock2.Hop s1 l l') : Concurrency.LendLock2.Hop s2 l l' := by
  obtain ⟨c, ho, hn, hl⟩ := hh
  exact ⟨c, by rw [← h.g]; exact ho, (same_nest15 h c).1 hn,
    by rw [← h.loc c "l" (by decide) (by decide)]; exact hl⟩

private theorem same_noHop {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {l : Nat}
    (hh : Concurrency.LendLock2.NoHop s1 l) : Concurrency.LendLock2.NoHop s2 l :=
  fun c ho hn => hh c (by rw [h.g]; exact ho) ((same_nest15 h c).2 hn)

private theorem same_fresh {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {l : Nat}
    (hf : Concurrency.LendLock2.Fresh s1 l) : Concurrency.LendLock2.Fresh s2 l := by
  induction hf with
  | leaf hna hnh => exact .leaf (mt (same_acq h _).2 hna) (same_noHop h hnh)
  | hop hna hh _ ih => exact .hop (mt (same_acq h _).2 hna) (same_hop h hh) ih

private theorem same_onChain {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {l m : Nat}
    (hc : Concurrency.LendLock2.OnChain s1 l m) : Concurrency.LendLock2.OnChain s2 l m := by
  induction hc with
  | here l => exact .here l
  | hop hh _ ih => exact .hop (same_hop h hh) ih

private theorem same_goodOp {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2)
    (hg : Concurrency.LendLock2.GoodOp s1) : Concurrency.LendLock2.GoodOp s2 := by
  intro c hp ht
  rw [← h.loc c "op" (by decide) (by decide)]
  exact hg c (by rw [h.pc c]; exact hp) (by rw [h.loc c "top" (by decide) (by decide)]; exact ht)

private theorem same_wantN_mp {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {l : Nat}
    (hw : Concurrency.LendLock2.WantN s1 l) : Concurrency.LendLock2.WantN s2 l := by
  refine ⟨hw.lock, same_goodOp h hw.good, ?_, same_fresh h hw.fresh⟩
  obtain ⟨c, hc⟩ := hw.some
  refine ⟨c, ?_⟩
  unfold Concurrency.LendLock2.wants at hc ⊢
  rwa [h.loc c "l" (by decide) (by decide), h.pc c, h.loc c "old" (by decide) (by decide)] at hc

private theorem same_wantN {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) :
    Concurrency.LendLock2.WantN s1 l ↔ Concurrency.LendLock2.WantN s2 l :=
  ⟨same_wantN_mp h, same_wantN_mp (same_symm h)⟩

private theorem same_naw_mp {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) {S D l : Nat}
    {m : Fin n} (ha : Concurrency.LendLock2.CAw S D s1 l m) :
    Concurrency.LendLock2.CAw S D s2 l m := by
  induction ha with
  | leaf hnh hA => exact .leaf (same_noHop h hnh) ((same_aaw h S D _ _).1 hA)
  | hop hh _ ih => exact .hop (same_hop h hh) ih

private theorem same_naw {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2)
    (S D l : Nat) (m : Fin n) :
    Concurrency.LendLock2.NAw S D l s1 m ↔ Concurrency.LendLock2.NAw S D l s2 m :=
  ⟨same_naw_mp h, same_naw_mp (same_symm h)⟩

/-- **The lending lock's bounded lock-taking liveness (`LendingOwes.taken`),
the holders' nested acquires included.** From any reachable state of
`lendProg` on `n ≤ MAX_CPUS` CPUs, while lock `l` is wanted and no lock on
its chain has just been taken (`lendWant`), the CPUs awaited by
`lendAw S D l` take at most `lendAcqMax n S D` steps between them. Not a
bound on the steps before `l` is taken if other CPUs barge on the chain's
locks (concurrency/lendlock2_chain.lean's head). -/
theorem lending_taken {n : Nat} :
    Live (n := n) lendProg lendSound lendWant lendAw (lendAcqMax n) :=
  Concurrency.LendLock2.Apart.equiv_live
    (fun h => Concurrency.LendLock2.inv_reach h.2)
    Concurrency.LendLock2.acquire_chain_bounded
    (fun h => by
      obtain ⟨s0, hr0, hE0⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd h.2
      exact ⟨s0, ⟨h.1, hr0⟩, hE0⟩)
    (fun hE => same_wantN (equiv_sameNonSelf hE) _)
    (fun hE => same_naw (equiv_sameNonSelf hE) _ _ _ _)

/-- **The same where no holder is inside an acquire**, as it stood
before the chain: while `lendWantFlat` holds, the CPUs awaited by
`lendAwFlat S D l` take at most `lendAcqMaxFlat n S D = ACQ_MAX n S D`
steps between them before `l` is taken. -/
theorem lending_taken_unnested {n : Nat} :
    Live (n := n) lendProg lendSound lendWantFlat lendAwFlat (lendAcqMaxFlat n) :=
  Concurrency.LendLock2.Apart.equiv_live
    (fun h => Concurrency.LendLock2.inv_reach h.2)
    Concurrency.LendLock2.acquire_bounded_from
    (fun h => by
      obtain ⟨s0, hr0, hE0⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd h.2
      exact ⟨s0, ⟨h.1, hr0⟩, hE0⟩)
    (fun hE => same_want (equiv_sameNonSelf hE) _)
    (fun hE => same_aaw (equiv_sameNonSelf hE) _ _ _ _)

/-- Every state `lending_taken_unnested` covers, `lending_taken` covers. -/
theorem lendWantFlat_lendWant {n : Nat} {sA : Sys n} {l : Nat} (h : lendWantFlat sA l) :
    lendWant sA l :=
  Concurrency.LendLock2.want_wantN h

/-- Every reachable `lendWant` state has an awaited CPU (`lendAw`). -/
theorem lending_acq_awaited {n : Nat} {sA : Sys n} (hS : lendSound sA) (S D : Nat) {l : Nat}
    (hW : lendWant sA l) : ∃ m : Fin n, lendAw S D l sA m := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hWs : Concurrency.LendLock2.WantN s l := (same_wantN (equiv_sameNonSelf hE) l).1 hW
  obtain ⟨m, hm⟩ := Concurrency.LendLock2.chain_awaited hS.1 hr S D hWs
  exact ⟨m, (same_naw (equiv_sameNonSelf hE) S D l m).2 hm⟩

/-- A step of `lendProg` that preserves `GoodOp` and ends `lendWant` ends
where a compare-and-swap has just taken a lock on the chain from `l`
(`acq`): `l`, or a lock further down that its waiter still wants. -/
theorem lending_want_exit {n : Nat} {sA : Sys n} (hS : lendSound sA) {l : Nat}
    (hW : lendWant sA l) (k : Fin n) (v : Nat)
    (hg : Concurrency.LendLock2.GoodOp (unren (step lendProg sA k v)))
    (hd : ¬ lendWant (step lendProg sA k v) l) :
    ∃ m, Concurrency.LendLock2.OnChain (unren (step lendProg sA k v)) l m ∧
      Concurrency.LendLock2.acq (unren (step lendProg sA k v)) m := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hE' := Concurrency.LendLock2.Apart.equiv_step (Concurrency.LendLock2.inv_reach hr) hE k v
  have hSame := equiv_sameNonSelf hE
  have hSame' := equiv_sameNonSelf hE'
  have hWs : Concurrency.LendLock2.WantN s l := (same_wantN hSame l).1 hW
  have hgs : Concurrency.LendLock2.GoodOp (step Concurrency.LendLock2.prog s k v) :=
    same_goodOp hSame' hg
  have hds : ¬ Concurrency.LendLock2.WantN (step Concurrency.LendLock2.prog s k v) l :=
    fun hw => hd ((same_wantN hSame' l).2 hw)
  obtain ⟨m, hc, ha⟩ := Concurrency.LendLock2.wantN_exit hr hWs k v hgs hds
  exact ⟨m, same_onChain (same_symm hSame') hc, (same_acq hSame' m).2 ha⟩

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
  refine ⟨sA, ⟨hS.1, hrA⟩,
    (same_wantN (equiv_sameNonSelf hE) 1).2 (Concurrency.LendLock2.want_wantN hW),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE.pc]; exact hp0
  · rw [show "state" = Concurrency.LendLock2.Apart.ownW "state" by decide, hE.mem]; exact hst
  · rw [show "ll_on" = Concurrency.LendLock2.Apart.ownW "on" by decide, hE.mem]; exact hon
  · rw [hE.pc]; exact hp1
  · rw [show "owner" = Concurrency.LendLock2.Apart.ownW "owner" by decide, hE.mem]; exact ho1
  · rw [show "ll_inh" = Concurrency.LendLock2.Apart.ownW "inh" by decide, hE.mem]; exact hinh

/-- **Non-vacuity of the nested case on `lendProg`**: on 3 CPUs,
`lendProg` reaches a sound state satisfying `lendWant sA 1` in which
CPU 0 is asleep on lock 1 (`pc = 238`, `ll_on[1] = 1`), lock 1's holder
CPU 1 is asleep on lock 2 (`pc = 238`, `owner[1] = 2`, `ll_on[2] = 2`),
and CPU 2 holds lock 2 off its CPU (`pc = 382`, `owner[2] = 3`). The
theorem as it stood (`lendWantFlat`) promises nothing there. -/
theorem lending_nest_want :
    ∃ sA : Sys 3, lendSound sA ∧ lendWant sA 1 ∧ ¬ lendWantFlat sA 1 ∧
      (sA.cpu ⟨0, by omega⟩).pc = 238 ∧
      sA.g "ll_on" 1 = 1 ∧
      sA.g "owner" 1 = 2 ∧
      (sA.cpu ⟨1, by omega⟩).pc = 238 ∧
      sA.g "ll_on" 2 = 2 ∧
      sA.g "owner" 2 = 3 ∧
      (sA.cpu ⟨2, by omega⟩).pc = 382 := by
  obtain ⟨hS, hW, -, hnW⟩ := Concurrency.LendLock2.nest_wantN
  obtain ⟨hp0, -, -, hon1, ho1, hp1, -, -, hon2, -, ho2, hp2, -, -⟩ :=
    Concurrency.LendLock2.nest_reached
  obtain ⟨sA, hrA, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_fwd hS.2
  refine ⟨sA, ⟨hS.1, hrA⟩, (same_wantN (equiv_sameNonSelf hE) 1).2 hW,
    fun h => hnW ((same_want (equiv_sameNonSelf hE) 1).1 h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE.pc]; exact hp0
  · rw [show "ll_on" = Concurrency.LendLock2.Apart.ownW "on" by decide, hE.mem]; exact hon1
  · rw [show "owner" = Concurrency.LendLock2.Apart.ownW "owner" by decide, hE.mem]; exact ho1
  · rw [hE.pc]; exact hp1
  · rw [show "ll_on" = Concurrency.LendLock2.Apart.ownW "on" by decide, hE.mem]; exact hon2
  · rw [show "owner" = Concurrency.LendLock2.Apart.ownW "owner" by decide, hE.mem]; exact ho2
  · rw [hE.pc]; exact hp2

/-! ## Stage 3: `LendingOwes.lent` and the complete `LendingOwes` theorem -/

/-- Holder-off-CPU predicate on `lendProg` states (unrenamed to `lendlock2`). -/
def lendHolderOff {n : Nat} (sA : Sys n) (l : Nat) : Prop :=
  Concurrency.LendLock2.HolderOff (unren sA) l

/-- Awaited CPU relation for `lendHolderOff` on `lendProg` states. -/
noncomputable def lendAwD {n : Nat} (R T l : Nat) (sA : Sys n) (m : Fin n) : Prop :=
  Concurrency.LendLock2.LAwD R T l (unren sA) m

/-- Symbolic bound on awaited steps while `lendHolderOff` holds (zero dependence
on threads strictly below the best sleeper's effective priority). -/
def lendD (n _R _T : Nat) : Nat :=
  Concurrency.LendLock2.LEND_BOOST_MAX n + 1

private theorem same_holderOff {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) :
    Concurrency.LendLock2.HolderOff s1 l ↔ Concurrency.LendLock2.HolderOff s2 l := by
  unfold Concurrency.LendLock2.HolderOff
  simp only [h.g, h.pc]

private theorem same_relBusy {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) (l : Nat) :
    Concurrency.LendLock2.relBusy (s1.cpu c) l ↔ Concurrency.LendLock2.relBusy (s2.cpu c) l := by
  unfold Concurrency.LendLock2.relBusy Concurrency.LendLock2.clearing Concurrency.LendLock2.relP
  rw [h.pc c, h.loc c "w" (by decide) (by decide), h.loc c "l" (by decide) (by decide)]

private theorem same_staleWalk {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n)
    (l : Nat) (ho : Fin n) :
    Concurrency.LendLock2.staleWalk (s1.cpu c) l ho ↔ Concurrency.LendLock2.staleWalk (s2.cpu c) l ho := by
  unfold Concurrency.LendLock2.staleWalk Concurrency.LendLock2.pinP
  rw [h.pc c, h.loc c "x" (by decide) (by decide), h.loc c "o" (by decide) (by decide)]

private theorem same_winBusy {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (c : Fin n) (l : Nat) :
    Concurrency.LendLock2.winBusy (s1.cpu c) l ↔ Concurrency.LendLock2.winBusy (s2.cpu c) l := by
  unfold Concurrency.LendLock2.winBusy Concurrency.LendLock2.unWin Concurrency.LendLock2.Win
    Concurrency.LendLock2.lendingWin Concurrency.LendLock2.raisedWin
  rw [h.pc c, h.loc c "l" (by decide) (by decide), h.loc c "x" (by decide) (by decide),
      h.loc c "l2" (by decide) (by decide)]

private theorem same_minRelRank {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2) (l : Nat) :
    Concurrency.LendLock2.minRelRank s1 l = Concurrency.LendLock2.minRelRank s2 l := by
  unfold Concurrency.LendLock2.minRelRank
  have hgen : ∀ (L : List (Fin n)) (a : Nat),
      L.foldl (fun acc c => if Concurrency.LendLock2.relBusy (s1.cpu c) l then
          min acc (Concurrency.LendLock2.rank Concurrency.LendLock2.DEPTH s1 (s1.cpu c)) else acc) a =
      L.foldl (fun acc c => if Concurrency.LendLock2.relBusy (s2.cpu c) l then
          min acc (Concurrency.LendLock2.rank Concurrency.LendLock2.DEPTH s2 (s2.cpu c)) else acc) a := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons y L ih =>
      intro a; simp only [List.foldl_cons, same_relBusy h y l, same_rank h _ y]; exact ih _
  exact hgen (List.finRange n) _

private theorem same_lawD {n : Nat} {s1 s2 : Sys n} (h : SameNonSelf s1 s2)
    (R T l : Nat) (m : Fin n) :
    Concurrency.LendLock2.LAwD R T l s1 m ↔ Concurrency.LendLock2.LAwD R T l s2 m := by
  have hRel : Concurrency.LendLock2.hasRel s1 l ↔ Concurrency.LendLock2.hasRel s2 l :=
    exists_congr (fun c => same_relBusy h c l)
  have hStale : ∀ ho, Concurrency.LendLock2.hasStale s1 l ho ↔ Concurrency.LendLock2.hasStale s2 l ho :=
    fun ho => exists_congr (fun c => same_staleWalk h c l ho)
  have hStaleInh : ∀ ho, Concurrency.LendLock2.hasStaleInh s1 l ho ↔ Concurrency.LendLock2.hasStaleInh s2 l ho := by
    intro ho; unfold Concurrency.LendLock2.hasStaleInh; rw [h.g]
  have hBoost : ∀ ho, Concurrency.LendLock2.LendBoosted s1 l ho ↔ Concurrency.LendLock2.LendBoosted s2 l ho := by
    intro ho; unfold Concurrency.LendLock2.LendBoosted; simp only [h.g, h.pc]
  have hTran : ∀ j, Concurrency.LendLock2.tranAw s1 j m ↔ Concurrency.LendLock2.tranAw s2 j m := by
    intro j; unfold Concurrency.LendLock2.tranAw Concurrency.LendLock2.LAw
    simp only [h.pc j, same_aw h _ j m]
  unfold Concurrency.LendLock2.LAwD Concurrency.LendLock2.LAw
  by_cases hH : ∃ ho : Fin n, s1.g "owner" l = ho.val + 1
  · have hH2 : ∃ ho : Fin n, s2.g "owner" l = ho.val + 1 := by rw [← h.g]; exact hH
    rw [dite_eq_left hH, dite_eq_left hH2]
    have hch : Classical.choose hH = Classical.choose hH2 := by
      have e1 := Classical.choose_spec hH
      have e2 := Classical.choose_spec hH2
      have he : s1.g "owner" l = s2.g "owner" l := congrFun (congrFun h.g "owner") l
      exact Fin.ext (by omega)
    dsimp only; rw [hch]
    by_cases h1 : Concurrency.LendLock2.hasRel s1 l
    · rw [ite_eq_left h1, ite_eq_left (hRel.1 h1)]
      exact exists_congr fun c => by
        rw [same_relBusy h c l, same_rank h _ c, same_minRelRank h l, same_aw h _ c m]
    · rw [ite_eq_right h1, ite_eq_right (mt hRel.2 h1)]
      by_cases h2 : Concurrency.LendLock2.hasStale s1 l (Classical.choose hH2)
      · rw [ite_eq_left h2, ite_eq_left ((hStale _).1 h2)]
        exact exists_congr fun c => by rw [same_staleWalk h c l _, same_aw h _ c m]
      · rw [ite_eq_right h2, ite_eq_right (mt (hStale _).2 h2)]
        by_cases h3 : Concurrency.LendLock2.hasStaleInh s1 l (Classical.choose hH2)
        · rw [ite_eq_left h3, ite_eq_left ((hStaleInh _).1 h3)]
          exact exists_congr fun j => by rw [h.g, hTran j]
        · rw [ite_eq_right h3, ite_eq_right (mt (hStaleInh _).2 h3)]
          by_cases h4 : ¬ Concurrency.LendLock2.LendBoosted s1 l (Classical.choose hH2)
          · rw [ite_eq_left h4, ite_eq_left (fun hb => h4 ((hBoost _).2 hb))]
            exact exists_congr fun c => by rw [same_winBusy h c l, same_aw h _ c m]
          · rw [ite_eq_right h4, ite_eq_right (fun hn => hn ((hBoost _).1 (Classical.byContradiction h4)))]
  · have hH2 : ¬ ∃ ho : Fin n, s2.g "owner" l = ho.val + 1 := by rw [← h.g]; exact hH
    rw [dite_eq_right hH, dite_eq_right hH2]

/-- **The lending lock's bounded off-CPU holder liveness (`LendingOwes.lent`).**
From any reachable state of `lendProg` on `n ≤ MAX_CPUS` CPUs, while lock `l`
has a sleeper and an off-CPU holder (`lendHolderOff`), awaited steps under
`lendAwD R T l` are at most `lendD n R T = LEND_BOOST_MAX n + 1` (counting zero
threads strictly below the best sleeper's effective priority). -/
theorem lending_lent {n : Nat} {R T : Nat} {s0 s : Sys n}
    (hS0 : lendSound s0) (_hT : 0 < T) (l : Nat) {σ : Trace n} {c : Nat}
    (hr : Reach lendProg s0 s)
    (ha : Awaited lendProg (fun s => lendHolderOff s l) (lendAwD R T l) s σ c) :
    c ≤ lendD n R T := by
  obtain ⟨s0', hr0', hE0⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS0.2
  obtain ⟨s', hr', hIs', hE⟩ :=
    Concurrency.LendLock2.Apart.equiv_reach_bwd_from (Concurrency.LendLock2.inv_reach hr0') hE0 hr
  have hrInit : Reach Concurrency.LendLock2.prog (init n) s' :=
    Concurrency.LendLock2.reach_trans hr0' hr'
  have ha' := Concurrency.LendLock2.Apart.equiv_awaited
    (P := fun s => Concurrency.LendLock2.HolderOff s l)
    (PA := fun sA => lendHolderOff sA l)
    (Aw := Concurrency.LendLock2.LAwD R T l)
    (AwA := lendAwD R T l)
    (fun hEq => same_holderOff (equiv_sameNonSelf hEq) l)
    (fun hEq => same_lawD (equiv_sameNonSelf hEq) R T l _)
    hIs' hE ha
  exact Concurrency.LendLock2.lent_bounded hS0.1 hrInit ha'

/-- Every reachable `lendHolderOff` state names a real awaited CPU (`lendAwD`). -/
theorem lending_lent_awaited {n : Nat} {sA : Sys n} (hS : lendSound sA) (R T : Nat) {l : Nat}
    (hHO : lendHolderOff sA l) : ∃ m : Fin n, lendAwD R T l sA m := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hHOs : Concurrency.LendLock2.HolderOff s l :=
    (same_holderOff (equiv_sameNonSelf hE) l).1 hHO
  obtain ⟨m, hm⟩ := Concurrency.LendLock2.lent_awaited hS.1 hr (R := R) (T := T) hHOs
  exact ⟨m, (same_lawD (equiv_sameNonSelf hE) R T l m).2 hm⟩

/-- **Non-vacuity for `lendHolderOff` on `lendProg`**: on 2 CPUs, `lendProg` reaches
a sound state satisfying `lendHolderOff sA 1`. -/
theorem lending_holderOff_reached :
    ∃ sA : Sys 2, lendSound sA ∧ lendHolderOff sA 1 := by
  obtain ⟨s, hr, hHO⟩ := Concurrency.LendLock2.holderOff_reached
  obtain ⟨sA, hrA, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_fwd hr
  exact ⟨sA, ⟨by decide, hrA⟩, (same_holderOff (equiv_sameNonSelf hE) 1).2 hHO⟩

/-- **The lending lock package (`Lending n`)**, ready for the adaptive lock's
contract (`concurrency/adaptive_contract.lean`). -/
noncomputable def lendingLock (n : Nat) : Lending n where
  acq := lendAcquire
  rel := lendRelease
  mapA := lendAcquireMap
  mapR := lendReleaseMap
  privW := lendWords
  privL := lendLocals
  prog := lendProg
  Sound := lendSound
  Want := lendWant
  Aw := lendAw
  acqMax := lendAcqMax n
  HolderOff := lendHolderOff
  AwD := lendAwD
  lendD := lendD n

/-- **All three obligations of the adaptive lock's contract for the lending bodies
(`LendingOwes`, PEB-1098 stages 1–3)**: `behind` (safety refinement), `taken`
(bounded lock acquisition), and `lent` (bounded off-CPU holder priority lending
and claim). -/
theorem lending_owes {n : Nat} : LendingOwes (lendingLock n) where
  behind := lending_behind
  taken := lending_taken
  lent := @lending_lent n

/-- info: 'Concurrency.Adaptive.Spec.lending_behind' depends on axioms: [propext] -/
#guard_msgs in #print axioms lending_behind

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_lending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_lending

/-- info: 'Concurrency.Adaptive.Spec.lending_prog_bodies' depends on axioms: [propext] -/
#guard_msgs in #print axioms lending_prog_bodies

/-- info: 'Concurrency.Adaptive.Spec.lending_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_taken

/-- info: 'Concurrency.Adaptive.Spec.lending_taken_unnested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_taken_unnested

/-- info: 'Concurrency.Adaptive.Spec.lending_want_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_want_exit

/-- info: 'Concurrency.Adaptive.Spec.lending_asleep_want' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_asleep_want

/-- info: 'Concurrency.Adaptive.Spec.lending_nest_want' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_nest_want

/-- info: 'Concurrency.Adaptive.Spec.lending_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_lent

/-- info: 'Concurrency.Adaptive.Spec.lending_lent_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_lent_awaited

/-- info: 'Concurrency.Adaptive.Spec.lending_holderOff_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_holderOff_reached

/-- info: 'Concurrency.Adaptive.Spec.lending_owes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_owes

end Concurrency.Adaptive.Spec
