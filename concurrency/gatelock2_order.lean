-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_cand

/-!
# concurrency/gatelock2_order.lean

The lock order and the walk's ascent, of concurrency/gatelock2.lean's
listing, on at most `MAX_CPUS = 8` CPUs under SC (Linear PEB-1144).
This is concurrency/lendlock2_order.lean at the gate-word listing's
pcs.

* `two_chains_ascend`: of two chains one CPU holds, the lower is its
  own lock's, held by the block path.
* `ord_reach`: a walker that read a lock from `on[o]` saw a strictly
  higher chain, as long as `o` stays in that enrolment.
* `hop_ascends_at_189`, `staleHop_step_self`, `staleHop_step_other`,
  `staleHop_at_204`: at the hop's assignment of its chain either the
  hop strictly ascends, or the state is a stale hop, which every
  later step keeps and which fails the re-check.

What differs. The thread the walk read at `x` is the gate's. If it
owns `x`, `x` is on its stack below the lock it sleeps on, as in
lendlock2. If it was handed the gate in its sleep loop it is off
`on` (concurrency/gatelock2_hold.lean's `handOn`), so the walk reads
no lock there and does not hop.

Of this listing: the losing release's walk (318 to 459) is a second
walker. `TwoChainsAscend` names it beside the block path;
`l2_read` and `OInv` are of either walk's read of `on[o]` (177,
396); and the stale hop is stated and proved twice, `staleHop` of
the enroller's walk and `staleHop2` of the losing release's, the
second the first with every pc moved by 219
(`hop_ascends_at_408`, `staleHop2_step_self`,
`staleHop2_step_other`, `staleHop2_at_423`). The argument at the
read is the same: the releaser holds its own lock's chain as a
release where the enroller holds it in the block path.

HOW THE SECOND WALK'S STATEMENTS WERE MADE. By the map of pcs, and
read against the listing: the 142 instructions at 318 to 459 are
those at 99 to 240, one for one, the only difference the jump
targets, each moved by 219 (compared instruction by instruction,
no mismatch). A clause at p + 219 is so the same clause at the same
instruction. What the map cannot know, what holds on entry and
what is of the caller, was read and not mapped.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-! ## Current chain of a walk -/

/-- The chain the walk currently stands at: `oc` when `ch = 0` (at the walker's
own lock `l`), otherwise `ch`. Purely local; unchanged across `177..188`. -/
def curCh (c : Cpu) : Nat := if c.l "ch" = 0 then c.l "oc" else c.l "ch"

/-- At any pinned pc (`103..106` or `113..177`), `curCh` equals `cls[x] + 1`. -/
theorem curCh_eq_cls_pin (hI : Inv s) (hK : Claim s) {c : Fin n}
    (hp : pinP (s.cpu c).pc) :
    curCh (s.cpu c) = s.g "cls" ((s.cpu c).l "x") + 1 := by
  unfold curCh
  have hp' : (103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 106) ∨
      (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨ (322 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 325) ∨
      (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396) := hp
  by_cases hch : (s.cpu c).l "ch" = 0
  · simp only [hch, ↓reduceIte]
    rw [(hK.cpu c).xOwn (by omega) hch]
    exact (hI.cpu c).ocK (by omega)
  · simp only [hch, ↓reduceIte]
    exact ((hK.cpu c).standK (by unfold hopOldP; omega) hch).1

theorem curCh_bound (hI : Inv s) {c : Fin n}
    (hp : (101 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 240) ∨
      (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 459)) :
    1 ≤ curCh (s.cpu c) ∧ curCh (s.cpu c) ≤ NCLASS := by
  have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
    inUse_alive hI (by unfold inUse; omega)
  have hcls := hI.life.clsB _ hal
  have hoc := (hI.cpu c).ocK (by omega)
  unfold curCh
  by_cases hch : (s.cpu c).l "ch" = 0
  · simp only [hch, ↓reduceIte]; omega
  · simp only [hch, ↓reduceIte]
    have ha := (hI.cpu c).chAbove hp hch
    omega

theorem holds_bound (hI : Inv s) {c : Fin n} {b : Nat} (hb : Holds (s.cpu c) b) :
    1 ≤ b ∧ b ≤ NCLASS := by
  rcases hb with ⟨hp, rfl⟩ | ⟨⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩⟩
  · have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 := by
      rcases hp with hp | hp
      · unfold outerP at hp
        exact inUse_alive hI (Or.inr (Or.inl (by omega)))
      · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold relP at hp; omega)))))))
    have hcls := hI.life.clsB _ hal
    have hoc : (s.cpu c).l "oc" = s.g "cls" ((s.cpu c).l "l") + 1 := by
      rcases hp with hp | hp
      · exact (hI.cpu c).ocK (Or.inl (by unfold outerP at hp; omega))
      · exact (hI.cpu c).ocK (Or.inr (by unfold relP at hp; omega))
    omega
  · have hpos := (hI.cpu c).chPos (by unfold hopNewP at hp; omega)
    have ha := (hI.cpu c).chAbove (by unfold hopNewP at hp; omega) hpos
    have hoc := (hI.cpu c).ocK (by unfold hopNewP at hp; omega)
    omega
  · have ha := (hI.cpu c).chAbove (by unfold hopOldP at hp; omega) hch
    have hoc := (hI.cpu c).ocK (by unfold hopOldP at hp; omega)
    omega

theorem wait_bound (hI : Inv s) {c : Fin n} (hw : waitP (s.cpu c).pc) :
    1 ≤ wch (s.cpu c) ∧ wch (s.cpu c) ≤ NCLASS := by
  unfold waitP at hw
  rcases hw with h1 | h2 | h3 | h2
  · have hh : ¬ hopP (s.cpu c).pc := by unfold hopP; omega
    simp only [wch, ite_eq_right (fun h => absurd h hh)]
    have hb := (hI.cpu c).chB (Or.inl (by omega))
    have hoc := (hI.cpu c).ocK (Or.inl (by omega))
    have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
      inUse_alive hI (Or.inr (Or.inl (by omega)))
    have hcls := hI.life.clsB _ hal
    omega
  · have hh : hopP (s.cpu c).pc := by unfold hopP; omega
    simp only [wch, eq_true hh, ↓reduceIte]
    have hpos := (hI.cpu c).chPos (by omega)
    have ha := (hI.cpu c).chAbove (by omega) hpos
    have hoc := (hI.cpu c).ocK (by omega)
    omega
  · have hh : ¬ hopP (s.cpu c).pc := by unfold hopP; omega
    simp only [wch, ite_eq_right (fun h => absurd h hh)]
    have hb := (hI.cpu c).chB (Or.inr (by omega))
    have hoc := (hI.cpu c).ocK (Or.inr (by omega))
    have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
      inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
    have hcls := hI.life.clsB _ hal
    omega
  · have hh : hopP (s.cpu c).pc := by unfold hopP; omega
    simp only [wch, eq_true hh, ↓reduceIte]
    have hpos := (hI.cpu c).chPos (by omega)
    have ha := (hI.cpu c).chAbove (by omega) hpos
    have hoc := (hI.cpu c).ocK (by omega)
    omega

/-! ## Ascending two-chains (directly from `Inv`; `LockOrder` / `lock_order` are in `gatelock2_inv` / `gatelock2_step`) -/

/-- Of two chains one CPU holds, the lower is its own lock's (`oc`),
held by the block path (`outerP`) or by the losing release in its
walk (318 to 459). -/
def TwoChainsAscend (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b b', Holds (s.cpu c) b → Holds (s.cpu c) b' → b < b' →
    b = (s.cpu c).l "oc" ∧
      (outerP (s.cpu c).pc ∨ (318 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 459))

theorem two_chains_ascend_of (hI : Inv s) : TwoChainsAscend s := by
  intro c b b' hb hb' hlt
  rcases hb with ⟨hp1, rfl⟩ | ⟨⟨hp1, rfl⟩ | ⟨hp1, hch1, rfl⟩⟩ <;>
    rcases hb' with ⟨hp2, rfl⟩ | ⟨⟨hp2, rfl⟩ | ⟨hp2, hch2, rfl⟩⟩
  · omega
  · refine ⟨rfl, ?_⟩
    rcases hp1 with hp1 | hp1
    · exact Or.inl hp1
    · exact Or.inr (by unfold relP at hp1; unfold hopNewP at hp2; omega)
  · refine ⟨rfl, ?_⟩
    rcases hp1 with hp1 | hp1
    · exact Or.inl hp1
    · exact Or.inr (by unfold relP at hp1; unfold hopOldP at hp2; omega)
  · exfalso
    have hpos := (hI.cpu c).chPos (by unfold hopNewP at hp1; omega)
    have ha := (hI.cpu c).chAbove (by unfold hopNewP at hp1; omega) hpos
    omega
  · omega
  · exfalso; unfold hopNewP at hp1; unfold hopOldP at hp2; omega
  · exfalso
    have ha := (hI.cpu c).chAbove (by unfold hopOldP at hp1; omega) hch1
    omega
  · exfalso; unfold hopOldP at hp1; unfold hopNewP at hp2; omega
  · omega

theorem two_chains_ascend (h : Reach prog (init n) s) : TwoChainsAscend s :=
  two_chains_ascend_of (inv_reach h)

/-! ## The order invariant (`OInv`) -/

/-- Per-CPU clause: after reading `l2 = on[o]` at pc `177` and before writing
`ch := sc` at pc `189`, while `o` stays at the same epoch on `l2`, the chain
of `l2` is strictly above `curCh c`. -/
structure OrdCpu (s : Sys n) (c : Cpu) : Prop where
  l2Asc : ((178 ≤ c.pc ∧ c.pc ≤ 189) ∨ (397 ≤ c.pc ∧ c.pc ≤ 408)) → c.l "l2" ≠ 0 →
    s.g "ep" (c.l "o") = c.l "e0" → s.g "on" (c.l "o") = c.l "l2" →
    curCh c < s.g "cls" (c.l "l2") + 1

/-- **The order invariant.** -/
def OInv (s : Sys n) : Prop := ∀ c : Fin n, OrdCpu s (s.cpu c)

/-! ## The frame table (`oOK`, `tblO`) -/

def ordB (p : Nat) : Bool := rg 178 189 p || rg 397 408 p

def oOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q =>
    stayOK ordB ["ch", "oc", "l2", "o", "e0"] p q ins.def? &&
    (!ordB q || (ins.keepsW "ep" && ins.keepsW "on" && ins.keepsW "cls"))

def oPcs : List Nat := [177, 396]

set_option maxRecDepth 100000 in
theorem tblO : allPcs progL.1 598 (fun p => oPcs.contains p) oOK = true := by
  decide +kernel

/-! ## The `c ≠ k` step for `OInv` -/

set_option maxRecDepth 100000 in
theorem ord_other (hI : Inv s) (hK : Claim s) (hO : OInv s) (k c : Fin n) (v : Nat)
    (hck : c ≠ k) : OrdCpu (step prog s k v) ((step prog s k v).cpu c) := by
  rw [step_cpu_other prog s k c v hck]
  refine ⟨fun hpc hl2 hep' hon' => ?_⟩
  have hle := (hI.cpu c).e0le (by omega)
  have hge := count_kept s k v ((s.cpu c).l "o")
  have he0 : s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0" := by omega
  have hon : s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
    cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
    | false => rw [step_keeps_w onWTbl k v hx] at hon'; exact hon'
    | true =>
      have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
        have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e => by
          rcases (hK.cpu c).same (by omega) hl2 he0 with h1 | ⟨_, h2⟩
          · have h1' : s.g "on" ((s.cpu k).id + 1) ≠ 0 := by rw [← hsid, ← e, h1]; exact hl2
            have := ((hK.cpu k).asleep h1').1; omega
          · exact h2 k (by omega) (by omega)
        have hst : (step prog s k v).g = s.g.set "on" ((s.cpu k).l "self") ((s.cpu k).l "l") := by
          rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
          simp [execInstr, Ref.eval, Ref.at, Expr.eval]
        rw [hst] at hon'
        simp only [Store.set_def, hne, and_false, ↓reduceIte] at hon'
        exact hon'
      · have hst : (step prog s k v).g = s.g.set "on" ((s.cpu k).l "t") 0 := by
          rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
          simp [execInstr, Ref.eval, Ref.at, Expr.eval]
        rw [hst] at hon'
        simp only [Store.set_def] at hon'
        by_cases heq : (s.cpu c).l "o" = (s.cpu k).l "t"
        · simp [heq] at hon'; exact absurd hon'.symm hl2
        · simp [heq] at hon'; exact hon'
  have hoR := (hK.cpu c).oRange (by omega)
  let j : Fin n := ⟨(s.cpu c).l "o" - 1, by omega⟩
  have honj : s.g "on" (j.val + 1) = (s.cpu c).l "l2" := by
    show s.g "on" ((s.cpu c).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
  have hcls := (enrolled_keeps_cls_gets hI hK k v honj hl2).1
  rw [hcls]
  exact (hO c).l2Asc hpc hl2 he0 hon

/-! ## The read at pc `177` (`l2_read`, `o_177`) -/

/-- At pc `177`, if `on[o] ≠ 0`, then `curCh k < cls[on[o]] + 1`. -/
theorem l2_read (hI : Inv s) (hK : Claim s) (hC : CInv s) (hA : AsleepAbove s) (k : Fin n)
    (hp : (s.cpu k).pc = 177 ∨ (s.cpu k).pc = 396) (hv : s.g "on" ((s.cpu k).l "o") ≠ 0) :
    curCh (s.cpu k) < s.g "cls" (s.g "on" ((s.cpu k).l "o")) + 1 := by
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hoR := (hK.cpu k).oRange (by omega)
  let j : Fin n := ⟨(s.cpu k).l "o" - 1, by omega⟩
  have ej : j.val + 1 = (s.cpu k).l "o" := by
    show (s.cpu k).l "o" - 1 + 1 = _; omega
  have hcand := hC.pinned k hpin (by omega)
  rw [← ej] at hv hcand ⊢
  obtain ⟨hjp, hjl⟩ := hA j hv
  have hla := (hI.cpu j).lAbove (by omega)
  have hnc := (hI.cpu j).ncK (by omega)
  have htc := (hI.cpu j).tcK (Or.inl (by omega))
  have hidj := hI.ids j
  rw [curCh_eq_cls_pin hI hK hpin, hjl]
  rcases hcand with e | ⟨k2, e1, e2, e3⟩
  · have hH := hC.hold
    rcases hH.back j _ e with a | ⟨a1, a2⟩
    · -- the gate's holder owns the lock: it is on the sleeper's stack
      obtain ⟨htop, hle, _⟩ :=
        (hI.cpu j).ownsA (Or.inl (by omega)) _ (by rw [hidj]; exact a)
      have htc' := htc.2 htop
      omega
    · -- handed the gate in its sleep loop: it was popped, and is off `on`
      exfalso
      have h0 := (hH.cpu j).handOn (by dsimp only [holdP] at a2; omega)
        (by rw [a1, hidj]; exact e)
      rw [hidj] at h0
      exact hv h0
  · have ek : k2 = j := Fin.ext (by omega)
    rw [ek] at e2 e3
    exfalso
    rcases e3 with e3 | e3
    · unfold relWin at e3; omega
    · unfold tranWin at e3
      rcases e3 with ⟨-, -, h0⟩ | e3 | e3 | e3 | e3
      · rw [hidj] at h0; exact hv h0
      · omega
      · omega
      · omega
      · have hj : Holds (s.cpu j) (s.g "cls" ((s.cpu j).l "l") + 1) :=
          outHolds hI (Or.inr (by omega))
        rw [e2] at hj
        have ejk := hI.chains.one j k _ hj (pin_holds hI hK hpin)
        rw [ejk] at e3
        omega

theorem o_177 (hI : Inv s) (hK : Claim s) (hC : CInv s) (hA : AsleepAbove s) (hO : OInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 177 ∨ (s.cpu k).pc = 396) :
    OInv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    have hstep : step prog s c v =
        { g := s.g,
          cpu := upd s.cpu c { s.cpu c with
            pc := (s.cpu c).pc + 1,
            l := upd (s.cpu c).l "l2" (s.g "on" ((s.cpu c).l "o")) },
          ctx := s.ctx } := by
      rcases hp with hp | hp <;>
      · rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
        simp [execInstr, Ref.eval, Ref.at, Expr.eval]
    rw [hstep]
    dsimp only
    rw [upd_same]
    refine ⟨fun _ hl2 _ _ => ?_⟩
    have hcur : curCh { s.cpu c with
        pc := (s.cpu c).pc + 1,
        l := upd (s.cpu c).l "l2" (s.g "on" ((s.cpu c).l "o")) } = curCh (s.cpu c) := by
      simp [curCh, upd_apply]
    rw [hcur]
    have hl2' : s.g "on" ((s.cpu c).l "o") ≠ 0 := by simpa [upd_apply] using hl2
    simpa [upd_apply] using l2_read hI hK hC hA c hp hl2'
  · exact ord_other hI hK hO k c v hck

theorem neutral_o (hI : Inv s) (hK : Claim s) (hO : OInv s) {k : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : oOK (s.cpu k).pc ins = true) :
    OInv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    simp only [oOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hek, hq⟩ := hx
    rw [step_execOK hi hek]
    dsimp only
    rw [upd_same]
    obtain ⟨q1, q2⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
    have hl := exec_frame s.g (s.cpu c) v ins
    refine ⟨fun hpc hl2 hep hon => ?_⟩
    have hpcB : ordB (execInstr s.g (s.cpu c) v ins).2.pc = true := by
      simpa [ordB, rg] using hpc
    obtain ⟨a1, a2⟩ := stay_sound q1 hpcB
    simp only [hpcB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at q2
    have hch := hl "ch" (a2 "ch" (by simp))
    have hoc := hl "oc" (a2 "oc" (by simp))
    have hl2e := hl "l2" (a2 "l2" (by simp))
    have hoe := hl "o" (a2 "o" (by simp))
    have he0e := hl "e0" (a2 "e0" (by simp))
    have hcur : curCh (execInstr s.g (s.cpu c) v ins).2 = curCh (s.cpu c) := by
      simp only [curCh, hch, hoc]
    have hgep := exec_keepsW q2.1.1 s.g (s.cpu c) v
    have hgon := exec_keepsW q2.1.2 s.g (s.cpu c) v
    have hgcls := exec_keepsW q2.2 s.g (s.cpu c) v
    dsimp only at hep hon ⊢
    rw [hcur, hl2e, hgcls]
    rw [hgep, hoe, he0e] at hep
    rw [hgon, hoe, hl2e] at hon
    rw [hl2e] at hl2
    exact (hO c).l2Asc (by simpa [ordB, rg] using a1) hl2 hep hon
  · exact ord_other hI hK hO k c v hck

/-! ## Every step, every reachable state -/

theorem ord_step (hI : Inv s) (hK : Claim s) (hC : CInv s) (hA : AsleepAbove s) (hO : OInv s)
    (k : Fin n) (v : Nat) : OInv (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hO
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : oPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblO hN hx
    rw [← progL.2] at hi
    exact neutral_o hI hK hO hi ho
  | true =>
    simp only [oPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    exact o_177 hI hK hC hA hO k v hx

theorem ord_init : OInv (init n) := fun c =>
  ⟨fun hq => by simp [init] at hq⟩

/-- **The order invariant, of every reachable state.** -/
theorem ord_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : OInv s := by
  induction h with
  | refl => exact ord_init
  | next i v hr ih =>
    exact ord_step (inv_reach hr) (claim_reach hn hr) (cinv_reach hn hr) (asleep_above hn hr) ih i v

/-! ## Stale hops and ascent at pc `189` -/

/-- Pcs in a hop after `189 -> 190` and before `load ml on[o]` at `202`. -/
abbrev staleHopP (p : Nat) : Prop := p = 190 ∨ p = 192 ∨ (195 ≤ p ∧ p ≤ 202)

/-- A hop in `190..204` whose target `o` has already left `l2` or bumped `ep[o]`.
Once true, `staleHop` is preserved by every step until pc `204`, where it forces
the re-check to fail (`204 -> 205 -> 206 -> 207 -> 241`) and exit the walk. -/
def staleHop (s : Sys n) (c : Cpu) : Prop :=
  (staleHopP c.pc ∧ c.l "ch" ≠ 0 ∧
    (s.g "ep" (c.l "o") ≠ c.l "e0" ∨
     (s.g "on" (c.l "o") = 0 ∧ ∀ j : Fin n, j.val + 1 = c.l "o" →
       ¬ (36 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56)))) ∨
  (c.pc = 203 ∧ (s.g "ep" (c.l "o") ≠ c.l "e0" ∨ c.l "ml" ≠ c.l "l2")) ∨
  (c.pc = 204 ∧ (c.l "e1" ≠ c.l "e0" ∨ c.l "ml" ≠ c.l "l2"))

/-- **Hop ascent or guaranteed stale exit at pc `189`.**
When CPU `c` is at pc `189` (`ch := sc -> 190`), either:
1. the hop strictly ascends (`curCh (s.cpu c) < (s.cpu c).l "sc" ≤ NCLASS`), or
2. the post-step state satisfies `staleHop`. -/
theorem hop_ascends_at_189 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) (c : Fin n)
    (v : Nat) (hp : (s.cpu c).pc = 189) :
    (curCh (s.cpu c) < (s.cpu c).l "sc" ∧ (s.cpu c).l "sc" ≤ NCLASS) ∨
    staleHop (step prog s c v) ((step prog s c v).cpu c) := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  have hO := ord_reach hn h c
  have hsc := (hI.cpu c).scAbove (by omega)
  have hl2 := (hI.cpu c).l2Pos (by omega)
  by_cases hfresh : s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0" ∧
      s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2"
  · left
    have hasc := hO.l2Asc (by omega) hl2 hfresh.1 hfresh.2
    have hscK := (hK.cpu c).scK (by omega) hfresh.1 hfresh.2
    omega
  · right
    have hstep : step prog s c v =
        { g := s.g,
          cpu := upd s.cpu c { s.cpu c with
            pc := 190,
            l := upd (s.cpu c).l "ch" ((s.cpu c).l "sc") },
          ctx := s.ctx } := by
      rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
      simp [execInstr, Expr.eval, hp]
    rw [hstep]
    left
    dsimp only
    rw [upd_same]
    have hchPos : (s.cpu c).l "sc" ≠ 0 := by omega
    refine ⟨Or.inl rfl, by simpa [upd_apply] using hchPos, ?_⟩
    by_cases hep : s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0"
    · right
      rcases (hK.cpu c).same (by omega) hl2 hep with h1 | ⟨h1, h2⟩
      · exact absurd ⟨hep, h1⟩ hfresh
      · refine ⟨by simpa [upd_apply] using h1, fun j ej => ?_⟩
        have ej' : j.val + 1 = (s.cpu c).l "o" := by simpa [upd_apply] using ej
        by_cases ejc : j = c
        · subst ejc; rw [upd_same]; simp
        · rw [upd_ne _ _ _ _ ejc]; exact h2 j ej'
    · left; simpa [upd_apply] using hep

/-- `staleHop` is preserved by every self-step of `c` before pc `204`. -/
theorem staleHop_step_self (hI : Inv s) (c : Fin n) (v : Nat)
    (hs : staleHop s (s.cpu c)) (h204 : (s.cpu c).pc ≠ 204) :
    staleHop (step prog s c v) ((step prog s c v).cpu c) := by
  rcases hs with ⟨hp, hch, hst⟩ | ⟨hp, hst⟩ | ⟨hp, _⟩
  · -- pc in {190, 192, 195..202}
    have hcases : (s.cpu c).pc = 190 ∨ (s.cpu c).pc = 192 ∨ (s.cpu c).pc = 195 ∨
        (s.cpu c).pc = 196 ∨ (s.cpu c).pc = 197 ∨ (s.cpu c).pc = 198 ∨
        (s.cpu c).pc = 199 ∨ (s.cpu c).pc = 200 ∨ (s.cpu c).pc = 201 ∨
        (s.cpu c).pc = 202 := by unfold staleHopP at hp; omega
    -- Helper to lift `hst` when `g` keeps `ep` and `on`, `c'` keeps `o, e0, ch`, and `c'.pc` is in `staleHopP`.
    have lift : ∀ {g' : Store} {c' : Cpu},
        g' "ep" ((s.cpu c).l "o") = s.g "ep" ((s.cpu c).l "o") →
        g' "on" ((s.cpu c).l "o") = s.g "on" ((s.cpu c).l "o") →
        c'.l "o" = (s.cpu c).l "o" → c'.l "e0" = (s.cpu c).l "e0" →
        c'.l "ch" = (s.cpu c).l "ch" → staleHopP c'.pc →
        staleHop { g := g', cpu := upd s.cpu c c', ctx := s.ctx }
          (upd s.cpu c c' c) := by
      intro g' c' hep hon ho he0 hch' hp'
      left
      dsimp only
      rw [upd_same]
      refine ⟨hp', by rw [hch']; exact hch, ?_⟩
      rcases hst with h1 | ⟨h1, h2⟩
      · left; rw [ho, he0, hep]; exact h1
      · right
        refine ⟨by rw [ho, hon]; exact h1, fun j ej => ?_⟩
        rw [ho] at ej
        by_cases ejc : j = c
        · subst ejc; rw [upd_same]; unfold staleHopP at hp'; omega
        · rw [upd_ne _ _ _ _ ejc]; exact h2 j ej
    rcases hcases with hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp'
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inl rfl))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Cond.eval, Expr.eval, beq_iff_eq, hch, ↓reduceIte]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift (by simp [Store.set_def]) (by simp [Store.set_def])
        (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift rfl rfl (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Cond.eval, Expr.eval]
      by_cases hne : ((s.cpu c).l "sv" != (s.cpu c).l "tk") = true
      · simp only [bne_iff_ne] at hne
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
        exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
      · simp only [bne_iff_ne, Bool.not_eq_true'] at hne
        simp only [bne_iff_ne, hne, ↓reduceIte]
        exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift rfl rfl (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · -- pc = 202 -> 203 (`load ml on[o]`)
      have hl2 := (hI.cpu c).l2Pos (by omega)
      rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      right; left
      dsimp only
      rw [upd_same]
      refine ⟨by dsimp only; omega, ?_⟩
      rcases hst with h1 | ⟨h1, _⟩
      · left; simpa [upd_apply] using h1
      · right; simp [upd_apply, h1, Ne.symm hl2]
  · -- pc = 203 -> 204 (`load e1 ep[o]`)
    rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
    simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
    right; right
    rw [upd_same]
    refine ⟨by dsimp only; omega, ?_⟩
    rcases hst with h1 | h1
    · left; simpa [upd_apply] using h1
    · right; simpa [upd_apply] using h1
  · exact absurd hp h204

set_option maxRecDepth 100000 in
/-- `staleHop` is preserved by every step of another CPU `k ≠ c`. -/
theorem staleHop_step_other (hI : Inv s) (k c : Fin n) (v : Nat) (hck : c ≠ k)
    (hs : staleHop s (s.cpu c)) :
    staleHop (step prog s k v) ((step prog s k v).cpu c) := by
  rw [step_cpu_other prog s k c v hck]
  rcases hs with ⟨hp, hch, hst⟩ | ⟨hp, hst⟩ | ⟨hp, hst⟩
  · left
    refine ⟨hp, hch, ?_⟩
    have hle := (hI.cpu c).e0le (by unfold staleHopP at hp; omega)
    have hge := count_kept s k v ((s.cpu c).l "o")
    rcases hst with h1 | ⟨h1, h2⟩
    · left; omega
    · by_cases h35 : (s.cpu k).pc = 35 ∧ k.val + 1 = (s.cpu c).l "o"
      · left
        have hcs := (hI.cpu k).csId (Or.inl (by omega))
        have hid := hI.ids k
        have hinc : (step prog s k v).g "ep" (k.val + 1) = s.g "ep" (k.val + 1) + 1 := by
          rw [step_plain (by rw [h35.1, prog_eq]; rfl) rfl]
          simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hcs, hid]
        rw [h35.2] at hinc
        rw [hinc]
        omega
      · right
        refine ⟨?_, fun j ej => ?_⟩
        · cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
          | false => rw [step_keeps_w onWTbl k v hx]; exact h1
          | true =>
            have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hx
            rcases hx' with hp' | hp'
            · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
              have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e =>
                h2 k (by rw [hsid, hid] at e; exact e.symm) (by omega)
              rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
              simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne, h1]
            · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
              simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def]
              by_cases et : (s.cpu c).l "o" = (s.cpu k).l "t"
              · simp [et]
              · simp [et, h1]
        · by_cases ejk : j = k
          · subst ejk
            have hne35 : (s.cpu j).pc ≠ 35 := fun h => h35 ⟨h, ej⟩
            exact not_in_36_56_step j v hne35 (h2 j ej)
          · rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
  · right; left
    refine ⟨hp, ?_⟩
    rcases hst with h1 | h1
    · left
      have hle := (hI.cpu c).e0le (by omega)
      have hge := count_kept s k v ((s.cpu c).l "o")
      omega
    · right; exact h1
  · right; right; exact ⟨hp, hst⟩

/-- At pc `204`, `staleHop` forces the re-check to fail to pc `205`. -/
theorem staleHop_at_204 (c : Fin n) (v : Nat)
    (hp : (s.cpu c).pc = 204) (hs : staleHop s (s.cpu c)) :
    ((step prog s c v).cpu c).pc = 205 := by
  have hcond : (s.cpu c).l "e1" ≠ (s.cpu c).l "e0" ∨ (s.cpu c).l "ml" ≠ (s.cpu c).l "l2" := by
    rcases hs with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h⟩
    · unfold staleHopP at h1; omega
    · omega
    · exact h
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Cond.eval, Expr.eval, upd_same]
  rcases hcond with h1 | h1
  · simp [bne_iff_ne, h1, hp]
  · simp [bne_iff_ne, h1, hp]

/-! ## The same of the losing release's walk (pcs + 219) -/

/-- Pcs in a hop after `408 -> 409` and before `load ml on[o]` at `421`. -/
abbrev staleHop2P (p : Nat) : Prop := p = 409 ∨ p = 411 ∨ (414 ≤ p ∧ p ≤ 421)

/-- A hop in `409..423` whose target `o` has already left `l2` or bumped `ep[o]`.
Once true, `staleHop2` is preserved by every step until pc `423`, where it forces
the re-check to fail (`423 -> 424 -> 206 -> 207 -> 241`) and exit the walk. -/
def staleHop2 (s : Sys n) (c : Cpu) : Prop :=
  (staleHop2P c.pc ∧ c.l "ch" ≠ 0 ∧
    (s.g "ep" (c.l "o") ≠ c.l "e0" ∨
     (s.g "on" (c.l "o") = 0 ∧ ∀ j : Fin n, j.val + 1 = c.l "o" →
       ¬ (36 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56)))) ∨
  (c.pc = 422 ∧ (s.g "ep" (c.l "o") ≠ c.l "e0" ∨ c.l "ml" ≠ c.l "l2")) ∨
  (c.pc = 423 ∧ (c.l "e1" ≠ c.l "e0" ∨ c.l "ml" ≠ c.l "l2"))

/-- **Hop ascent or guaranteed stale exit at pc `408`.**
When CPU `c` is at pc `408` (`ch := sc -> 409`), either:
1. the hop strictly ascends (`curCh (s.cpu c) < (s.cpu c).l "sc" ≤ NCLASS`), or
2. the post-step state satisfies `staleHop2`. -/
theorem hop_ascends_at_408 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) (c : Fin n)
    (v : Nat) (hp : (s.cpu c).pc = 408) :
    (curCh (s.cpu c) < (s.cpu c).l "sc" ∧ (s.cpu c).l "sc" ≤ NCLASS) ∨
    staleHop2 (step prog s c v) ((step prog s c v).cpu c) := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  have hO := ord_reach hn h c
  have hsc := (hI.cpu c).scAbove (by omega)
  have hl2 := (hI.cpu c).l2Pos (by omega)
  by_cases hfresh : s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0" ∧
      s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2"
  · left
    have hasc := hO.l2Asc (by omega) hl2 hfresh.1 hfresh.2
    have hscK := (hK.cpu c).scK (by omega) hfresh.1 hfresh.2
    omega
  · right
    have hstep : step prog s c v =
        { g := s.g,
          cpu := upd s.cpu c { s.cpu c with
            pc := 409,
            l := upd (s.cpu c).l "ch" ((s.cpu c).l "sc") },
          ctx := s.ctx } := by
      rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
      simp [execInstr, Expr.eval, hp]
    rw [hstep]
    left
    dsimp only
    rw [upd_same]
    have hchPos : (s.cpu c).l "sc" ≠ 0 := by omega
    refine ⟨Or.inl rfl, by simpa [upd_apply] using hchPos, ?_⟩
    by_cases hep : s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0"
    · right
      rcases (hK.cpu c).same (by omega) hl2 hep with h1 | ⟨h1, h2⟩
      · exact absurd ⟨hep, h1⟩ hfresh
      · refine ⟨by simpa [upd_apply] using h1, fun j ej => ?_⟩
        have ej' : j.val + 1 = (s.cpu c).l "o" := by simpa [upd_apply] using ej
        by_cases ejc : j = c
        · subst ejc; rw [upd_same]; simp
        · rw [upd_ne _ _ _ _ ejc]; exact h2 j ej'
    · left; simpa [upd_apply] using hep

/-- `staleHop2` is preserved by every self-step of `c` before pc `423`. -/
theorem staleHop2_step_self (hI : Inv s) (c : Fin n) (v : Nat)
    (hs : staleHop2 s (s.cpu c)) (h204 : (s.cpu c).pc ≠ 423) :
    staleHop2 (step prog s c v) ((step prog s c v).cpu c) := by
  rcases hs with ⟨hp, hch, hst⟩ | ⟨hp, hst⟩ | ⟨hp, _⟩
  · -- pc in {409, 411, 414..421}
    have hcases : (s.cpu c).pc = 409 ∨ (s.cpu c).pc = 411 ∨ (s.cpu c).pc = 414 ∨
        (s.cpu c).pc = 415 ∨ (s.cpu c).pc = 416 ∨ (s.cpu c).pc = 417 ∨
        (s.cpu c).pc = 418 ∨ (s.cpu c).pc = 419 ∨ (s.cpu c).pc = 420 ∨
        (s.cpu c).pc = 421 := by unfold staleHop2P at hp; omega
    -- Helper to lift `hst` when `g` keeps `ep` and `on`, `c'` keeps `o, e0, ch`, and `c'.pc` is in `staleHop2P`.
    have lift : ∀ {g' : Store} {c' : Cpu},
        g' "ep" ((s.cpu c).l "o") = s.g "ep" ((s.cpu c).l "o") →
        g' "on" ((s.cpu c).l "o") = s.g "on" ((s.cpu c).l "o") →
        c'.l "o" = (s.cpu c).l "o" → c'.l "e0" = (s.cpu c).l "e0" →
        c'.l "ch" = (s.cpu c).l "ch" → staleHop2P c'.pc →
        staleHop2 { g := g', cpu := upd s.cpu c c', ctx := s.ctx }
          (upd s.cpu c c' c) := by
      intro g' c' hep hon ho he0 hch' hp'
      left
      dsimp only
      rw [upd_same]
      refine ⟨hp', by rw [hch']; exact hch, ?_⟩
      rcases hst with h1 | ⟨h1, h2⟩
      · left; rw [ho, he0, hep]; exact h1
      · right
        refine ⟨by rw [ho, hon]; exact h1, fun j ej => ?_⟩
        rw [ho] at ej
        by_cases ejc : j = c
        · subst ejc; rw [upd_same]; unfold staleHop2P at hp'; omega
        · rw [upd_ne _ _ _ _ ejc]; exact h2 j ej
    rcases hcases with hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp'
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inl rfl))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Cond.eval, Expr.eval, beq_iff_eq, hch, ↓reduceIte]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift (by simp [Store.set_def]) (by simp [Store.set_def])
        (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift rfl rfl (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Cond.eval, Expr.eval]
      by_cases hne : ((s.cpu c).l "sv" != (s.cpu c).l "tk") = true
      · simp only [bne_iff_ne] at hne
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
        exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
      · simp only [bne_iff_ne, Bool.not_eq_true'] at hne
        simp only [bne_iff_ne, hne, ↓reduceIte]
        exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      exact lift rfl rfl (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
        (Or.inr (Or.inr (by dsimp only; omega)))
    · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr]
      exact lift rfl rfl rfl rfl rfl (Or.inr (Or.inr (by dsimp only; omega)))
    · -- pc = 421 -> 422 (`load ml on[o]`)
      have hl2 := (hI.cpu c).l2Pos (by omega)
      rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
      simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
      right; left
      dsimp only
      rw [upd_same]
      refine ⟨by dsimp only; omega, ?_⟩
      rcases hst with h1 | ⟨h1, _⟩
      · left; simpa [upd_apply] using h1
      · right; simp [upd_apply, h1, Ne.symm hl2]
  · -- pc = 422 -> 423 (`load e1 ep[o]`)
    rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
    simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
    right; right
    rw [upd_same]
    refine ⟨by dsimp only; omega, ?_⟩
    rcases hst with h1 | h1
    · left; simpa [upd_apply] using h1
    · right; simpa [upd_apply] using h1
  · exact absurd hp h204

set_option maxRecDepth 100000 in
/-- `staleHop2` is preserved by every step of another CPU `k ≠ c`. -/
theorem staleHop2_step_other (hI : Inv s) (k c : Fin n) (v : Nat) (hck : c ≠ k)
    (hs : staleHop2 s (s.cpu c)) :
    staleHop2 (step prog s k v) ((step prog s k v).cpu c) := by
  rw [step_cpu_other prog s k c v hck]
  rcases hs with ⟨hp, hch, hst⟩ | ⟨hp, hst⟩ | ⟨hp, hst⟩
  · left
    refine ⟨hp, hch, ?_⟩
    have hle := (hI.cpu c).e0le (by unfold staleHop2P at hp; omega)
    have hge := count_kept s k v ((s.cpu c).l "o")
    rcases hst with h1 | ⟨h1, h2⟩
    · left; omega
    · by_cases h35 : (s.cpu k).pc = 35 ∧ k.val + 1 = (s.cpu c).l "o"
      · left
        have hcs := (hI.cpu k).csId (Or.inl (by omega))
        have hid := hI.ids k
        have hinc : (step prog s k v).g "ep" (k.val + 1) = s.g "ep" (k.val + 1) + 1 := by
          rw [step_plain (by rw [h35.1, prog_eq]; rfl) rfl]
          simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hcs, hid]
        rw [h35.2] at hinc
        rw [hinc]
        omega
      · right
        refine ⟨?_, fun j ej => ?_⟩
        · cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
          | false => rw [step_keeps_w onWTbl k v hx]; exact h1
          | true =>
            have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hx
            rcases hx' with hp' | hp'
            · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
              have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e =>
                h2 k (by rw [hsid, hid] at e; exact e.symm) (by omega)
              rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
              simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne, h1]
            · rw [step_plain (by rw [hp', prog_eq]; rfl) rfl]
              simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def]
              by_cases et : (s.cpu c).l "o" = (s.cpu k).l "t"
              · simp [et]
              · simp [et, h1]
        · by_cases ejk : j = k
          · subst ejk
            have hne35 : (s.cpu j).pc ≠ 35 := fun h => h35 ⟨h, ej⟩
            exact not_in_36_56_step j v hne35 (h2 j ej)
          · rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
  · right; left
    refine ⟨hp, ?_⟩
    rcases hst with h1 | h1
    · left
      have hle := (hI.cpu c).e0le (by omega)
      have hge := count_kept s k v ((s.cpu c).l "o")
      omega
    · right; exact h1
  · right; right; exact ⟨hp, hst⟩

/-- At pc `423`, `staleHop2` forces the re-check to fail to pc `424`. -/
theorem staleHop2_at_423 (c : Fin n) (v : Nat)
    (hp : (s.cpu c).pc = 423) (hs : staleHop2 s (s.cpu c)) :
    ((step prog s c v).cpu c).pc = 424 := by
  have hcond : (s.cpu c).l "e1" ≠ (s.cpu c).l "e0" ∨ (s.cpu c).l "ml" ≠ (s.cpu c).l "l2" := by
    rcases hs with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h⟩
    · unfold staleHop2P at h1; omega
    · omega
    · exact h
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Cond.eval, Expr.eval, upd_same]
  rcases hcond with h1 | h1
  · simp [bne_iff_ne, h1, hp]
  · simp [bne_iff_ne, h1, hp]

/-- info: 'Concurrency.GateLock2.ord_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ord_reach

/-- info: 'Concurrency.GateLock2.two_chains_ascend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains_ascend

/-- info: 'Concurrency.GateLock2.hop_ascends_at_189' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_ascends_at_189

/-- info: 'Concurrency.GateLock2.staleHop_step_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms staleHop_step_self

/-- info: 'Concurrency.GateLock2.staleHop_step_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms staleHop_step_other

/-- info: 'Concurrency.GateLock2.staleHop_at_204' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms staleHop_at_204

/-- info: 'Concurrency.GateLock2.hop_ascends_at_408' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_ascends_at_408

/-- info: 'Concurrency.GateLock2.staleHop2_step_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms staleHop2_step_self

/-- info: 'Concurrency.GateLock2.staleHop2_step_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms staleHop2_step_other

/-- info: 'Concurrency.GateLock2.staleHop2_at_423' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms staleHop2_at_423

end Concurrency.GateLock2
