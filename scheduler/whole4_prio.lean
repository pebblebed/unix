-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_live4
import scheduler.root_fair3

/-!
# scheduler/whole4_prio.lean

Priority-filtered liveness and peer starvation-freedom on the running
scheduler loop (`scheduler/whole4.lean`, PEB-1098 stage three; also
discharges `Whole4`'s `peers_bounded` from PEB-1130).

## What is proved

For any `n ≤ Scheduler.Loop.NCPU` CPUs, CPU `d : Fin n`, queue selector
`pin : Bool` (`qOf d true = d + 8` pinned, `qOf d false = d` stealable),
priority level `lvl < 4`, and thread `τ`:

* `fifo_exists` / `fifo_unique`: every reachable state `s` of `Whole4.prog`
  determines unique FIFO chains `Q i` from `s.g "qhead" i` via `s.g "qnext"`.
* `fifo_step`: across any step `(k, v)` of `Whole4.prog`:
  - at `(s.cpu k).pc = 188` (the pick's pop of `pi`): `Q pi = next :: Q' pi`
    and every other FIFO `i ≠ pi` is unchanged (`Q' i = Q i`);
  - at any other pc: every FIFO is unchanged or appended at its tail, and at
    most one FIFO `i` grows (when `k` links into `ei` at `65, 69, 125, 129,
    277, 281`).
* `leaves_by_pop`: a thread `τ` leaves FIFO `i` ONLY at a pick's pop
  (`pc = 188`, `pi = i`, `next = τ`), about to be claimed `RUNNING`.
* `ahead`: the number of threads at priority `≤ lvl` ahead of `τ` on `d`:
  - threads ahead of `τ` on `(qOf d pin, lvl)` (`pos τ`),
  - threads on strictly better levels `< lvl` of `qOf d pin`,
  - if `pin = false`, all threads on `d`'s pinned queue `qOf d true`.
  **No thread at any level strictly below `lvl` (`> lvl`, lower priority)
  is counted.**
* `PrioDue` (Linear PEB-726, the pick limited by level): the goal
  pending in the three bounds below is that `τ` is queued on
  `(qOf d pin, lvl)` AND the thread CPU `d` runs yields to `lvl`
  (whole4_limit.lean, `Yields`: it is the idle thread, or `lvl` is its
  own level or a better one). A CPU whose running thread is strictly
  better than `lvl` and stays runnable does not serve `τ`, and no
  bound is claimed for it.
* `prio_bounded`: on any schedule allowed by the timer tick `sched TS` with
  at most `A` arrivals onto strictly-better levels `< lvl` of `qOf d pin`
  (and onto `d`'s pinned queue when `pin = false`) — with **unrestricted**
  arrivals and execution at level `lvl` and at all lower-priority levels
  `> lvl` — while `τ` stays queued on `(qOf d pin, lvl)` from a state with
  `ahead = R`, the CPUs `d` waits on take at most
  `PRIO_MAX n TS R A = (R + A + 2) * (LIVE_MAX n TS + 1)` steps.
* `prio_bounded_top`: for `pin = true`, `lvl = 0`, no higher level exists
  (`A = 0` holds for every `sched TS` schedule unconditionally!), giving
  `(R + 2) * (LIVE_MAX n TS + 1)` steps.
* `peers_bounded`: `Whole4`'s peer starvation-freedom theorem (the special
  case with `Peers`, where no thread outranks `lvl`), `(p + 2) * (LIVE_MAX n TS + 1)`.
* `prio_fair`: under `Fair F`, `τ` leaves the queue (popped to be claimed)
  within `F * PRIO_MAX n TS R A` steps of all CPUs.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## FIFOs of `Whole4` via `Whole4.refines` -/

/-- `L` is the FIFO chain at queue-level index `i` in state `s`. -/
def QAt (s : Sys n) (i : Nat) (L : List Nat) : Prop :=
  Chain (Nx s.g) (s.g "qhead" i) L

theorem QAt.unique {s : Sys n} {i : Nat} {L L' : List Nat}
    (h1 : QAt s i L) (h2 : QAt s i L') : L = L' :=
  Chain.unique (R := Nx s.g) (fun _ _ _ a b => Nx_functional a b) h1 h2

theorem fifo_exists (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) :
    ∃ Q : Nat → List Nat, ∀ i, QAt s i (Q i) := by
  obtain ⟨a, ha, he⟩ := refines hr
  obtain ⟨Q, L, hG⟩ := Whole3.good_reach hn ha
  have hhd := word_eq he "qhead" (by decide)
  have hnx := word_eq he "qnext" (by decide)
  refine ⟨Q, fun i => ?_⟩
  unfold QAt
  have hch := hG.jq.qs.chain i
  have hne : Nx a.g = Nx s.g := by funext x y; simp [Nx, hnx]
  rw [← hhd, ← hne]
  exact hch

theorem QAt.head_zero {s : Sys n} {i : Nat} {L : List Nat} (h : QAt s i L)
    (h0 : s.g "qhead" i = 0) : L = [] := by
  unfold QAt at h; rw [h0] at h; exact h.zero

theorem QAt.head_ne_zero {s : Sys n} {i : Nat} {L : List Nat} (h : QAt s i L)
    {τ : Nat} (hm : τ ∈ L) : s.g "qhead" i ≠ 0 := fun h0 => by
  rw [h.head_zero h0] at hm; simp at hm

/-! ## Which pcs of `Whole4` can write `qhead` or `qnext` -/

/-- The 6 enqueue link pcs and the 1 pick pop pc are the only pcs in `Whole4`
that write `qhead` or `qnext` (besides the unlinked `qnext[et] := 0` at `61, 121, 273`). -/
def fifoQuiet (_p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "qhead" && ins.keepsW "qnext"

def fifoMutPcs : List Nat := [28, 61, 65, 69, 121, 125, 129, 188, 231, 273, 277, 281]

theorem tblFifoQuiet : allPcs prog 299 fifoMutPcs.contains fifoQuiet = true := by
  decide +kernel

theorem special_no_fifo : ∀ p ∈ special, p = 28 ∨ p = 231 ∨
    (match prog[p]? with
     | some ins => ins.plain && ins.keepsW "qhead" && ins.keepsW "qnext"
     | none => false) = true := by
  decide +kernel

theorem phi_149_iff : ∀ p, p < 299 → (phi p = 149 ↔ p = 188) := by
  decide +kernel

theorem qhead_qnext_same_Q {s s' : Sys n} {Q Q' : Nat → List Nat}
    (hQ : ∀ i, QAt s i (Q i)) (hQ' : ∀ i, QAt s' i (Q' i))
    (hhd : s'.g "qhead" = s.g "qhead") (hnx : s'.g "qnext" = s.g "qnext") (i : Nat) :
    Q' i = Q i := by
  have h1 : QAt s' i (Q i) := by
    unfold QAt
    have hne : Nx s'.g = Nx s.g := by funext x y; simp [Nx, hnx]
    rw [hhd, hne]; exact hQ i
  exact (hQ' i).unique h1

/-- Any enqueue link pc (`65, 69, 125, 129, 277, 281`) modifies ONLY FIFO `ei`;
the pop pc (`188`) modifies ONLY FIFO `pi`; every other pc leaves all FIFOs unchanged. -/
def enqLinkP (p : Nat) : Prop :=
  p = 65 ∨ p = 69 ∨ p = 125 ∨ p = 129 ∨ p = 277 ∨ p = 281

/-- Helper: if `a` and `s` agree on `qhead` and `qnext`, they have the same `Q`. -/
theorem ref_Q {a : Sys n} (he : rm.absS s = rm.projS a) {Q Qa : Nat → List Nat}
    (hQ : ∀ i, QAt s i (Q i)) (hQa : ∀ i, Chain (Nx a.g) (a.g "qhead" i) (Qa i)) :
    ∀ i, Q i = Qa i := by
  have hhd := word_eq he "qhead" (by decide)
  have hnx := word_eq he "qnext" (by decide)
  intro i
  exact qhead_qnext_same_Q hQa hQ hhd.symm hnx.symm i

/-- **What a step of `Whole4` does to the FIFOs.**
* At `(s.cpu k).pc = 188`: pops the head of `pi` (`Q pi = next :: Q' pi`)
  and leaves every other FIFO unchanged (`i ≠ pi → Q' i = Q i`).
* At an enqueue link (`enqLinkP`): leaves every FIFO `i ≠ ei` unchanged, and
  either leaves `ei` unchanged or appends one thread to its tail.
* At every other pc: every FIFO is unchanged (`Q' i = Q i`). -/
theorem fifo_step (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {Q Q' : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    (k : Fin n) (v : Nat) (hQ' : ∀ i, QAt (step prog s k v) i (Q' i)) (i : Nat) :
    (((s.cpu k).pc = 188 ∧ (s.cpu k).l "pi" = i) → Q i = (s.cpu k).l "next" :: Q' i) ∧
    (¬ ((s.cpu k).pc = 188 ∧ (s.cpu k).l "pi" = i) →
      (Q' i = Q i ∨ (enqLinkP (s.cpu k).pc ∧ (s.cpu k).l "ei" = i ∧ ∃ x, Q' i = Q i ++ [x]))) := by
  by_cases hN' : 299 ≤ (s.cpu k).pc
  · have hst := step_none (s := s) (k := k) (v := v)
      (List.getElem?_eq_none (by rw [prog_length]; omega))
    have heq : Q' i = Q i := qhead_qnext_same_Q hQ hQ' (by rw [hst]) (by rw [hst]) i
    exact ⟨fun hp => by omega, fun _ => Or.inl heq⟩
  have hN : (s.cpu k).pc < 299 := by omega
  by_cases hmut : fifoMutPcs.contains (s.cpu k).pc = false
  · obtain ⟨ins, hi, hq⟩ := allPcs_get tblFifoQuiet hN hmut
    simp only [fifoQuiet, Bool.and_eq_true] at hq
    have hhd : (step prog s k v).g "qhead" = s.g "qhead" := by
      rw [step_plain hi hq.1.1]; exact exec_keepsW hq.1.2 s.g (s.cpu k) v
    have hnx : (step prog s k v).g "qnext" = s.g "qnext" := by
      rw [step_plain hi hq.1.1]; exact exec_keepsW hq.2 s.g (s.cpu k) v
    have heq : Q' i = Q i := qhead_qnext_same_Q hQ hQ' hhd hnx i
    have h188 : (s.cpu k).pc ≠ 188 := by
      intro e; rw [e] at hmut; simp [fifoMutPcs] at hmut
    exact ⟨fun hp => absurd hp.1 h188, fun _ => Or.inl heq⟩
  · -- pc ∈ fifoMutPcs: 28, 231 don't write g; the rest are ordinary (not in special)
    have hmem : (s.cpu k).pc ∈ fifoMutPcs := by
      cases h : fifoMutPcs.contains (s.cpu k).pc with
      | false => exact absurd h hmut
      | true => exact List.contains_iff_mem.1 h
    by_cases hsp : (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 231
    · have hgd : (step prog s k v).g = s.g := by
        rcases hsp with hp | hp
        · step_simp hp prog_eq with [progL]
        · step_simp hp prog_eq with [progL]
      have heq : Q' i = Q i := qhead_qnext_same_Q hQ hQ' (by rw [hgd]) (by rw [hgd]) i
      exact ⟨fun hp => by omega, fun _ => Or.inl heq⟩
    · -- pc ∈ {61, 65, 69, 121, 125, 129, 188, 273, 277, 281}: all ordinary!
      have hnotsp : special.contains (s.cpu k).pc = false := by
        simp only [fifoMutPcs, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
          first | omega | (rw [h]; decide)
      obtain ⟨a, ha, hrel⟩ := refines_all hr (fun _ => 0) (fun _ => by decide)
      obtain ⟨Qa, La, hGa⟩ := Whole3.good_reach hn ha
      have hQa_eq := ref_Q hrel.1 hQ hGa.jq.qs.chain
      obtain ⟨ins, hi, ho⟩ := allPcs_get ordinary_tbl hN hnotsp
      simp only [ordinary, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true, beq_iff_eq] at ho
      obtain ⟨⟨⟨⟨hpl, hsm⟩, -⟩, -⟩, -⟩ := ho
      rcases hsm with hs | hm
      · have hrel' := stutter_rel rm (v := v) hrel.1 hi hs
        have hQa'_eq := ref_Q hrel' hQ' hGa.jq.qs.chain
        have heq : Q' i = Q i := by rw [hQa'_eq i, hQa_eq i]
        have h188 : (s.cpu k).pc ≠ 188 := by
          intro e
          have : stutterOK rm 188 ins = true := e ▸ hs
          rw [e, prog_eq] at hi
          injection hi with hi'; subst hi'
          exact absurd this (by decide)
        exact ⟨fun hp => absurd hp.1 h188, fun _ => Or.inl heq⟩
      · obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
        have hA' : Whole3.prog[(a.cpu k).pc]? = some insA := by rw [rel_pc rm hrel.1 k]; exact hA
        have hrel' := match_rel rm (v := v) hrel.1 hi hm hA' hk
        have ha' : Reach Whole3.prog (init n) (step Whole3.prog a k v) := Reach.next k v ha
        obtain ⟨Qa', L', hGa'⟩ := Whole3.good_reach hn ha'
        have hQa'_eq := ref_Q hrel' hQ' hGa'.jq.qs.chain
        have hfs := Whole3.fifo_step hGa k v hGa'.jq i
        have hpc149 : (a.cpu k).pc = 149 ↔ (s.cpu k).pc = 188 := by
          rw [pc_eq hrel.1 k]; exact phi_149_iff (s.cpu k).pc hN
        have hpi : (a.cpu k).l "pi" = (s.cpu k).l "pi" := local_eq hrel.1 k "pi" (by decide)
        have hnext : (a.cpu k).l "next" = (s.cpu k).l "next" := local_eq hrel.1 k "next" (by decide)
        constructor
        · intro ⟨hp188, hpii⟩
          rw [hQa_eq i, hQa'_eq i, ← hnext]
          exact hfs.1 ⟨hpc149.2 hp188, by rw [hpi]; exact hpii⟩
        · intro hnotpop
          have hnotpopA : ¬ ((a.cpu k).pc = 149 ∧ (a.cpu k).l "pi" = i) := fun ⟨h1, h2⟩ =>
            hnotpop ⟨hpc149.1 h1, by rw [← hpi]; exact h2⟩
          rcases hfs.2 hnotpopA with heq | ⟨x, happ⟩
          · exact Or.inl (by rw [hQa'_eq i, hQa_eq i]; exact heq)
          · -- Only enqLinkP with ei = i can strictly grow Q i!
            by_cases hsame : Q' i = Q i
            · exact Or.inl hsame
            · right
              have hne : Qa' i ≠ Qa i := fun e => hsame (by rw [hQa'_eq i, hQa_eq i, e])
              have hJ := hGa.jq
              have hq := hJ.cpu k
              have huniq : ∀ Q'' : Nat → List Nat,
                  (∀ j, Chain (Nx (step Whole3.prog a k v).g) ((step Whole3.prog a k v).g "qhead" j)
                    (Q'' j)) →
                  Qa' i = Q'' i :=
                fun Q'' hc => Chain.unique (R := Nx (step Whole3.prog a k v).g)
                  (fun _ _ _ h1 h2 => Nx_functional h1 h2) (hGa'.jq.qs.chain i) (hc i)
              have hpcA : (a.cpu k).pc = phi (s.cpu k).pc := pc_eq hrel.1 k
              have heiA : (a.cpu k).l "ei" = (s.cpu k).l "ei" := local_eq hrel.1 k "ei" (by decide)
              have hH_or_T : ((a.cpu k).pc = 51 ∨ (a.cpu k).pc = 100 ∨ (a.cpu k).pc = 226) ∨
                  ((a.cpu k).pc = 55 ∨ (a.cpu k).pc = 104 ∨ (a.cpu k).pc = 230) := by
                by_cases hHT : (a.cpu k).pc = 51 ∨ (a.cpu k).pc = 55 ∨ (a.cpu k).pc = 100 ∨
                    (a.cpu k).pc = 104 ∨ (a.cpu k).pc = 226 ∨ (a.cpu k).pc = 230
                · rcases hHT with h | h | h | h | h | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inl (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inr h))
                · exfalso
                  by_cases hP : (a.cpu k).pc = 149
                  · have hfn := hq.fnd (Or.inr (Or.inr hP))
                    have hg : (step Whole3.prog a k v).g =
                        a.g.set "qhead" ((a.cpu k).l "pi") (a.g "qnext" ((a.cpu k).l "next")) := by
                      rw [← hq.nx hP]
                      step_simp hP Whole3.prog_eq with [Whole3.progL]
                    have hqs := hJ.qs.pop (i := (a.cpu k).l "pi") hfn.2.2.2.2 hfn.1
                    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
                    have hi' : i ≠ (a.cpu k).l "pi" := fun e' => hnotpopA ⟨hP, e'.symm⟩
                    exact hne (by rw [e, upd_ne _ _ _ _ hi'])
                  · obtain ⟨Q'', hJ'', hqr⟩ := Whole3.JQ_step hJ hGa.fq k v
                    unfold Whole3.Qrel at hqr
                    simp only [hHT, hP, ↓reduceIte] at hqr
                    have e := Whole3.JQ.unique hGa'.jq hJ''
                    exact hne (by rw [e, hqr])
              have henq : enqLinkP (s.cpu k).pc := by
                simp only [fifoMutPcs, List.mem_cons, List.not_mem_nil, or_false] at hmem
                unfold enqLinkP
                rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
                · exact absurd (Or.inl h) hsp
                · rw [h] at hpcA; simp [phi] at hpcA; omega
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · rw [h] at hpcA; simp [phi] at hpcA; omega
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · rw [h] at hpcA; simp [phi] at hpcA; omega
                · exact absurd (Or.inr h) hsp
                · rw [h] at hpcA; simp [phi] at hpcA; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              have hei : (s.cpu k).l "ei" = i := by
                rw [← heiA]
                rcases hH_or_T with hH | hT
                · have hfk := hGa.fq k (by unfold Whole3.siteWin; omega)
                  have hg : (step Whole3.prog a k v).g =
                      a.g.set "qhead" ((a.cpu k).l "ei") ((a.cpu k).l "et") := by
                    rcases hH with hp | hp | hp <;> step_simp hp Whole3.prog_eq with [Whole3.progL]
                  have hqs := hJ.qs.headStore (i := (a.cpu k).l "ei") (hq.nx0 (by omega)) hfk.1 hfk.2.1
                  have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
                  exact Classical.byContradiction fun hne' => hne (by rw [e, upd_ne _ _ _ _ (Ne.symm hne')])
                · have hfk := hGa.fq k (by unfold Whole3.siteWin; omega)
                  have hcr := hq.cr_ei (by omega)
                  obtain ⟨L0, hL⟩ := hJ.qs.head_ne (hq.hdN (by omega))
                  obtain ⟨al, hal⟩ := Whole3.getLast?_of_ne_nil (L := Qa ((a.cpu k).l "ei")) (by rw [hL]; simp)
                  have hns : ¬ ∃ c, Whole3.stale (a.cpu c) ((a.cpu k).l "ei") := by
                    rintro ⟨c, hc⟩
                    by_cases hck : c = k
                    · subst hck; unfold Whole3.stale at hc; omega
                    · have hcc := (hJ.cpu c).cr_ei (by unfold Whole3.stale at hc; omega)
                      rw [hc.1] at hcc
                      exact hJ.cr_ne hck hcc hcr rfl
                  have hel : (a.cpu k).l "el" = al := by
                    rw [hq.el (by omega)]; exact hJ.qs.tail _ al hal hns
                  have hg : (step Whole3.prog a k v).g = a.g.set "qnext" al ((a.cpu k).l "et") := by
                    rw [← hel]
                    rcases hT with hp | hp | hp <;> step_simp hp Whole3.prog_eq with [Whole3.progL]
                  have hqs := hJ.qs.tailLink hal (hq.nx0 (by omega)) hfk.1 hfk.2.1
                  have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
                  exact Classical.byContradiction fun hne' => hne (by rw [e, upd_ne _ _ _ _ (Ne.symm hne')])
              exact ⟨henq, hei, x, by rw [hQa'_eq i, hQa_eq i]; exact happ⟩

/-- **A thread leaves a FIFO only by the pick's pop that takes it.** -/
theorem leaves_by_pop (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {Q Q' : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    (k : Fin n) (v : Nat) (hQ' : ∀ i, QAt (step prog s k v) i (Q' i))
    {i τ : Nat} (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (s.cpu k).pc = 188 ∧ (s.cpu k).l "pi" = i ∧ (s.cpu k).l "next" = τ := by
  have hfs := fifo_step hn hr hQ k v hQ' i
  by_cases hp : (s.cpu k).pc = 188 ∧ (s.cpu k).l "pi" = i
  · have hhd := hfs.1 hp
    rw [hhd] at hτ
    rcases List.mem_cons.1 hτ with e | h
    · exact ⟨hp.1, hp.2, e.symm⟩
    · exact absurd h hτ'
  · rcases hfs.2 hp with e | ⟨-, -, x, e⟩
    · exact absurd (e ▸ hτ) hτ'
    · exact absurd (by rw [e]; exact List.mem_append.2 (Or.inl hτ)) hτ'

/-! ## Priority-filtered ahead count (zero lower-priority threads counted) -/

/-- Threads ahead of `τ` in list `L`. -/
def pos (τ : Nat) : List Nat → Nat
  | [] => 0
  | x :: L => if x = τ then 0 else pos τ L + 1

theorem pos_cons {τ x : Nat} {L : List Nat} (h : x ≠ τ) : pos τ (x :: L) = pos τ L + 1 := by
  simp [pos, h]

theorem pos_append {τ : Nat} (x : Nat) : ∀ {L : List Nat}, τ ∈ L → pos τ (L ++ [x]) = pos τ L
  | [], h => by simp at h
  | y :: L, h => by
    by_cases e : y = τ
    · simp [pos, e]
    · have hm : τ ∈ L := (List.mem_cons.1 h).resolve_left (Ne.symm e)
      simp [pos, e, pos_append x hm]

/-- Total threads queued on queue `q` at levels strictly better than `m` (`0 .. m - 1`). -/
def aboveLen (Q : Nat → List Nat) (q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => aboveLen Q q m + (Q (q * 4 + m)).length

theorem aboveLen_eq {Q Q' : Nat → List Nat} {q : Nat} :
    ∀ m, (∀ j, j < m → Q' (q * 4 + j) = Q (q * 4 + j)) → aboveLen Q' q m = aboveLen Q q m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [aboveLen, aboveLen_eq m (fun j hj => h j (by omega)), h m (by omega)]

theorem aboveLen_pop {Q Q' : Nat → List Nat} {q j x : Nat} :
    ∀ m, j < m → Q (q * 4 + j) = x :: Q' (q * 4 + j) →
      (∀ j', j' < m → j' ≠ j → Q' (q * 4 + j') = Q (q * 4 + j')) →
      aboveLen Q' q m + 1 = aboveLen Q q m
  | 0, hj, _, _ => by omega
  | m + 1, hj, hpop, hoth => by
    simp only [aboveLen]
    by_cases e : j = m
    · rw [← e]
      have h1 := aboveLen_eq j (fun j' hj' => hoth j' (by omega) (by omega))
      rw [h1, hpop]; simp; omega
    · have h1 := aboveLen_pop m (by omega) hpop (fun j' hj' hne => hoth j' (by omega) hne)
      rw [hoth m (by omega) (Ne.symm e)]; omega

theorem aboveLen_append {Q Q' : Nat → List Nat} {q j x : Nat} :
    ∀ m, j < m → Q' (q * 4 + j) = Q (q * 4 + j) ++ [x] →
      (∀ j', j' < m → j' ≠ j → Q' (q * 4 + j') = Q (q * 4 + j')) →
      aboveLen Q' q m = aboveLen Q q m + 1
  | 0, hj, _, _ => by omega
  | m + 1, hj, happ, hoth => by
    simp only [aboveLen]
    by_cases e : j = m
    · rw [← e]
      have h1 := aboveLen_eq j (fun j' hj' => hoth j' (by omega) (by omega))
      rw [h1, happ]; simp; omega
    · have h1 := aboveLen_append m (by omega) happ (fun j' hj' hne => hoth j' (by omega) hne)
      rw [hoth m (by omega) (Ne.symm e)]; omega

theorem aboveLen_zero {Q : Nat → List Nat} {q : Nat} :
    ∀ m, (∀ j, j < m → Q (q * 4 + j) = []) → aboveLen Q q m = 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [aboveLen, aboveLen_zero m (fun j hj => h j (by omega)), h m (by omega),
      List.length_nil]

/-- **Priority-filtered count of threads ahead of `τ`** on CPU `d`'s queues:
* threads ahead of `τ` on `(qOf d pin, lvl)` (`pos τ`),
* threads at strictly better levels `< lvl` of `qOf d pin`,
* if `pin = false`, all threads on `d`'s pinned queue `qOf d true` (served first).
No thread at any strictly lower priority (`> lvl`) is counted. -/
def ahead (Q : Nat → List Nat) (d : Fin n) (pin : Bool) (lvl τ : Nat) : Nat :=
  pos τ (Q (qOf d pin * 4 + lvl)) + aboveLen Q (qOf d pin) lvl +
    (if pin then 0 else aboveLen Q (d.val + 8) 4)

/-- The FIFO indices strictly above `(qOf d pin, lvl)` for CPU `d`:
strictly better levels `< lvl` on `qOf d pin`, plus `d`'s pinned queue when `pin = false`.
Never includes level `lvl` itself or any lower priority `> lvl`. -/
def higherIdx (d : Fin n) (pin : Bool) (lvl i : Nat) : Prop :=
  (∃ j, j < lvl ∧ i = qOf d pin * 4 + j) ∨
  (pin = false ∧ ∃ j, j < 4 ∧ i = (d.val + 8) * 4 + j)

instance (d : Fin n) (pin : Bool) (lvl i : Nat) : Decidable (higherIdx d pin lvl i) := by
  unfold higherIdx; infer_instance

/-- Step `(k, v)` from `s` enqueues a thread into a strictly-higher FIFO (`higherIdx`). -/
def isHigherEnq (d : Fin n) (pin : Bool) (lvl : Nat) (s : Sys n) (k : Fin n) : Prop :=
  enqLinkP (s.cpu k).pc ∧ higherIdx d pin lvl ((s.cpu k).l "ei")

instance (d : Fin n) (pin : Bool) (lvl : Nat) (s : Sys n) (k : Fin n) :
    Decidable (isHigherEnq d pin lvl s k) := by
  unfold isHigherEnq enqLinkP; infer_instance

/-- Pace combining the timer tick `sched TS` with a budget `b` on arrivals into
strictly-higher FIFOs (`higherIdx d pin lvl`). Arrivals at level `lvl` and at ALL
lower priorities `> lvl` consume **zero** budget! -/
def schedPrio (TS : Nat) (d : Fin n) (pin : Bool) (lvl : Nat) : Pace n (Clock n × Nat) where
  ok m s k v := (sched TS : Pace n (Clock n)).ok m.1 s k v ∧
    (isHigherEnq d pin lvl s k → 0 < m.2)
  next m s k v m' := (sched TS : Pace n (Clock n)).next m.1 s k v m'.1 ∧
    (if isHigherEnq d pin lvl s k then m'.2 + 1 = m.2 else m'.2 = m.2)

theorem schedPrio_preach {TS : Nat} {d : Fin n} {pin : Bool} {lvl : Nat}
    {m0 m : Clock n × Nat} (hr : PReach prog (schedPrio TS d pin lvl) m0 (init n) m s) :
    PReach prog (sched TS) m0.1 (init n) m.1 s := by
  induction hr with
  | refl => exact .refl
  | next k v _ hok hnx ih => exact ih.next k v hok.1 hnx.1

/-- For `pin = true` and `lvl = 0`, no strictly-higher FIFO exists (`higherIdx` is empty). -/
theorem not_higherIdx_top (d : Fin n) (i : Nat) : ¬ higherIdx d true 0 i := by
  rintro (⟨j, hj, -⟩ | ⟨h, -⟩)
  · omega
  · simp at h

theorem not_higherEnq_top (d : Fin n) (s : Sys n) (k : Fin n) : ¬ isHigherEnq d true 0 s k :=
  fun h => not_higherIdx_top d _ h.2

/-- Every `sched TS` paced trace is automatically a `schedPrio TS d true 0` trace
with arrival budget `0`! -/
theorem paced_top {TS : Nat} {d : Fin n} {m : Clock n} {σ : Trace n}
    (hd : Paced prog (sched TS) m s σ) :
    Paced prog (schedPrio TS d true 0) (m, 0) s σ := by
  induction hd with
  | nil m s => exact .nil (m, 0) s
  | @cons m1 m2 s1 k v τ hok hnx _ ih =>
    have hno := not_higherEnq_top d s1 k
    exact .cons ⟨hok, fun h => absurd h hno⟩ ⟨hnx, by simp [hno]⟩ ih

theorem preach_top {TS : Nat} {d : Fin n} {m0 m : Clock n}
    (hr : PReach prog (sched TS) m0 (init n) m s) :
    PReach prog (schedPrio TS d true 0) (m0, 0) (init n) (m, 0) s := by
  induction hr with
  | refl => exact .refl
  | @next m1 m2 s1 k v _ hok hnx ih =>
    have hno := not_higherEnq_top d s1 k
    exact ih.next k v ⟨hok, fun h => absurd h hno⟩ ⟨hnx, by simp [hno]⟩

/-! ## `popFlag` and the product ranking `FMeas` -/

instance (pin : Bool) (c : Cpu) : Decidable (willClaim pin c) := by
  unfold willClaim; infer_instance

/-- `d` has popped in the queue's round and is on its way to the claim (`189..195`). -/
def popFlag (pin : Bool) (c : Cpu) : Nat :=
  if 189 ≤ c.pc ∧ c.pc ≤ 195 ∧ c.l "next" ≠ 0 ∧ willClaim pin c then 1 else 0

/-- At `d`'s pop (`pc = 188`) in its queue's round (`willClaim pin`), with `τ` queued
at `(qOf d pin, lvl)`: `d` pops either from `(qOf d pin, lvl)` or from a strictly-higher
FIFO (`higherIdx d pin lvl`) — NEVER from any lower priority `> lvl`! -/
theorem prio_pop (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i)) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (_hlvl : lvl < 4) (hpk : PickOK (s.cpu d))
    (hτ : τ ∈ Q (qOf d pin * 4 + lvl))
    (hp : (s.cpu d).pc = 188) (hA : willClaim pin (s.cpu d)) :
    (s.cpu d).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((s.cpu d).l "pi") := by
  have hid := id_reach hr d
  obtain ⟨hnz, hl4, hhd, hemp⟩ := pick_best hn hr d hp
  have hf := (qfacts_reach hn hr).fnd d (Or.inr (Or.inr hp))
  have hpi : (s.cpu d).l "pi" = (s.cpu d).l "q" * 4 + (s.cpu d).l "lvl" := hf.2.2.2.1
  have hq0 := hpk.q0 (by omega)
  have hq1 := hpk.q1 (Or.inl (by omega))
  have hne : s.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := (hQ _).head_ne_zero hτ
  unfold willClaim at hA
  rcases hA with hA | ⟨-, -, -, hA⟩
  · omega
  · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · subst h1
      have hql : (s.cpu d).l "q" = qOf d true := by rw [hq0 (Or.inr h2), hid]; rfl
      have hle : (s.cpu d).l "lvl" ≤ lvl := by
        refine Classical.byContradiction fun hgt => hne ?_
        rw [← hql]; exact hemp lvl (by omega)
      by_cases e : (s.cpu d).l "lvl" = lvl
      · exact Or.inl (by rw [hpi, hql, e])
      · exact Or.inr (Or.inl ⟨(s.cpu d).l "lvl", by omega, by rw [hpi, hql]⟩)
    · subst h1
      rcases h2 with h2 | ⟨h2, -⟩
      · have hql : (s.cpu d).l "q" = d.val + 8 := by rw [hq0 (Or.inr h2), hid]
        exact Or.inr (Or.inr ⟨rfl, (s.cpu d).l "lvl", hl4, by rw [hpi, hql]⟩)
      · have hql : (s.cpu d).l "q" = qOf d false := by rw [hq1 h2, hid]; rfl
        have hle : (s.cpu d).l "lvl" ≤ lvl := by
          refine Classical.byContradiction fun hgt => hne ?_
          rw [← hql]; exact hemp lvl (by omega)
        by_cases e : (s.cpu d).l "lvl" = lvl
        · exact Or.inl (by rw [hpi, hql, e])
        · exact Or.inr (Or.inl ⟨(s.cpu d).l "lvl", by omega, by rw [hpi, hql]⟩)

theorem will_pick {pin : Bool} {c c' : Cpu} (h1 : 168 ≤ c.pc ∧ c.pc ≤ 195)
    (h2 : 168 ≤ c'.pc ∧ c'.pc ≤ 195) (hr : c'.l "rnd" = c.l "rnd") (h : willClaim pin c') :
    willClaim pin c := by
  unfold willClaim at h ⊢
  rcases h with h | ⟨-, -, -, h⟩
  · omega
  · refine Or.inr ⟨by omega, by omega, Or.inl h1, ?_⟩
    rw [hr] at h
    rcases h with ⟨a, b, -⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b, h1.2⟩
    · refine Or.inr ⟨a, ?_⟩
      rcases b with b | ⟨b, -⟩
      · exact Or.inl b
      · exact Or.inr ⟨b, Or.inl h1.2⟩

def chkFlag (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => !(decide (189 ≤ q) && decide (q ≤ 195)))

def flagPcs : List Nat :=
  (List.range 299).filter (fun p => p != 28 && p != 231 && p != 186 && p != 188 &&
    !(decide (189 ≤ p) && decide (p ≤ 194)))

theorem tblFlag : allAt chkFlag flagPcs = true := by decide +kernel

theorem coverFlag : ∀ p, p < 299 →
    p ∈ flagPcs ∨ p = 28 ∨ p = 231 ∨ p = 186 ∨ p = 188 ∨ (189 ≤ p ∧ p ≤ 193) ∨ p = 194 := by
  decide +kernel

/-- A step of `d` sets `popFlag` only at the pop of its queue's round
(`pc = 188`): of one step from any state with its pc in the program
and its saved contexts at the entry. -/
theorem flag_own_of {d : Fin n} (hlt : (s.cpu d).pc < 299) (hsv : SavedAt s) (v : Nat)
    (pin : Bool) (h1 : popFlag pin ((step prog s d v).cpu d) = 1) :
    ((s.cpu d).pc = 188 ∧ willClaim pin (s.cpu d)) ∨ popFlag pin (s.cpu d) = 1 := by
  have hf : 189 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 195 ∧
      ((step prog s d v).cpu d).l "next" ≠ 0 ∧ willClaim pin ((step prog s d v).cpu d) := by
    apply Classical.byContradiction
    intro hno
    simp [popFlag, hno] at h1
  obtain ⟨f1, f2, f3, f4⟩ := hf
  rcases coverFlag _ hlt with hm | hp | hp | hp | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblFlag hm
    simp only [chkFlag, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    omega
  · have : ((step prog s d v).cpu d).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_same]
    omega
  · have : ((step prog s d v).cpu d).pc = 0 ∨ ((step prog s d v).cpu d).pc = 232 := by
      step_simp hp prog_eq with [progL]
      simp only [upd_same, upd_apply]
      split
      · exact Or.inr rfl
      · exact hsv _
    omega
  · exfalso
    by_cases hc : (s.cpu d).l "next" = 0
    · have : ((step prog s d v).cpu d).l "next" = 0 := by
        step_simp hp prog_eq with [progL]; simp [upd_same, hc]
      exact f3 this
    · have : ((step prog s d v).cpu d).pc = 187 := by
        step_simp hp prog_eq with [progL]; simp [upd_same, hc]
      omega
  · have e1 : ((step prog s d v).cpu d).pc = 189 := by
      step_simp hp prog_eq with [progL]; simp [upd_same]
    have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" := by
      step_simp hp prog_eq with [progL]; simp [upd_same]
    exact Or.inl ⟨hp, will_pick (by omega) (by omega) e2 f4⟩
  · have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      have hq : (s.cpu d).pc = 189 ∨ (s.cpu d).pc = 190 ∨ (s.cpu d).pc = 191 ∨
          (s.cpu d).pc = 192 ∨ (s.cpu d).pc = 193 := by omega
      rcases hq with hq | hq | hq | hq | hq
      · step_simp hq prog_eq with [progL]; split <;> simp [upd_same]
      · step_simp hq prog_eq with [progL]; simp [upd_same]
      · step_simp hq prog_eq with [progL]; simp [upd_same]
      · step_simp hq prog_eq with [progL]; simp [upd_same]
      · step_simp hq prog_eq with [progL]; simp [upd_same]
    right
    have hnx : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    have hwc : willClaim pin (s.cpu d) := will_pick (by omega) ⟨by omega, f2⟩ e2.1 f4
    simp [popFlag, hp.1, show (s.cpu d).pc ≤ 195 by omega, hnx, hwc]
  · have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      step_simp hp prog_eq with [progL]; split <;> simp [upd_same]
    right
    have hnx : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    have hwc : willClaim pin (s.cpu d) := will_pick (by omega) ⟨by omega, f2⟩ e2.1 f4
    simp [popFlag, show 189 ≤ (s.cpu d).pc by omega, show (s.cpu d).pc ≤ 195 by omega, hnx, hwc]

/-- A step of `d` sets `popFlag` only at the pop of its queue's round (`pc = 188`). -/
theorem flag_own (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (pin : Bool) (h1 : popFlag pin ((step prog s d v).cpu d) = 1) :
    ((s.cpu d).pc = 188 ∧ willClaim pin (s.cpu d)) ∨ popFlag pin (s.cpu d) = 1 :=
  flag_own_of (pc_lt hn hr d) (saved_reach hr) v pin h1

theorem flag_le (pin : Bool) (c : Cpu) : popFlag pin c ≤ 1 := by
  unfold popFlag; split <;> omega

/-- How `ahead` changes across a step of `Whole4`, while `τ` stays on `(qOf d pin, lvl)`. -/
theorem ahead_step (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {Q Q' : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    (k : Fin n) (v : Nat) (hQ' : ∀ i, QAt (step prog s k v) i (Q' i))
    (d : Fin n) (pin : Bool) (lvl τ : Nat) (hlvl : lvl < 4)
    (hpk : PickOK (s.cpu d)) (hτ : τ ∈ Q (qOf d pin * 4 + lvl))
    (hτ' : τ ∈ Q' (qOf d pin * 4 + lvl)) :
    (k = d ∧ (s.cpu d).pc = 188 ∧ willClaim pin (s.cpu d) →
      ahead Q' d pin lvl τ + 1 = ahead Q d pin lvl τ) ∧
    (¬ isHigherEnq d pin lvl s k → ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ) ∧
    (isHigherEnq d pin lvl s k → ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ + 1) := by
  have hfs := fifo_step hn hr hQ k v hQ'
  -- Helper: any non-pop step that doesn't target higherIdx keeps ahead ≤ ahead
  have hpop_le : (s.cpu k).pc = 188 →
      ((s.cpu k).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((s.cpu k).l "pi") →
        ahead Q' d pin lvl τ + 1 = ahead Q d pin lvl τ) ∧
      ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ := by
    intro hp188
    have hoth : ∀ i, i ≠ (s.cpu k).l "pi" → Q' i = Q i := by
      intro i hne
      rcases (hfs i).2 (fun ⟨_, e⟩ => hne e.symm) with h1 | ⟨henq, -⟩
      · exact h1
      · unfold enqLinkP at henq; omega
    have hpop := (hfs ((s.cpu k).l "pi")).1 ⟨hp188, rfl⟩
    have hdec : (s.cpu k).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((s.cpu k).l "pi") →
        ahead Q' d pin lvl τ + 1 = ahead Q d pin lvl τ := by
      intro htar
      rcases htar with heq | hhi
      · -- popped from (qOf d pin, lvl)
        have hnx : (s.cpu k).l "next" ≠ τ := by
          intro e; subst e
          obtain ⟨a, ha, hrel⟩ := refines hr
          obtain ⟨Qa, L, hGa⟩ := Whole3.good_reach hn ha
          have hQa := ref_Q hrel hQ hGa.jq.qs.chain
          have hnd : (Q (qOf d pin * 4 + lvl)).Nodup := by
            rw [hQa]; exact hGa.jq.qs.nodup _
          rw [← heq, hpop] at hnd
          exact (List.nodup_cons.1 hnd).1 (heq ▸ hτ')
        have h1 : pos τ (Q (qOf d pin * 4 + lvl)) = pos τ (Q' (qOf d pin * 4 + lvl)) + 1 := by
          rw [← heq, hpop, pos_cons hnx]
        have h2 : aboveLen Q' (qOf d pin) lvl = aboveLen Q (qOf d pin) lvl :=
          aboveLen_eq lvl (fun j hj => hoth _ (by omega))
        have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
            (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
          cases pin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact aboveLen_eq 4 (fun j hj => hoth _ (by simp [qOf] at heq; omega))
          · rfl
        unfold ahead; omega
      · rcases hhi with ⟨j, hj, heq⟩ | ⟨hpf, j, hj, heq⟩
        · -- popped from (qOf d pin, j) with j < lvl
          have h1 : Q' (qOf d pin * 4 + lvl) = Q (qOf d pin * 4 + lvl) := hoth _ (by omega)
          have h2 : aboveLen Q' (qOf d pin) lvl + 1 = aboveLen Q (qOf d pin) lvl :=
            aboveLen_pop lvl hj (heq ▸ hpop) (fun j' hj' hne => hoth _ (by omega))
          have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
              (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
            cases pin
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact aboveLen_eq 4 (fun j' hj' => hoth _ (by simp [qOf] at heq; omega))
            · rfl
          unfold ahead; rw [h1]; omega
        · -- popped from (d + 8, j) with pin = false
          subst hpf
          have h1 : Q' (qOf d false * 4 + lvl) = Q (qOf d false * 4 + lvl) :=
            hoth _ (by simp [qOf]; omega)
          have h2 : aboveLen Q' (qOf d false) lvl = aboveLen Q (qOf d false) lvl :=
            aboveLen_eq lvl (fun j' hj' => hoth _ (by simp [qOf]; omega))
          have h3 : aboveLen Q' (d.val + 8) 4 + 1 = aboveLen Q (d.val + 8) 4 :=
            aboveLen_pop 4 hj (heq ▸ hpop) (fun j' hj' hne => hoth _ (by omega))
          unfold ahead; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h1, h2]; omega
    refine ⟨hdec, ?_⟩
    by_cases htar : (s.cpu k).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((s.cpu k).l "pi")
    · have := hdec htar; omega
    · have h1 : Q' (qOf d pin * 4 + lvl) = Q (qOf d pin * 4 + lvl) :=
        hoth _ (fun e => htar (Or.inl e.symm))
      have h2 : aboveLen Q' (qOf d pin) lvl = aboveLen Q (qOf d pin) lvl :=
        aboveLen_eq lvl (fun j hj => hoth _ (fun e => htar (Or.inr (Or.inl ⟨j, hj, e.symm⟩))))
      have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
          (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
        cases pin
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact aboveLen_eq 4 (fun j hj => hoth _ (fun e => htar (Or.inr (Or.inr ⟨rfl, j, hj, e.symm⟩))))
        · rfl
      unfold ahead; rw [h1, h2, h3]; exact Nat.le_refl _
  refine ⟨fun ⟨hkd, hp, hA⟩ => ?_, fun hno => ?_, fun hyes => ?_⟩
  · subst hkd
    exact (hpop_le hp).1 (prio_pop hn hr hQ k pin lvl τ hlvl hpk hτ hp hA)
  · by_cases hp188 : (s.cpu k).pc = 188
    · exact (hpop_le hp188).2
    · have hpos : pos τ (Q' (qOf d pin * 4 + lvl)) = pos τ (Q (qOf d pin * 4 + lvl)) := by
        rcases (hfs (qOf d pin * 4 + lvl)).2 (fun ⟨h1, _⟩ => hp188 h1) with e | ⟨-, -, x, e⟩
        · rw [e]
        · rw [e, pos_append x hτ]
      have h2 : aboveLen Q' (qOf d pin) lvl = aboveLen Q (qOf d pin) lvl :=
        aboveLen_eq lvl (fun j hj => by
          rcases (hfs (qOf d pin * 4 + j)).2 (fun ⟨h1, _⟩ => hp188 h1) with e | ⟨he, hei, -⟩
          · exact e
          · exact absurd ⟨he, Or.inl ⟨j, hj, hei⟩⟩ hno)
      have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
          (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
        cases pin
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact aboveLen_eq 4 (fun j hj => by
            rcases (hfs ((d.val + 8) * 4 + j)).2 (fun ⟨h1, _⟩ => hp188 h1) with e | ⟨he, hei, -⟩
            · exact e
            · exact absurd ⟨he, Or.inr ⟨rfl, j, hj, hei⟩⟩ hno)
        · rfl
      unfold ahead; rw [hpos, h2, h3]; exact Nat.le_refl _
  · -- isHigherEnq: enqLinkP ∧ higherIdx d pin lvl ei
    obtain ⟨henq, hhi⟩ := hyes
    have hp188 : (s.cpu k).pc ≠ 188 := by unfold enqLinkP at henq; omega
    have hoth : ∀ i, i ≠ (s.cpu k).l "ei" → Q' i = Q i := fun i hne => by
      rcases (hfs i).2 (fun ⟨h1, _⟩ => hp188 h1) with e | ⟨-, hei, -⟩
      · exact e
      · exact absurd hei.symm hne
    rcases (hfs ((s.cpu k).l "ei")).2 (fun ⟨h1, _⟩ => hp188 h1) with heq | ⟨-, -, x, happ⟩
    · have hall : ∀ i, Q' i = Q i := fun i => by
        by_cases e : i = (s.cpu k).l "ei"
        · rw [e]; exact heq
        · exact hoth i e
      have h2 : aboveLen Q' (qOf d pin) lvl = aboveLen Q (qOf d pin) lvl :=
        aboveLen_eq lvl (fun j _ => hall _)
      have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
          (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
        cases pin <;> simp [aboveLen_eq 4 (fun j _ => hall _)]
      unfold ahead; rw [hall, h2, h3]; omega
    · rcases hhi with ⟨j, hj, heq⟩ | ⟨hpf, j, hj, heq⟩
      · have h1 : Q' (qOf d pin * 4 + lvl) = Q (qOf d pin * 4 + lvl) := hoth _ (by omega)
        have h2 : aboveLen Q' (qOf d pin) lvl = aboveLen Q (qOf d pin) lvl + 1 :=
          aboveLen_append lvl hj (heq ▸ happ) (fun j' hj' hne => hoth _ (by omega))
        have h3 : (if pin then 0 else aboveLen Q' (d.val + 8) 4) =
            (if pin then 0 else aboveLen Q (d.val + 8) 4) := by
          cases pin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact aboveLen_eq 4 (fun j' hj' => hoth _ (by simp [qOf] at heq; omega))
          · rfl
        unfold ahead; rw [h1, h2, h3]; omega
      · subst hpf
        have h1 : Q' (qOf d false * 4 + lvl) = Q (qOf d false * 4 + lvl) :=
          hoth _ (by simp [qOf]; omega)
        have h2 : aboveLen Q' (qOf d false) lvl = aboveLen Q (qOf d false) lvl :=
          aboveLen_eq lvl (fun j' hj' => hoth _ (by simp [qOf]; omega))
        have h3 : aboveLen Q' (d.val + 8) 4 = aboveLen Q (d.val + 8) 4 + 1 :=
          aboveLen_append 4 hj (heq ▸ happ) (fun j' hj' hne => hoth _ (by omega))
        unfold ahead; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h1, h2, h3]; omega

/-! ## The priority-filtered bound -/

/-- The goal pending: `τ` is queued on `(qOf d pin, lvl)`. -/
def PrioQueued (d : Fin n) (pin : Bool) (lvl τ : Nat) (s : Sys n) : Prop :=
  ∃ Q : Nat → List Nat, (∀ i, QAt s i (Q i)) ∧ τ ∈ Q (qOf d pin * 4 + lvl)

/-- The goal pending since the pick is limited by level (Linear
PEB-726): `τ` is queued on `(qOf d pin, lvl)` AND the thread CPU `d`
runs yields to level `lvl` (scheduler/whole4_limit.lean, `Yields`):
it is `d`'s idle thread, or `lvl` is its own level, by its base and
its lending counts as they stand, or a better one. While `d` runs a
thread strictly better than `lvl` that stays runnable, `τ` is not
served and no bound is claimed: that is strict priority. -/
def PrioDue (d : Fin n) (pin : Bool) (lvl τ : Nat) (s : Sys n) : Prop :=
  PrioQueued d pin lvl τ s ∧ Yields s d lvl

/-- The symbolic priority-filtered liveness bound: `R` threads at priority `≤ lvl`
ahead of `τ`, `A` arrivals into strictly higher priorities, and timer tick `TS`.
Contains **zero** dependence on any thread strictly below `lvl`. -/
def PRIO_MAX (n TS R A : Nat) : Nat := (R + A + 2) * (LIVE_MAX n TS + 1)

/-- The product ranking: `(ahead + budget + popFlag) * (LIVE_MAX n TS + 1) + LMeas`. -/
def PMeas (TS : Nat) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (m : Clock n × Nat) (s : Sys n) (r : Nat) : Prop :=
  ∃ Q r0, (∀ i, QAt s i (Q i)) ∧ LMeas TS d pin m.1 s r0 ∧ r0 ≤ LIVE_MAX n TS ∧
    r = (ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) + r0

theorem prio_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n × Nat)
    (d : Fin n) (pin : Bool) (lvl τ : Nat) (hlvl : lvl < 4) :
    PRanked prog (schedPrio TS d pin lvl) m0 (init n)
      (PrioDue d pin lvl τ) (Aw d) (PMeas TS d pin lvl τ) where
  pos := fun hr _ ⟨_, r0, _, hm, _, e⟩ => by
    have := lmeas_pos hn hr.reach hm; omega
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    obtain ⟨Q, r0, hQ, hlm, hle, e⟩ := hm
    obtain ⟨⟨Q1, hQ1, hτ1⟩, hy⟩ := hP
    obtain ⟨⟨Q', hQ', hτ'⟩, -⟩ := hP'
    have hQQ1 : ∀ i, Q i = Q1 i := fun i => (hQ i).unique (hQ1 i)
    have hτ : τ ∈ Q (qOf d pin * 4 + lvl) := by rw [hQQ1]; exact hτ1
    have hB : DueL d (qOf d pin) s :=
      Due.dueL hn hr.reach ⟨lvl, hlvl, (hQ _).head_ne_zero hτ, hy⟩
    have hrS := schedPrio_preach hr
    have hrS' : PReach prog (sched TS) m0.1 (init n) m'.1 (step prog s k v) :=
      hrS.next k v hok.1 hnx.1
    have hpk := pick_reach hn hrS d
    have hstepA := ahead_step hn hr.reach hQ k v hQ' d pin lvl τ hlvl hpk hτ hτ'
    have hbud : ahead Q' d pin lvl τ + m'.2 ≤ ahead Q d pin lvl τ + m.2 ∧
        (k = d ∧ (s.cpu d).pc = 188 ∧ willClaim pin (s.cpu d) →
          ahead Q' d pin lvl τ + m'.2 + 1 = ahead Q d pin lvl τ + m.2) := by
      have hn2 := hnx.2
      by_cases hhe : isHigherEnq d pin lvl s k
      · simp only [hhe, ↓reduceIte] at hn2
        have h1 := hstepA.2.2 hhe
        have hno188 : (s.cpu k).pc ≠ 188 := by have := hhe.1; unfold enqLinkP at this; omega
        exact ⟨by omega, fun ⟨hkd, hp, _⟩ => absurd (hkd ▸ hp) hno188⟩
      · simp only [hhe, ↓reduceIte] at hn2
        have h1 := hstepA.2.1 hhe
        exact ⟨by omega, fun hpop => by have := hstepA.1 hpop; omega⟩
    rcases lmeas_step hn hrS k v hok.1 hnx.1 hB hlm with ⟨hkd, h195, hA, hc⟩ | ⟨r1, hlm1, hr1, hrlt⟩
    · -- `d` claimed at pc 195: popFlag drops 1 -> 0, LMeas resets ≤ LIVE_MAX
      subst k
      have hf1 : popFlag pin (s.cpu d) = 1 := by
        have hnz : (s.cpu d).l "next" ≠ 0 := by
          obtain ⟨-, hnz⟩ := hc
          have : ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
            step_simp h195 prog_eq with [progL]; simp [upd_same]
          rwa [← this]
        simp [popFlag, h195, hnz, hA]
      have hf0 : popFlag pin ((step prog s d v).cpu d) = 0 := by
        have hpc : ((step prog s d v).cpu d).pc = 196 := hc.1
        simp [popFlag, hpc]
      obtain ⟨r1, hlm1, hle1, -⟩ := lmeas_reach hn d pin hrS'
      have hpos := lmeas_pos hn hr.reach hlm
      refine ⟨(ahead Q' d pin lvl τ + m'.2 + popFlag pin ((step prog s d v).cpu d)) *
          (LIVE_MAX n TS + 1) + r1,
        ⟨Q', r1, hQ', hlm1, hle1, rfl⟩, ?_, fun _ => ?_⟩
      · have := hbud.1
        rw [hf1] at e
        rw [hf0]
        have hmul : (ahead Q' d pin lvl τ + m'.2 + 0) * (LIVE_MAX n TS + 1) + (LIVE_MAX n TS + 1) ≤
            (ahead Q d pin lvl τ + m.2 + 1) * (LIVE_MAX n TS + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      · have := hbud.1
        rw [hf1] at e
        rw [hf0]
        have hmul : (ahead Q' d pin lvl τ + m'.2 + 0) * (LIVE_MAX n TS + 1) + (LIVE_MAX n TS + 1) ≤
            (ahead Q d pin lvl τ + m.2 + 1) * (LIVE_MAX n TS + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    · -- Any other step: `ahead + budget + popFlag` never rises, and `LMeas` drops on `Aw d`
      have hsum : ahead Q' d pin lvl τ + m'.2 + popFlag pin ((step prog s k v).cpu d) ≤
          ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d) := by
        by_cases hkd : k = d
        · subst k
          by_cases hf1 : popFlag pin ((step prog s d v).cpu d) = 1
          · rcases flag_own hn hr.reach d v pin hf1 with ⟨hp, hA⟩ | hf0
            · have := hbud.2 ⟨rfl, hp, hA⟩
              have := flag_le pin (s.cpu d); omega
            · have := hbud.1; omega
          · have hf0 : popFlag pin ((step prog s d v).cpu d) = 0 := by
              have := flag_le pin ((step prog s d v).cpu d); omega
            have := hbud.1; omega
        · rw [step_cpu_other prog s k d v (Ne.symm hkd)]
          have := hbud.1; omega
      have hmul := Nat.mul_le_mul_right (LIVE_MAX n TS + 1) hsum
      refine ⟨(ahead Q' d pin lvl τ + m'.2 + popFlag pin ((step prog s k v).cpu d)) *
          (LIVE_MAX n TS + 1) + r1,
        ⟨Q', r1, hQ', hlm1, by omega, rfl⟩, by omega, fun ha => by have := hrlt ha; omega⟩

/-! ## The headline theorems -/

/-- **Priority-filtered liveness on `Whole4` (`prio_bounded`).**
From any paced state where `τ` is queued on `(qOf d pin, lvl)` (`lvl < 4`) with
`ahead Q d pin lvl τ = R`, along any timer-tick schedule (`sched TS`) with at
most `A` arrivals into strictly higher priorities (`higherIdx d pin lvl`) — and
**unrestricted** arrivals/activity at level `lvl` and all lower priorities `> lvl` —
while `τ` remains queued, the CPUs `d` waits on take at most
`PRIO_MAX n TS R A = (R + A + 2) * (LIVE_MAX n TS + 1)` steps. -/
theorem prio_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) {TS A : Nat} {m0 m : Clock n}
    (hr : PReach prog (schedPrio TS d pin lvl) (m0, A) (init n) (m, A) s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    {σ : Trace n} {c : Nat} (hd : Paced prog (schedPrio TS d pin lvl) (m, A) s σ)
    (ha : Awaited prog (PrioDue d pin lvl τ) (Aw d) s σ c) :
    c ≤ PRIO_MAX n TS (ahead Q d pin lvl τ) A := by
  obtain ⟨r0, hlm, hle, -⟩ := lmeas_reach hn d pin (schedPrio_preach hr)
  have hpm : PMeas TS d pin lvl τ (m, A) s
      ((ahead Q d pin lvl τ + A + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) + r0) :=
    ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hb := (prio_ranked hn TS (m0, A) d pin lvl τ hlvl).bound hr hpm hd ha
  have hfl := flag_le pin (s.cpu d)
  have hmul : (ahead Q d pin lvl τ + A + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) +
      (LIVE_MAX n TS + 1) ≤ (ahead Q d pin lvl τ + A + 2) * (LIVE_MAX n TS + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold PRIO_MAX; omega

/-- **Unconditional top-priority bound (`pin = true`, `lvl = 0`).**
No strictly higher priority exists (`A = 0` for every `sched TS` schedule):
any thread queued at priority `0` on `d`'s pinned queue with `p` peers ahead of
it is popped within `(p + 2) * (LIVE_MAX n TS + 1)` awaited steps, regardless of
arbitrary activity at priorities `1, 2, 3`. -/
theorem prio_bounded_top (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (τ : Nat)
    {TS : Nat} {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (PrioDue d true 0 τ) (Aw d) s σ c) :
    c ≤ (pos τ (Q ((d.val + 8) * 4)) + 2) * (LIVE_MAX n TS + 1) := by
  have hb := prio_bounded hn d true 0 τ (by omega) (preach_top hr) hQ (paced_top hd) ha
  unfold PRIO_MAX ahead aboveLen qOf at hb
  simpa using hb

/-- **Starvation freedom among peers on `Whole4`** (PEB-1130 `L3b` corollary):
when no higher priority level has threads (`Peers`), `ahead = pos τ` and `A = 0`
gives `(pos τ + 2) * (LIVE_MAX n TS + 1)`. -/
def Peers (d : Fin n) (pin : Bool) (lvl : Nat) (s : Sys n) : Prop :=
  (∀ j, j < lvl → s.g "qhead" (qOf d pin * 4 + j) = 0) ∧
  (pin = false → ∀ j, j < 4 → s.g "qhead" ((d.val + 8) * 4 + j) = 0)

def Queued (d : Fin n) (pin : Bool) (lvl τ : Nat) (s : Sys n) : Prop :=
  PrioQueued d pin lvl τ s ∧ Peers d pin lvl s

theorem ahead_of_peers {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    {d : Fin n} {pin : Bool} {lvl τ : Nat} (hP : Peers d pin lvl s) :
    ahead Q d pin lvl τ = pos τ (Q (qOf d pin * 4 + lvl)) := by
  have h1 : aboveLen Q (qOf d pin) lvl = 0 :=
    aboveLen_zero lvl (fun j hj => (hQ _).head_zero (hP.1 j hj))
  have h2 : (if pin then 0 else aboveLen Q (d.val + 8) 4) = 0 := by
    cases pin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact aboveLen_zero 4 (fun j hj => (hQ _).head_zero (hP.2 rfl j hj))
    · rfl
  unfold ahead; omega

/-- **Under a fair scheduler (`prio_fair`).** If every CPU moves in every `F`
steps, then within `F * PRIO_MAX n TS R A` steps of all CPUs, `τ` leaves its
FIFO (popped by a pick about to claim it `RUNNING`). -/
theorem prio_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) {TS A F : Nat} {m0 m : Clock n}
    (hr : PReach prog (schedPrio TS d pin lvl) (m0, A) (init n) (m, A) s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i)) (hτ : τ ∈ Q (qOf d pin * 4 + lvl))
    (hy : Yields s d lvl)
    {σ : Trace n} (hd : Paced prog (schedPrio TS d pin lvl) (m, A) s σ)
    (hF : Fair F σ) (hlen : F * PRIO_MAX n TS (ahead Q d pin lvl τ) A ≤ σ.length) :
    ∃ ρ₁ ρ₂, σ = ρ₁ ++ ρ₂ ∧ ¬ PrioDue d pin lvl τ (runTrace prog s ρ₁) := by
  obtain ⟨r0, hlm, hle, -⟩ := lmeas_reach hn d pin (schedPrio_preach hr)
  let r := (ahead Q d pin lvl τ + A + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) + r0
  have hpm : PMeas TS d pin lvl τ (m, A) s r := ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hrle : r ≤ PRIO_MAX n TS (ahead Q d pin lvl τ) A := by
    have hfl := flag_le pin (s.cpu d)
    have hmul : (ahead Q d pin lvl τ + A + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) +
        (LIVE_MAX n TS + 1) ≤ (ahead Q d pin lvl τ + A + 2) * (LIVE_MAX n TS + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold PRIO_MAX r; omega
  exact (prio_ranked hn TS (m0, A) d pin lvl τ hlvl).fair_exit (waits_of hn d _) r (m, A) s σ
    hr ⟨⟨Q, hQ, hτ⟩, hy⟩ hpm hd hF (Nat.le_trans (Nat.mul_le_mul_left F hrle) hlen)

/-- info: 'Scheduler.Whole4.fifo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_step

/-- info: 'Scheduler.Whole4.leaves_by_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by_pop

/-- info: 'Scheduler.Whole4.prio_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prio_bounded

/-- info: 'Scheduler.Whole4.prio_bounded_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prio_bounded_top

/-- info: 'Scheduler.Whole4.prio_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prio_fair

end Scheduler.Whole4
