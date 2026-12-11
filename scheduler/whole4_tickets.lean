-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_bound

/-! # Ticket ownership with the under-lock enqueue

Project the lock words and each CPU's queue, ticket and owner observation
onto Whole3's lock invariant. Its three arrival phases represent a ticket
held, an observed owner, and a critical section. No queue links or program
counters outside the lock protocol need to agree between the two loops.

A CPU whose ticket is already served can count the poll and enqueue as
one continuous tenure. A competitor can release other queues while this
CPU is paused.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
namespace Scheduler.Whole4
open Model
variable {n : Nat}
private def phase (p : Nat) : Nat :=
  if (47 ≤ p && p ≤ 73) || (107 ≤ p && p ≤ 133) ||
      (175 ≤ p && p ≤ 197) || (259 ≤ p && p ≤ 285) then 46
  else if [43, 46, 103, 106, 171, 174, 255, 258].contains p then 42
  else if (42 ≤ p && p ≤ 46) || (102 ≤ p && p ≤ 106) ||
      (170 ≤ p && p ≤ 174) || (254 ≤ p && p ≤ 258) then 41
  else 0

private def pick (p : Nat) : Bool := 169 ≤ p && p ≤ 197
private def loc (p : Nat) (eq pk : String) := if pick p then pk else eq
private def view (c : Cpu) : Cpu :=
  { pc := phase c.pc, id := 0, l := fun x =>
      if x = "eq" then c.l (loc c.pc "eq" "q")
      else if x = "ek" then c.l (loc c.pc "ek" "pk")
      else c.l (loc c.pc "es" "ps") }
abbrev TicketsSafe (s : Sys n) : Prop := Whole3.LockInv (mapCpu view s)
private def savedOutside (s : Sys n) : Prop := ∀ t, phase (s.ctx t).pc = 0

private def frame (p : Nat) (i : Instr) : Bool :=
  i.plain && i.keepsW "lk_owner" && i.keepsW "lk_next" &&
    ((i.succs p).all (fun p' => phase p' == 0) ||
     ((i.succs p).all (fun p' => phase p' == phase p && pick p' == pick p) &&
      i.def? != some (loc p "eq" "q") && i.def? != some (loc p "ek" "pk") &&
      i.def? != some (loc p "es" "ps")))

private def special : List Nat :=
  [28, 231, 41, 42, 43, 45, 46, 73, 101, 102, 103, 105, 106, 133,
   169, 170, 171, 173, 174, 197, 253, 254, 255, 257, 258, 285]

private theorem frameChecked : allPcs prog 299 special.contains frame = true := by decide +kernel

private theorem viewStep (s : Sys n) (k : Fin n) (v : Nat) :
    mapCpu view (step prog s k v) =
    { g := (step prog s k v).g, ctx := (step prog s k v).ctx,
      cpu := upd (mapCpu view s).cpu k (view ((step prog s k v).cpu k)) } := by
  refine Sys.ext' rfl ?_ rfl
  funext j
  by_cases h : j = k
  · subst j; simp [mapCpu]
  · simp [mapCpu, upd_ne _ _ _ _ h, step_cpu_other prog s k j v h]

private theorem localInv {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s)
    (own : ∀ q, (step prog s k v).g "lk_owner" q = s.g "lk_owner" q)
    (nxt : ∀ q, (step prog s k v).g "lk_next" q = s.g "lk_next" q)
    (hl : let c := view ((step prog s k v).cpu k)
          Whole3.LockCpu (s.g "lk_owner" (Whole3.lq c)) (s.g "lk_next" (Whole3.lq c)) c)
    (keep : let c := view ((step prog s k v).cpu k)
            let b := view (s.cpu k)
            Whole3.holding c → Whole3.holding b ∧ Whole3.ltk c = Whole3.ltk b ∧ Whole3.lq c = Whole3.lq b) :
    TicketsSafe (step prog s k v) := by
  unfold TicketsSafe
  rw [viewStep]
  exact safe.local k _ _ _ own nxt hl keep

private theorem frameStep {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s) {i : Instr}
    (hi : prog[(s.cpu k).pc]? = some i) (hf : frame (s.cpu k).pc i = true) :
    TicketsSafe (step prog s k v) := by
  simp only [frame, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hf
  obtain ⟨⟨⟨pl, ho⟩, hn⟩, splitPC⟩ := hf
  have hw (name : String) (h : i.keepsW name = true) : ∀ q, (step prog s k v).g name q = s.g name q :=
    fun q => step_keepsW (fun j hj => by have same := hi.symm.trans hj; cases same; exact h) q
  apply localInv k v safe (hw _ ho) (hw _ hn)
  all_goals
    have pc := step_pc_succs (v := v) hi pl
    rcases splitPC with outside | ⟨⟨⟨same, hq⟩, ht⟩, hs⟩
    · have out := outside _ pc
      simp [view, out, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit]
    · obtain ⟨ph, side⟩ := same _ pc
      have keepLocal (x : String) (h : i.def? ≠ some x) :
          ((step prog s k v).cpu k).l x = (s.cpu k).l x := by
        rw [step_cpu hi pl]; exact Wait.exec_keeps _ _ _ h
      have eqv : view ((step prog s k v).cpu k) = view (s.cpu k) := by
        unfold view; congr 1
        funext x
        simp only [loc, side]
        simp only [loc] at hq ht hs
        split <;> first | exact keepLocal _ hq | (split <;> first | exact keepLocal _ ht | exact keepLocal _ hs)
      rw [eqv]
      first | exact safe.2.1 k | exact fun hh => ⟨hh, rfl, rfl⟩


private def saves (p : Nat) : Instr → Bool
  | .switch _ _ => phase (p + 1) == 0
  | .ctxinit _ pc => phase pc == 0
  | _ => true

private theorem savesChecked : allPcs prog 299 (fun _ => false) saves = true := by decide +kernel
private theorem size_is : prog.length = 299 := by decide

private theorem saved_step {s : Sys n} (h : savedOutside s) (k : Fin n) (v : Nat) :
    savedOutside (step prog s k v) := by
  by_cases bound : (s.cpu k).pc < 299
  · obtain ⟨i, hi, check⟩ := allPcs_get savesChecked bound rfl
    by_cases pl : i.plain = true
    · intro t; rw [step_ctx_plain hi pl]; exact h t
    · cases i with
      | switch a b =>
        simp only [saves, beq_iff_eq] at check
        intro t; simp only [step, hi, upd_apply]
        split <;> first | exact check | exact h t
      | ctxinit a pc =>
        simp only [saves, beq_iff_eq] at check
        intro t; simp only [step, hi, upd_apply]
        split <;> first | exact check | exact h t
      | _ => exact absurd rfl pl
  · have endPC : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
    rwa [step_none endPC]

private theorem saved_reach {s : Sys n} (hr : Reach prog (init n) s) : savedOutside s :=
  Reach.inv (P := savedOutside) (fun _ => rfl) (fun _ k v h => saved_step h k v) hr


private theorem take_step {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s)
    (takes : (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 101 ∨
      (s.cpu k).pc = 169 ∨ (s.cpu k).pc = 253) : TicketsSafe (step prog s k v) := by
  unfold TicketsSafe; rw [viewStep]
  rcases takes with hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq with [progL]
    apply safe.take
    all_goals simp [mapCpu, view, Whole3.lq, Whole3.ltk, Whole3.freshSv, Whole3.inCrit,
      loc, phase, pick, hp, upd_apply]

private theorem release_step {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s)
    (serves : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 133 ∨
      (s.cpu k).pc = 197 ∨ (s.cpu k).pc = 285) : TicketsSafe (step prog s k v) := by
  unfold TicketsSafe; rw [viewStep]
  rcases serves with hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq with [progL]
    apply safe.serve
    all_goals simp [mapCpu, view, Whole3.lq, Whole3.inCrit, Whole3.holding,
      loc, phase, pick, hp, upd_apply]


private theorem polling_step {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s)
    (polls : (s.cpu k).pc ∈ [42,43,45,46,102,103,105,106,170,171,173,174,254,255,257,258]) :
    TicketsSafe (step prog s k v) := by
  have prev := safe.2.1 k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at polls
  rcases polls with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    apply localInv k v safe
    · intro q; step_simp hp prog_eq with [progL]
    · intro q; step_simp hp prog_eq with [progL]
    all_goals
      step_simp hp prog_eq with [progL]
      first
      | (guard_hyp hp : (s.cpu k).pc = 171; by_cases hit : (s.cpu k).l "ps" = (s.cpu k).l "pk")
      | (first | guard_hyp hp : (s.cpu k).pc = 43 | guard_hyp hp : (s.cpu k).pc = 103 |
           guard_hyp hp : (s.cpu k).pc = 255
         by_cases hit : (s.cpu k).l "es" = (s.cpu k).l "ek")
      | skip
      all_goals
        simp [mapCpu, view, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit,
          Whole3.lq, Whole3.ltk, Whole3.lsv, loc, phase, pick, hp, upd_apply, *] at prev ⊢
        all_goals omega

private theorem context_step {s : Sys n} (k : Fin n) (v : Nat) (safe : TicketsSafe s)
    (saved : savedOutside s) (pc : (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 231) :
    TicketsSafe (step prog s k v) := by
  have outside : phase ((step prog s k v).cpu k).pc = 0 := by
    rcases pc with hp | hp
    · step_simp hp prog_eq with [progL]
      simp [phase, upd_same]
    · step_simp hp prog_eq with [progL]
      simp only [upd_same, upd_apply]
      split <;> first | rfl | exact saved _
  apply localInv k v safe
  · rcases pc with hp | hp <;> intro q <;> step_simp hp prog_eq with [progL]
  · rcases pc with hp | hp <;> intro q <;> step_simp hp prog_eq with [progL]
  all_goals simp [view, outside, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit]


private theorem special_cases : ∀ p ∈ special,
    (p = 28 ∨ p = 231) ∨ (p = 41 ∨ p = 101 ∨ p = 169 ∨ p = 253) ∨
    (p = 73 ∨ p = 133 ∨ p = 197 ∨ p = 285) ∨
    p ∈ [42,43,45,46,102,103,105,106,170,171,173,174,254,255,257,258] := by decide

/-! ## The step form

One step of a CPU keeps the lock's invariant, of ANY state that has
it and whose saved contexts are outside the lock code: not only of
the states this program reaches by itself. scheduler/whole4_lt.lean
uses it of the loop with lenders beside it (Linear PEB-1171), a
lender standing in the system as one more party at the locks. -/

/-- No saved context is inside the lock code. -/
def SavedOut (s : Sys n) : Prop := savedOutside s

theorem savedOut_init (n : Nat) : SavedOut (init n) := fun _ => rfl

theorem savedOut_step {s : Sys n} (h : SavedOut s) (k : Fin n) (v : Nat) :
    SavedOut (step prog s k v) := saved_step h k v

/-- It is a fact of the saved contexts alone. -/
theorem SavedOut.of_ctx {n' : Nat} {s : Sys n} {s' : Sys n'} (h : SavedOut s)
    (e : s'.ctx = s.ctx) : SavedOut s' := fun t => by
  show phase (s'.ctx t).pc = 0; rw [e]; exact h t

/-- **A step of a CPU keeps the lock's invariant.** -/
theorem tickets_step {s : Sys n} (safe : TicketsSafe s) (saved : SavedOut s) (k : Fin n)
    (v : Nat) : TicketsSafe (step prog s k v) := by
  by_cases hb : (s.cpu k).pc < 299
  · by_cases hs : (s.cpu k).pc ∈ special
    · rcases special_cases _ hs with c | t | r | p
      · exact context_step k v safe saved c
      · exact take_step k v safe t
      · exact release_step k v safe r
      · exact polling_step k v safe p
    · obtain ⟨ins, hi, hf⟩ := allPcs_get frameChecked hb (by simpa using hs)
      exact frameStep k v safe hi hf
  · have endPC : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
    rwa [step_none endPC]

/-- The lock's view of a CPU, by its public name: its phase at the
lock (Whole3's pcs 41, a ticket held; 42, the owner word just read;
46, the section; 0, none of them) and its queue, ticket and reading
under Whole3's names. -/
def lockView (c : Cpu) : Cpu := view c

theorem ticketsSafe_iff (s : Sys n) : TicketsSafe s ↔ Whole3.LockInv (mapCpu lockView s) :=
  Iff.rfl

/-- The view at four pcs, one of each phase, of the enqueue's first
site: what a party that is not a CPU of the loop is given to stand
at (whole4_lt.lean). -/
theorem lockView_at {c : Cpu} {p ph : Nat}
    (h : (p = 47 ∧ ph = 46) ∨ (p = 43 ∧ ph = 42) ∨ (p = 42 ∧ ph = 41) ∨ (p = 0 ∧ ph = 0))
    (hp : c.pc = p) :
    lockView c = { pc := ph, id := 0, l := fun x =>
      if x = "eq" then c.l "eq" else if x = "ek" then c.l "ek" else c.l "es" } := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [lockView, view, phase, loc, pick, hp]

theorem tickets_safe {s : Sys n} (hr : Reach prog (init n) s) : TicketsSafe s := by
  induction hr with
  | refl =>
    refine ⟨fun _ => Nat.le_refl _, fun _ => ?_, fun _ _ _ hh => ?_⟩
    · simp [mapCpu, view, init, phase, Whole3.LockCpu, Whole3.holding, Whole3.inCrit, Whole3.freshSv]
    · simp [mapCpu, view, init, phase, Whole3.holding] at hh
  | @next s k v hr ih => exact tickets_step ih (saved_reach hr) k v

private def releases (p : Nat) := [73, 133, 197, 285].contains p

private theorem no_release_checked :
    allPcs prog 299 releases (fun _ i => i.keepsW "lk_owner") = true := by decide +kernel

private theorem peer_release {s : Sys n} {k j : Fin n} (v : Nat) (hj : j ≠ k)
    (safe : TicketsSafe s) (held : Whole3.holding (view (s.cpu k)))
    (served : Whole3.ltk (view (s.cpu k)) = s.g "lk_owner" (Whole3.lq (view (s.cpu k)))) :
    (step prog s j v).g "lk_owner" (Whole3.lq (view (s.cpu k))) =
      s.g "lk_owner" (Whole3.lq (view (s.cpu k))) := by
  by_cases rel : releases (s.cpu j).pc = true
  · have hp : (s.cpu j).pc = 73 ∨ (s.cpu j).pc = 133 ∨ (s.cpu j).pc = 197 ∨ (s.cpu j).pc = 285 := by
      simpa [releases] using rel
    have crit : Whole3.inCrit (view (s.cpu j)) := by
      rcases hp with hp | hp | hp | hp <;> simp [Whole3.inCrit, view, phase, hp]
    have ht := (safe.2.1 j).2.2 crit
    change Whole3.ltk (view (s.cpu j)) = s.g "lk_owner" (Whole3.lq (view (s.cpu j))) at ht
    have diff : Whole3.lq (view (s.cpu k)) ≠ Whole3.lq (view (s.cpu j)) := by
      intro eq
      exact safe.2.2 k j hj.symm held (Whole3.holding_of_inCrit crit) eq
        (served.trans ((congrArg (s.g "lk_owner") eq).trans ht.symm))
    rcases hp with hp | hp | hp | hp
    all_goals
      step_simp hp prog_eq with [progL]
      first
      | (guard_hyp hp : (s.cpu j).pc = 197
         have eqj : Whole3.lq (view (s.cpu j)) = (s.cpu j).l "q" := by
           simp [Whole3.lq, view, hp, phase, pick, loc]
         rw [eqj] at diff
         simp [Store.set_def, diff])
      | (have eqj : Whole3.lq (view (s.cpu j)) = (s.cpu j).l "eq" := by
           simp [Whole3.lq, view, hp, phase, pick, loc]
         rw [eqj] at diff
         simp [Store.set_def, diff])
  · apply step_keepsW
    intro ins hi
    have hb : (s.cpu j).pc < 299 := by
      by_cases h : (s.cpu j).pc < 299
      · exact h
      · have endPC : prog[(s.cpu j).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
        rw [endPC] at hi; contradiction
    obtain ⟨_, h, hf⟩ := allPcs_get no_release_checked hb (Bool.eq_false_iff.mpr rel)
    cases hi.symm.trans h
    exact hf


private theorem enqueue_view_table (site : EnqueueSite) : ∀ d : Fin 32,
    let p := site.poll + d.val
    ([41,42,46].contains (phase p) && !pick p) = true := by
  cases site <;> decide +kernel

private theorem view_enqueue (site : EnqueueSite) {c : Cpu} (h : enqueueTenure site c) :
    Whole3.holding (view c) ∧ Whole3.ltk (view c) = c.l "ek" ∧ Whole3.lq (view c) = c.l "eq" := by
  obtain ⟨lo, hi⟩ := h
  have d : c.pc - site.poll < 32 := by omega
  have valid := enqueue_view_table site ⟨_, d⟩
  simp only [Nat.add_sub_of_le lo, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at valid
  obtain ⟨ph, side⟩ := valid
  rcases ph with ph | ph | ph <;>
    simp [view, loc, ph, side, Whole3.holding, Whole3.ltk, Whole3.lq]

private def keepsTicket (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lk_owner" && ins.def? != some "ek" && ins.def? != some "eq"

private theorem tenure_table (site : EnqueueSite) : ∀ d : Fin 31,
    (prog[site.poll + d.val]?).any keepsTicket = true := by cases site <;> decide +kernel

/-- From the first poll to release, a ticket that is being served
stays served as long as the CPU remains in the tenure. Includes steps
by a competitor releasing a different queue and context switches. -/
theorem enqueue_stays_served {s : Sys n} (site : EnqueueSite) (k j : Fin n) (v : Nat)
    (hr : Reach prog (init n) s) (win : enqueueTenure site (s.cpu k))
    (served : (s.cpu k).l "ek" = s.g "lk_owner" ((s.cpu k).l "eq"))
    (after : enqueueTenure site ((step prog s j v).cpu k)) :
    ((step prog s j v).cpu k).l "ek" = (step prog s j v).g "lk_owner" (((step prog s j v).cpu k).l "eq") := by
  by_cases different : k ≠ j
  · rw [step_cpu_other prog s j k v different]
    obtain ⟨held, ticket, queue⟩ := view_enqueue site win
    have stable := peer_release v different.symm (tickets_safe hr) held (by rwa [ticket, queue])
    rw [queue] at stable; exact served.trans stable.symm
  · have equal : k = j := Classical.byContradiction different
    subst j
    obtain ⟨lo, hi⟩ := win
    by_cases atRelease : (s.cpu k).pc = site.poll + 31
    · cases site <;> simp only [EnqueueSite.poll] at atRelease after
      all_goals
        revert after
        step_simp atRelease prog_eq with [progL]
        simp [enqueueTenure, EnqueueSite.poll]
    · have d : (s.cpu k).pc - site.poll < 31 := by omega
      have checked := tenure_table site ⟨_, d⟩
      simp only [Nat.add_sub_of_le lo] at checked
      cases hi : prog[(s.cpu k).pc]? with
      | none => simp [hi] at checked
      | some ins =>
        simp only [hi, Option.any_some, keepsTicket, Bool.and_eq_true, bne_iff_ne] at checked
        obtain ⟨⟨⟨plain, ow⟩, tk⟩, q⟩ := checked
        have store := step_keepsW (v := v) (fun j hj => by
          have same := hi.symm.trans hj; cases same; exact ow) ((s.cpu k).l "eq")
        rw [step_cpu hi plain, Wait.exec_keeps _ _ _ tk, Wait.exec_keeps _ _ _ q, store]
        exact served


/-- Once this enqueue's ticket is served, its poll and section together
take at most 40 owner steps in Whole4, including release, on arbitrary
interleavings. Start at any polling instruction with a possibly stale
local observation. -/
theorem served_enqueue_bounded (site : EnqueueSite) (k : Fin n) {s : Sys n}
    (hr : Reach prog (init n) s) (poll : (s.cpu k).pc < site.first)
    (served : (s.cpu k).l "ek" = s.g "lk_owner" ((s.cpu k).l "eq"))
    {σ : Trace n} {count : Nat}
    (h : Awaited prog (fun s => enqueueTenure site (s.cpu k)) (fun _ j => j = k) s σ count) :
    count ≤ ENQUEUE_MAX + 6 := by
  let M := fun (s : Sys n) (r : Nat) =>
    (s.cpu k).l "ek" = s.g "lk_owner" ((s.cpu k).l "eq") ∧ r = enqueueRank site (s.cpu k)
  have ranked : Ranked prog (init n) (fun s => enqueueTenure site (s.cpu k))
      (fun _ j => j = k) M := by
    constructor
    · intro s r reached win hm
      rw [hm.2]; exact enqueueRank_pos site k reached win
    · intro s r j v reached win hm after
      obtain ⟨owns, rfl⟩ := hm
      refine ⟨_, ⟨enqueue_stays_served site k j v reached win owns after, rfl⟩, ?_⟩
      by_cases me : j = k
      · subst j
        have dec := enqueueRank_own site k v win owns (priority_reach reached).bases
        exact ⟨Nat.le_of_lt dec, fun _ => dec⟩
      · rw [step_cpu_other prog s j k v (Ne.symm me)]
        exact ⟨Nat.le_refl _, fun e => absurd e me⟩
  exact Nat.le_trans (ranked.bound hr ⟨served, rfl⟩ h) (enqueueRank_poll_le site _ poll)


/-- The CPU holds this issued queue ticket, including while it polls. -/
def HoldsTicket (c : Cpu) (q t : Nat) : Prop :=
  Whole3.holding (view c) ∧ Whole3.lq (view c) = q ∧ Whole3.ltk (view c) = t

instance (c : Cpu) (q t : Nat) : Decidable (HoldsTicket c q t) := by
  unfold HoldsTicket
  infer_instance

/-- A competing CPU cannot advance this queue past its served holder. Of any state with the lock's invariant
(the joined system's; Linear PEB-1165). -/
theorem served_owner_stable_of {s : Sys n} {j k : Fin n} {q : Nat} (v : Nat) (other : j ≠ k)
    (safe : TicketsSafe s) (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) :
    (step prog s j v).g "lk_owner" q = s.g "lk_owner" q := by
  obtain ⟨holds, rfl, ticket⟩ := held
  exact peer_release v other safe holds ticket

/-- A competing CPU cannot advance this queue past its served holder. -/
theorem served_owner_stable {s : Sys n} {j k : Fin n} {q : Nat} (v : Nat) (other : j ≠ k)
    (hr : Reach prog (init n) s) (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) :
    (step prog s j v).g "lk_owner" q = s.g "lk_owner" q :=
  served_owner_stable_of v other (tickets_safe hr) held

private theorem phase_values (p : Nat) :
    phase p = 0 ∨ phase p = 41 ∨ phase p = 42 ∨ phase p = 46 := by
  unfold phase; repeat' (split <;> simp_all)
  all_goals omega

private theorem holds_iff {c : Cpu} {q t : Nat} :
    HoldsTicket c q t ↔ phase c.pc ≠ 0 ∧ c.l (loc c.pc "eq" "q") = q ∧
      c.l (loc c.pc "ek" "pk") = t := by
  rcases phase_values c.pc with h | h | h | h <;>
    simp [HoldsTicket, Whole3.holding, Whole3.lq, Whole3.ltk, view, h]

private def takesOrReleases (p : Nat) : Bool :=
  [41, 73, 101, 133, 169, 197, 253, 285].contains p

/-- Between allocation and release the holder keeps its queue and ticket.
Context switches may occur outside these intervals. -/
private def keepsIssued (p : Nat) (i : Instr) : Bool :=
  i.keepsW "lk_owner" && i.keepsW "lk_next" &&
    (phase p == 0 || (i.plain &&
      (i.succs p).all (fun p' => phase p' != 0 && pick p' == pick p) &&
      i.def? != some (loc p "eq" "q") && i.def? != some (loc p "ek" "pk")))

private theorem issued_table : allPcs prog 299 takesOrReleases keepsIssued = true := by
  decide +kernel

/-- Carry a particular outstanding ticket through one step. The sole
exception is its release, when the owner word advances past that ticket. -/
theorem keep_issued {s : Sys n} (j k : Fin n) (v q t : Nat)
    (safe : TicketsSafe s) (held : HoldsTicket (s.cpu k) q t)
    (unserved : (step prog s j v).g "lk_owner" q ≤ t) :
    HoldsTicket ((step prog s j v).cpu k) q t := by
  by_cases diff : k ≠ j
  · rwa [step_cpu_other prog s j k v diff]
  · have eq : k = j := Classical.byContradiction diff
    subst j
    by_cases small : (s.cpu k).pc < 299
    · by_cases specialPC : takesOrReleases (s.cpu k).pc = true
      · simp only [takesOrReleases, List.contains_iff_mem, List.mem_cons,
          List.not_mem_nil, or_false] at specialPC
        have inLock := holds_iff.mp held
        have atOwner := (safe.2.1 k).2.2
        change Whole3.inCrit (view (s.cpu k)) →
          Whole3.ltk (view (s.cpu k)) = s.g "lk_owner" (Whole3.lq (view (s.cpu k))) at atOwner
        rcases specialPC with hp | hp | hp | hp | hp | hp | hp | hp
        all_goals
          simp [hp, phase, loc, pick] at inLock
        all_goals
          obtain ⟨rfl, rfl⟩ := inLock
          revert unserved
          step_simp hp prog_eq with [progL]
          simp [view, hp, phase, loc, pick, Whole3.inCrit, Whole3.ltk, Whole3.lq] at atOwner
          simp [Store.set_def, atOwner] <;> omega
      · obtain ⟨i, hi, checked⟩ := allPcs_get issued_table small (Bool.eq_false_iff.mpr specialPC)
        obtain ⟨nonzero, hq, ht⟩ := holds_iff.mp held
        simp only [keepsIssued, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          bne_iff_ne, List.all_eq_true] at checked
        obtain ⟨⟨⟨pl, succ⟩, qkeep⟩, tkeep⟩ := checked.2.resolve_left nonzero
        obtain ⟨nz, side⟩ := succ _ (step_pc_succs (v := v) hi pl)
        apply holds_iff.mpr
        refine ⟨nz, ?_, ?_⟩
        all_goals
          simp only [loc, side]
          rw [step_cpu hi pl]
          first | exact (Wait.exec_keeps _ _ _ qkeep).trans hq | exact (Wait.exec_keeps _ _ _ tkeep).trans ht
    · have off : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
      rwa [step_none off]

/-- Every outstanding ticket on every queue belongs to a CPU. -/
def TicketsCovered (s : Sys n) : Prop :=
  ∀ q t, s.g "lk_owner" q ≤ t → t < s.g "lk_next" q → ∃ k, HoldsTicket (s.cpu k) q t

theorem ticket_words_step {s : Sys n} (k : Fin n) (v q : Nat) :
    s.g "lk_owner" q ≤ (step prog s k v).g "lk_owner" q ∧
      ((step prog s k v).g "lk_next" q = s.g "lk_next" q ∨
       ((step prog s k v).g "lk_next" q = s.g "lk_next" q + 1 ∧
        HoldsTicket ((step prog s k v).cpu k) q (s.g "lk_next" q))) := by
  by_cases small : (s.cpu k).pc < 299
  · by_cases specialPC : takesOrReleases (s.cpu k).pc = true
    · simp only [takesOrReleases, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at specialPC
      rcases specialPC with hp | hp | hp | hp | hp | hp | hp | hp
      all_goals
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, holds_iff, phase, pick, loc, upd_apply]
        split <;> simp_all
    · obtain ⟨i, hi, checked⟩ := allPcs_get issued_table small (Bool.eq_false_iff.mpr specialPC)
      simp only [keepsIssued, Bool.and_eq_true] at checked
      have keep (w : String) (hw : i.keepsW w = true) : (step prog s k v).g w q = s.g w q :=
        step_keepsW (fun i' hi' => by cases hi.symm.trans hi'; exact hw) q
      exact ⟨Nat.le_of_eq (keep _ checked.1.1).symm, Or.inl (keep _ checked.1.2)⟩
  · have off : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
    rw [step_none off]; exact ⟨Nat.le_refl _, Or.inl rfl⟩

/-- A queue owner changes only at one of the four release fetch-adds. -/
theorem owner_same_or_next {s : Sys n} (j : Fin n) (v q : Nat) :
    (step prog s j v).g "lk_owner" q = s.g "lk_owner" q ∨
    (step prog s j v).g "lk_owner" q = s.g "lk_owner" q + 1 := by
  by_cases small : (s.cpu j).pc < 299
  · by_cases rel : releases (s.cpu j).pc = true
    · simp [releases] at rel
      rcases rel with hp | hp | hp | hp
      all_goals step_simp hp prog_eq with [progL]; simp only [Store.set_def]; split <;> simp_all
    · obtain ⟨i, hi, ok⟩ := allPcs_get no_release_checked small (Bool.eq_false_iff.mpr rel)
      exact Or.inl (step_keepsW (fun i' hi' => by cases hi.symm.trans hi'; exact ok) q)
  · have off : prog[(s.cpu j).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
    rw [step_none off]; exact Or.inl rfl

theorem tickets_covered {s : Sys n} (hr : Reach prog (init n) s) : TicketsCovered s := by
  induction hr with
  | refl => intro q t _ before; exact False.elim (Nat.not_lt_zero t before)
  | @next s j v hr ih =>
    intro q t unserved before
    obtain ⟨mono, next⟩ := ticket_words_step j v q
    by_cases old : t < s.g "lk_next" q
    · obtain ⟨k, held⟩ := ih q t (Nat.le_trans mono unserved) old
      exact ⟨k, keep_issued j k v q t (tickets_safe hr) held unserved⟩
    · rcases next with same | ⟨incr, fresh⟩
      · omega
      · have eq : t = s.g "lk_next" q := by omega
        exact ⟨j, eq ▸ fresh⟩


/-- The four ticket-holding intervals and the actual operands at each. -/
theorem ticket_site {c : Cpu} {q t : Nat} (held : HoldsTicket c q t) :
    (∃ site, enqueueTenure site c ∧ c.l "eq" = q ∧ c.l "ek" = t) ∨
      (170 ≤ c.pc ∧ c.pc ≤ 197 ∧ c.l "q" = q ∧ c.l "pk" = t) := by
  obtain ⟨ph, hq, ht⟩ := holds_iff.mp held
  have inside : (42 ≤ c.pc ∧ c.pc ≤ 73) ∨ (102 ≤ c.pc ∧ c.pc ≤ 133) ∨
      (170 ≤ c.pc ∧ c.pc ≤ 197) ∨ (254 ≤ c.pc ∧ c.pc ≤ 285) := by
    unfold phase at ph
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ph
    (repeat' split at ph) <;> omega
  rcases inside with a | d | p | f
  · have side : pick c.pc = false := by simp [pick]; omega
    exact Or.inl ⟨.arrival, by simp [enqueueTenure, EnqueueSite.poll]; omega,
      by simpa [loc, side] using hq, by simpa [loc, side] using ht⟩
  · have side : pick c.pc = false := by simp [pick]; omega
    exact Or.inl ⟨.drain, by simp [enqueueTenure, EnqueueSite.poll]; omega,
      by simpa [loc, side] using hq, by simpa [loc, side] using ht⟩
  · have side : pick c.pc = true := by simp [pick]; omega
    exact Or.inr ⟨p.1, p.2, by simpa [loc, side] using hq, by simpa [loc, side] using ht⟩
  · have side : pick c.pc = false := by simp [pick]; omega
    exact Or.inl ⟨.finish, by simp [enqueueTenure, EnqueueSite.poll]; omega,
      by simpa [loc, side] using hq, by simpa [loc, side] using ht⟩

/-- The ticket numbers in the outstanding interval are distinct,
and each occurs among the n CPUs' ticket locals. -/
theorem outstanding_le_cpus {s : Sys n} (hr : Reach prog (init n) s) (q : Nat) :
    s.g "lk_next" q - s.g "lk_owner" q ≤ n := by
  let pending := List.range' (s.g "lk_owner" q) (s.g "lk_next" q - s.g "lk_owner" q)
  let tickets := (List.finRange n).map (fun k => Whole3.ltk (view (s.cpu k)))
  have subset : pending ⊆ tickets := by
    intro t member
    obtain ⟨i, lt, eq⟩ := List.mem_range'.1 member
    simp only [Nat.one_mul] at eq
    obtain ⟨k, _, _, ht⟩ := tickets_covered hr q t (by omega) (by omega)
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, ht⟩
  have nd : pending.Nodup := List.nodup_range' 1
  simpa [pending, tickets] using nd.length_le_of_subset subset

/-- Once a CPU has fetched its ticket, fewer than n earlier tickets
remain. If it is waiting, exactly one CPU holds the ticket it awaits. -/
theorem ticket_ahead {s : Sys n} (hr : Reach prog (init n) s) {q t : Nat} {k : Fin n}
    (held : HoldsTicket (s.cpu k) q t) :
    t - s.g "lk_owner" q < n ∧ ∃ h, HoldsTicket (s.cpu h) q (s.g "lk_owner" q) ∧
      ∀ j, HoldsTicket (s.cpu j) q (s.g "lk_owner" q) → j = h := by
  obtain ⟨hh, hq, ht⟩ := held
  have safe := tickets_safe hr
  have bounds := (safe.2.1 k).1 hh
  change s.g "lk_owner" (Whole3.lq (view (s.cpu k))) ≤ Whole3.ltk (view (s.cpu k)) ∧
    Whole3.ltk (view (s.cpu k)) < s.g "lk_next" (Whole3.lq (view (s.cpu k))) at bounds
  rw [hq, ht] at bounds
  have cap := outstanding_le_cpus hr q
  obtain ⟨h, serves⟩ := tickets_covered hr q _ (Nat.le_refl _) (by omega)
  refine ⟨by omega, h, serves, ?_⟩
  intro j other
  apply Classical.byContradiction
  intro diff
  exact safe.2.2 j h diff other.1 serves.1 (other.2.1.trans serves.2.1.symm)
    (other.2.2.trans serves.2.2.symm)

/-! ## A tenure by its pcs

`HoldsTicket` is stated through Whole3's lock invariant. The pass's
ranking (scheduler/whole4_live.lean) reads a tenure off this
program's own pcs and locals; these are the two views joined, and the
lock invariant's three clauses in this program's terms. -/

/-- From the first load of the owner word after the ticket's fetch to
the release, both included: the three enqueues and the pick. -/
def inTenure (p : Nat) : Prop :=
  (42 ≤ p ∧ p ≤ 73) ∨ (102 ≤ p ∧ p ≤ 133) ∨ (170 ≤ p ∧ p ≤ 197) ∨ (254 ≤ p ∧ p ≤ 285)

instance (p : Nat) : Decidable (inTenure p) := by unfold inTenure; infer_instance

/-- The lock section: from the successful poll's target to the
release. -/
def inSec (p : Nat) : Prop :=
  (47 ≤ p ∧ p ≤ 73) ∨ (107 ≤ p ∧ p ≤ 133) ∨ (175 ≤ p ∧ p ≤ 197) ∨ (259 ≤ p ∧ p ≤ 285)

instance (p : Nat) : Decidable (inSec p) := by unfold inSec; infer_instance

/-- The queue a CPU's lock code is at, its ticket and its last
reading of the owner word: the pick's locals in the pick, the
enqueue's elsewhere. -/
def lq (c : Cpu) : Nat := if 170 ≤ c.pc ∧ c.pc ≤ 197 then c.l "q" else c.l "eq"
def ltk (c : Cpu) : Nat := if 170 ≤ c.pc ∧ c.pc ≤ 197 then c.l "pk" else c.l "ek"
def lsv (c : Cpu) : Nat := if 170 ≤ c.pc ∧ c.pc ≤ 197 then c.l "ps" else c.l "es"

private theorem tenure_tbl : ∀ p : Fin 299,
    (decide (phase p.val ≠ 0) = decide (inTenure p.val)) ∧
    (inTenure p.val → pick p.val = decide (170 ≤ p.val ∧ p.val ≤ 197)) ∧
    (decide (phase p.val = 46) = decide (inSec p.val)) ∧
    (decide (phase p.val = 42) = decide (p.val ∈ [43, 46, 103, 106, 171, 174, 255, 258])) := by
  decide +kernel

private theorem phase_big {p : Nat} (h : 299 ≤ p) : phase p = 0 := by
  unfold phase
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false]
  (repeat' split) <;> omega

private theorem phase_tenure (p : Nat) : phase p ≠ 0 ↔ inTenure p := by
  by_cases h : p < 299
  · exact decide_eq_decide.1 (tenure_tbl ⟨p, h⟩).1
  · have hz := phase_big (Nat.le_of_not_lt h)
    simp only [hz, ne_eq, not_true_eq_false, false_iff]
    unfold inTenure; omega

private theorem loc_tenure {p : Nat} (h : inTenure p) (a b : String) :
    loc p a b = if 170 ≤ p ∧ p ≤ 197 then b else a := by
  have hlt : p < 299 := by unfold inTenure at h; omega
  have := (tenure_tbl ⟨p, hlt⟩).2.1 h
  simp only [loc, this, decide_eq_true_eq]

/-- A ticket is held exactly inside a tenure, and it is the tenure's. -/
theorem holds_tenure {c : Cpu} {q t : Nat} :
    HoldsTicket c q t ↔ inTenure c.pc ∧ lq c = q ∧ ltk c = t := by
  rw [holds_iff, phase_tenure]
  constructor
  · rintro ⟨h, hq, ht⟩
    rw [loc_tenure h] at hq ht
    refine ⟨h, ?_⟩
    by_cases hp : 170 ≤ c.pc ∧ c.pc ≤ 197 <;> simp only [lq, ltk, hp, ite_true, ite_false] at hq ht ⊢ <;>
      exact ⟨hq, ht⟩
  · rintro ⟨h, hq, ht⟩
    rw [loc_tenure h, loc_tenure h]
    refine ⟨h, ?_⟩
    by_cases hp : 170 ≤ c.pc ∧ c.pc ≤ 197 <;> simp only [lq, ltk, hp, ite_true, ite_false] at hq ht ⊢ <;>
      exact ⟨hq, ht⟩

theorem holds_self {c : Cpu} (h : inTenure c.pc) : HoldsTicket c (lq c) (ltk c) :=
  holds_tenure.2 ⟨h, rfl, rfl⟩

/-- A held ticket is outstanding. Of any state with the lock's invariant
(the joined system's; Linear PEB-1165). -/
theorem held_bounds_of {s : Sys n} (safe : TicketsSafe s) {k : Fin n} {q t : Nat}
    (held : HoldsTicket (s.cpu k) q t) : s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q := by
  obtain ⟨hh, hq, ht⟩ := held
  have bounds := (safe.2.1 k).1 hh
  change s.g "lk_owner" (Whole3.lq (view (s.cpu k))) ≤ Whole3.ltk (view (s.cpu k)) ∧
    Whole3.ltk (view (s.cpu k)) < s.g "lk_next" (Whole3.lq (view (s.cpu k))) at bounds
  rwa [hq, ht] at bounds

/-- A held ticket is outstanding. -/
theorem held_bounds {s : Sys n} (hr : Reach prog (init n) s) {k : Fin n} {q t : Nat}
    (held : HoldsTicket (s.cpu k) q t) : s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q :=
  held_bounds_of (tickets_safe hr) held

/-- A ticket has one holder. Of any state with the lock's invariant
(the joined system's; Linear PEB-1165). -/
theorem holders_distinct_of {s : Sys n} (safe : TicketsSafe s) {j k : Fin n} {q t : Nat}
    (hj : HoldsTicket (s.cpu j) q t) (hk : HoldsTicket (s.cpu k) q t) : j = k := by
  apply Classical.byContradiction
  intro diff
  exact safe.2.2 j k diff hj.1 hk.1 (hj.2.1.trans hk.2.1.symm)
    (hj.2.2.trans hk.2.2.symm)

/-- A ticket has one holder. -/
theorem holders_distinct {s : Sys n} (hr : Reach prog (init n) s) {j k : Fin n} {q t : Nat}
    (hj : HoldsTicket (s.cpu j) q t) (hk : HoldsTicket (s.cpu k) q t) : j = k :=
  holders_distinct_of (tickets_safe hr) hj hk

/-- Inside the section the ticket is the one being served. Of any state with the lock's invariant
(the joined system's; Linear PEB-1165). -/
theorem section_served_of {s : Sys n} (safe : TicketsSafe s) (k : Fin n)
    (h : inSec (s.cpu k).pc) : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)) := by
  have hlt : (s.cpu k).pc < 299 := by unfold inSec at h; omega
  have ht : inTenure (s.cpu k).pc := by unfold inSec at h; unfold inTenure; omega
  have h46 : phase (s.cpu k).pc = 46 := by
    have := (tenure_tbl ⟨_, hlt⟩).2.2.1
    simpa [h] using this
  have crit : Whole3.inCrit (view (s.cpu k)) := by simp [Whole3.inCrit, view, h46]
  have := (safe.2.1 k).2.2 crit
  change Whole3.ltk (view (s.cpu k)) = s.g "lk_owner" (Whole3.lq (view (s.cpu k))) at this
  obtain ⟨_, hq, htk⟩ := holds_self ht
  rwa [hq, htk] at this

/-- Inside the section the ticket is the one being served. -/
theorem section_served {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (h : inSec (s.cpu k).pc) : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)) :=
  section_served_of (tickets_safe hr) k h

/-- A reading of the owner word just made is not ahead of it. Of any state with the lock's invariant
(the joined system's; Linear PEB-1165). -/
theorem poll_seen_of {s : Sys n} (safe : TicketsSafe s) (k : Fin n)
    (h : (s.cpu k).pc ∈ [43, 46, 103, 106, 171, 174, 255, 258]) :
    lsv (s.cpu k) ≤ s.g "lk_owner" (lq (s.cpu k)) := by
  have hlt : (s.cpu k).pc < 299 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  have ht : inTenure (s.cpu k).pc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; unfold inTenure; omega
  have h42 : phase (s.cpu k).pc = 42 := by
    have := (tenure_tbl ⟨_, hlt⟩).2.2.2
    simpa [h] using this
  have fresh : Whole3.freshSv (view (s.cpu k)) := by simp [Whole3.freshSv, view, h42]
  have := (safe.2.1 k).2.1 fresh
  change Whole3.lsv (view (s.cpu k)) ≤ s.g "lk_owner" (Whole3.lq (view (s.cpu k))) at this
  obtain ⟨_, hq, _⟩ := holds_self ht
  rw [hq] at this
  have e : Whole3.lsv (view (s.cpu k)) = lsv (s.cpu k) := by
    simp only [Whole3.lsv, view, h42, lsv]
    by_cases hp : 170 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 197 <;> simp [hp, loc_tenure ht]
  rwa [e] at this

/-- A reading of the owner word just made is not ahead of it. -/
theorem poll_seen {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (h : (s.cpu k).pc ∈ [43, 46, 103, 106, 171, 174, 255, 258]) :
    lsv (s.cpu k) ≤ s.g "lk_owner" (lq (s.cpu k)) :=
  poll_seen_of (tickets_safe hr) k h

/-- The owner word moves only at a release. -/
theorem owner_keep {s : Sys n} (j : Fin n) (v q : Nat)
    (h : (s.cpu j).pc ≠ 73 ∧ (s.cpu j).pc ≠ 133 ∧ (s.cpu j).pc ≠ 197 ∧ (s.cpu j).pc ≠ 285) :
    (step prog s j v).g "lk_owner" q = s.g "lk_owner" q := by
  by_cases small : (s.cpu j).pc < 299
  · have rel : releases (s.cpu j).pc = false := by simp [releases]; omega
    obtain ⟨i, hi, ok⟩ := allPcs_get no_release_checked small rel
    exact step_keepsW (fun i' hi' => by cases hi.symm.trans hi'; exact ok) q
  · have off : prog[(s.cpu j).pc]? = none := List.getElem?_eq_none (by rw [size_is]; omega)
    rw [step_none off]

/-- A release moves its own queue's owner word, by one, and no other. -/
theorem owner_release {s : Sys n} (j : Fin n) (v q : Nat)
    (h : (s.cpu j).pc = 73 ∨ (s.cpu j).pc = 133 ∨ (s.cpu j).pc = 197 ∨ (s.cpu j).pc = 285) :
    (step prog s j v).g "lk_owner" q =
      if q = lq (s.cpu j) then s.g "lk_owner" q + 1 else s.g "lk_owner" q := by
  rcases h with hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq with [progL]
    simp only [Store.set_def, lq, hp]
    split <;> simp_all

end Scheduler.Whole4
