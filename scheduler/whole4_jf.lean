-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lj
import scheduler.whole4_lt
import scheduler.whole4_live

/-!
# scheduler/whole4_jf.lean

WHAT THE PASS'S RANKING READS, OF THE LOOP WITH LENDERS (Linear
PEB-1165, piece D3). The pass's bound of the loop alone
(scheduler/whole4_live.lean, `pass_bounded`) reads facts of a state
the loop reaches ALONE. A state of the joined system
(scheduler/whole4_la.lean) is not one. This file proves the same
facts of every state the loop reaches with lenders beside it:
n CPUs of the loop, any number m of lenders.

None of them reads a word of a run queue's list.

## Facts a lender cannot touch

    jpriority   every thread's base is a level; so are the bases a
                CPU and a saved context hold in their locals
    jsaved      a saved context resumes at the pass's entry
    jscan       inside a trip of an enqueue's scan the cursor is
                below the base

Each is the loop-alone invariant in step form
(`priorityInv_step`, `savedAt_step`, `scanInv_step`) and one more
case: a lender's step. A lender writes no CPU of the loop and no
saved context, and of the store these read only `prio`, which no
instruction on the lender's path writes (`lender_prio`, decided).

## The wake lists' links

    jlink       `LinkFacts`, what the ranking reads of the wake
                lists: a thread about to be pushed is on no
                drainer's chain; a pusher stores a thread or none;
                a link just read is PENDING or is the word; a
                PENDING link on a drainer's chain has its pusher;
                the switch lands at the pass's entry

Of the loop alone these come across the refinement to the loop
before it. Here they are read off the wake words' invariant of the
joined system (scheduler/whole4_w.lean's `JW`, which
scheduler/whole4_lj.lean's `rel_jreach` gives of every reachable
state at no more than NCPU = 4 CPUs) and
scheduler/whole4_lz.lean's `switch_lands`. No lender names a wake
word.

## The lock

scheduler/whole4_lt.lean's `jsafe_reach` is the lock's invariant
over the n CPUs and the m lenders as n + m parties. Added here:

    jcovered     every outstanding ticket of every queue is held by
                 a CPU of the loop or by a lender (`JCovered`); any
                 n, any m. A lender's step: `lender_tickets`.
    lender_work  a lender whose ticket is being served has a rank
                 (scheduler/whole4_lt.lean's `lrank`) that is
                 positive, at most LENDER_TENURE_MAX = 6 +
                 REQUEUE_SECTION_MAX (69 at NPRIO = 4), and falls
                 at each of its steps short of its release; at no
                 more than NCPU = 4 CPUs, any m

`lender_work` is the one place the pass's ranking reads the run
queues' relation (Linear PEB-1171): inside its section a lender's
rank falls by runqueue3's own `rank_dec`, of the lender's seat in
the related state, which has runqueue3's invariant. It reads that
invariant and no list.

A CPU's own lock facts need nothing new. In
scheduler/whole4_tickets.lean, `held_bounds_of`,
`holders_distinct_of`, `section_served_of`, `poll_seen_of` and
`served_owner_stable_of`, and in scheduler/whole4_wait.lean
`owner_work_of`, take the lock's invariant and "bases are levels"
where their namesakes take a state the loop reaches alone;
`tsafe_emb` and `jpriority` give those of the joined system.

## What this is not

Not the pass's bound with lenders: that is the ranking built on
these (PEB-1165, piece D4), not in this file. Nothing here is of
more than NCPU = 4 CPUs where it says so (Linear PEB-1177), nor of
x86-TSO (PEB-1182).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-- No instruction on the lender's path writes a thread's base. -/
theorem lender_prio :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => i.keepsW "prio") = true := by
  decide +kernel

/-- A lender's step keeps every thread's base. -/
theorem lstep_prio (x : Joint n m) (j : Fin m) (v : Nat) (hl : LPath (x.ag j)) (t : Nat) :
    (lstep x j v).p.g "prio" t = x.p.g "prio" t := by
  have hp := lpath_pc hl
  obtain ⟨i, hi, chk⟩ := allPcs_get lender_prio hp.2 (by simp [hp.1])
  exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
    (fun ins h => by
      have h' : RunQueue3.prog[(x.ag j).pc]? = some ins := h
      rw [hi] at h'; cases h'; exact chk) t

/-- Bases are levels, of the loop with lenders. -/
theorem jpriority {x : Joint n m} (h : JReach x) : PriorityInv x.p := by
  induction h with
  | init =>
    have base : 0 < RunQueue3.NPRIO := by decide
    exact ⟨fun _ => base, fun _ => ⟨⟨base, base⟩, base⟩, fun _ => ⟨⟨base, base⟩, base⟩⟩
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v => exact priorityInv_step _ k v ih
    | lender j v _ =>
      exact ⟨fun t => by rw [lstep_prio x0 j v (lpath_reach hr j)]; exact ih.bases t,
        ih.cpus, ih.saved⟩
    | call j _ => exact ih

/-- A saved context resumes at the pass's entry, of the loop with
lenders. -/
theorem jsaved {x : Joint n m} (h : JReach x) : SavedAt x.p := by
  induction h with
  | init => exact fun _ => Or.inl rfl
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v => exact savedAt_step ih k v
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- The scan's cursor is below the base, of the loop with lenders. -/
theorem jscan {x : Joint n m} (h : JReach x) : ScanInv x.p := by
  induction h with
  | init => intro k hb; simp [jinit, init, scanBody] at hb
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v => exact scanInv_step ih (jsaved hr) k v
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- **The wake lists' links, of the loop with lenders**, at no more
than NCPU = 4 CPUs, any number of lenders. -/
theorem jlink (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    LinkFacts x.p := by
  obtain ⟨L, S, jw, _, inv, hR⟩ := rel_jreach hn hr
  have fw := fresh_of_R hn hr inv hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d k h1 h2 hk e
    have hmem := jw.wc_mem d ⟨h1, by omega⟩
    exact (fw.2 k (Or.inl hk)).2.2 (Or.inr ⟨d, e ▸ hmem⟩)
  · intro k hk
    have := ((jw.cpu k).lnk hk).2
    intro e; simp only [Scheduler.Whole4.PENDING] at e; omega
  · intro d hd
    exact (jw.cpu d).wnR hd
  · intro d h1 h2 hm
    have hmem := jw.wc_mem d ⟨h1, by omega⟩
    obtain ⟨b, hb⟩ := (jw.chD d).succ_of_mem hmem
    rcases hb with ⟨hne, -⟩ | ⟨-, k, hk, -⟩
    · exact absurd hm hne
    · exact ⟨k, hk⟩
  · intro k v hp
    exact switch_lands hn hr k v hp

/-! ## Every outstanding ticket has a holder -/

/-- A lender holds ticket `t` at queue `q`: from its fetch-add to its
release. -/
def lholds (c : Cpu) (q t : Nat) : Prop := lph c.pc ≠ 0 ∧ c.l "q" = q ∧ c.l "tk" = t

/-- A lender's step that neither takes a ticket nor reads the owner
word nor releases: it writes neither lock word, and a lender that
holds a ticket still holds it, its queue and ticket as they were. -/
def lkeeps (p : Nat) (i : Instr) : Bool :=
  i.plain && i.keepsW "lk_owner" && i.keepsW "lk_next" &&
    (lph p == 0 ||
     ((i.succs p).all (fun p' => lph p' != 0) && i.def? != some "q" && i.def? != some "tk"))

theorem lkeepsChecked :
    allPcs RunQueue3.prog 190 (fun p => lspecial.contains p || !onPathB p) lkeeps = true := by
  decide +kernel

/-- **A lender's step and the tickets.** The owner word does not
fall; the next-ticket word is as it was, or one more with the
lender holding the ticket it read; and a ticket the lender held and
that is still unserved, it still holds. -/
theorem lender_tickets {x : Joint n m} (safe : Whole3.LockInv (jv x)) (j : Fin m) (v : Nat)
    (hl : LPath (x.ag j)) (q : Nat) :
    x.p.g "lk_owner" q ≤ (step RunQueue3.prog x.sa j v).g "lk_owner" q ∧
    ((step RunQueue3.prog x.sa j v).g "lk_next" q = x.p.g "lk_next" q ∨
      ((step RunQueue3.prog x.sa j v).g "lk_next" q = x.p.g "lk_next" q + 1 ∧
        lholds ((step RunQueue3.prog x.sa j v).cpu j) q (x.p.g "lk_next" q))) ∧
    (∀ t, lholds (x.ag j) q t → (step RunQueue3.prog x.sa j v).g "lk_owner" q ≤ t →
      lholds ((step RunQueue3.prog x.sa j v).cpu j) q t) := by
  have hb : (x.ag j).pc < 190 := by unfold LPath at hl; omega
  have prev := safe.2.1 (Fin.natAdd n j)
  rw [jv_cpu_lender] at prev
  have eg : (jv x).g = x.p.g := rfl
  rw [eg] at prev
  by_cases hs : (x.ag j).pc ∈ lspecial
  · simp only [lspecial, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hp | hp | hp | hp | hp | hp | hp
    all_goals
      have hp' : (x.sa.cpu j).pc = _ := hp
      step_simp hp' RunQueue3.prog_eq
      first
      | (guard_hyp hp : (x.ag j).pc = 83; by_cases hit : (x.ag j).l "sv" = (x.ag j).l "tk")
      | skip
      all_goals
        simp [lholds, lview, lph, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit,
          Whole3.lq, Whole3.ltk, Whole3.lsv, upd_apply, Store.set_def, Joint.sa, hp, *] at prev ⊢
        all_goals first
          | done
          | omega
          | (by_cases hq : q = (x.ag j).l "q" <;> simp_all [jv] <;> omega)
  · obtain ⟨i, hi, hf⟩ := allPcs_get lkeepsChecked hb
      (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
          exact ⟨by simpa using hs, onPathB_of hl⟩)
    simp only [lkeeps, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
      bne_iff_ne] at hf
    obtain ⟨⟨⟨pl, ho⟩, hn⟩, ph⟩ := hf
    have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
    have hw (name : String) (h : i.keepsW name = true) :
        ∀ q, (step RunQueue3.prog x.sa j v).g name q = x.p.g name q :=
      fun q => step_keepsW (s := x.sa)
        (fun _ hj => by have same := hi'.symm.trans hj; cases same; exact h) q
    refine ⟨Nat.le_of_eq (hw _ ho q).symm, Or.inl (hw _ hn q), fun t ht _ => ?_⟩
    rcases ph with out | ⟨⟨stay, hq⟩, htk⟩
    · exact absurd out ht.1
    · have pc := step_pc_succs (v := v) hi' pl
      have keepLocal (y : String) (h : i.def? ≠ some y) :
          ((step RunQueue3.prog x.sa j v).cpu j).l y = (x.ag j).l y := by
        rw [step_cpu hi' pl]; exact Wait.exec_keeps _ _ _ h
      exact ⟨stay _ pc, (keepLocal _ hq).trans ht.2.1, (keepLocal _ htk).trans ht.2.2⟩

/-- The stand-in for a lender holds a ticket exactly when the lender
does. -/
theorem holds_fake (c : Cpu) (q t : Nat) : HoldsTicket (fake c) q t ↔ lholds c q t := by
  show (Whole3.holding (lockView (fake c)) ∧ Whole3.lq (lockView (fake c)) = q ∧
    Whole3.ltk (lockView (fake c)) = t) ↔ _
  rw [lockView_fake]
  unfold lholds
  rcases lph_values c.pc with h | h | h | h <;>
    simp [lview, Whole3.holding, Whole3.lq, Whole3.ltk, h]

/-- Every outstanding ticket on every queue belongs to a CPU of the
loop or to a lender. -/
def JCovered (x : Joint n m) : Prop :=
  ∀ q t, x.p.g "lk_owner" q ≤ t → t < x.p.g "lk_next" q →
    (∃ k, HoldsTicket (x.p.cpu k) q t) ∨ ∃ j, lholds (x.ag j) q t

theorem tsafe_emb {x : Joint n m} (h : JSafe x) : TicketsSafe (emb x) := by
  rw [ticketsSafe_iff, mapCpu_emb]; exact h.1

/-- **Every outstanding ticket has a holder, of the loop with
lenders**: any number of CPUs and of lenders. -/
theorem jcovered {x : Joint n m} (h : JReach x) : JCovered x := by
  induction h with
  | init => intro q t _ before; exact absurd before (Nat.not_lt_zero t)
  | @step x0 y0 hr hs ih =>
    have js := jsafe_reach hr
    cases hs with
    | prog k v =>
      intro q t unserved before
      have e := emb_step x0 k v
      have eg : (step prog (emb x0) (Fin.castAdd m k) v).g = (step prog x0.p k v).g := by
        rw [e]; rfl
      have ec : ∀ k', (step prog (emb x0) (Fin.castAdd m k) v).cpu (Fin.castAdd m k') =
          (step prog x0.p k v).cpu k' := fun k' => by rw [e]; simp [emb]
      have el : ∀ j, (step prog (emb x0) (Fin.castAdd m k) v).cpu (Fin.natAdd n j) =
          fake (x0.ag j) := fun j => by rw [e]; simp [emb]
      obtain ⟨mono, next⟩ := ticket_words_step (s := emb x0) (Fin.castAdd m k) v q
      rw [eg] at mono next
      have mono' : x0.p.g "lk_owner" q ≤ (step prog x0.p k v).g "lk_owner" q := mono
      by_cases old : t < x0.p.g "lk_next" q
      · have keep : ∀ i, HoldsTicket ((emb x0).cpu i) q t →
            HoldsTicket ((step prog (emb x0) (Fin.castAdd m k) v).cpu i) q t := fun i held =>
          keep_issued (Fin.castAdd m k) i v q t (tsafe_emb js) held (by rw [eg]; exact unserved)
        rcases ih q t (Nat.le_trans mono' unserved) old with ⟨k', held⟩ | ⟨j, held⟩
        · have := keep (Fin.castAdd m k') (by simpa [emb] using held)
          rw [ec] at this
          exact Or.inl ⟨k', this⟩
        · have := keep (Fin.natAdd n j) (by simpa [emb] using (holds_fake _ q t).2 held)
          rw [el] at this
          exact Or.inr ⟨j, (holds_fake _ q t).1 this⟩
      · rcases next with same | ⟨incr, fresh⟩
        · have same' : (step prog x0.p k v).g "lk_next" q = x0.p.g "lk_next" q := same
          have before' : t < (step prog x0.p k v).g "lk_next" q := before
          omega
        · have incr' : (step prog x0.p k v).g "lk_next" q = x0.p.g "lk_next" q + 1 := incr
          have before' : t < (step prog x0.p k v).g "lk_next" q := before
          have eq : t = x0.p.g "lk_next" q := by omega
          rw [ec] at fresh
          exact Or.inl ⟨k, eq ▸ fresh⟩
    | lender j v _ =>
      intro q t unserved before
      have unserved' : (step RunQueue3.prog x0.sa j v).g "lk_owner" q ≤ t := unserved
      have before' : t < (step RunQueue3.prog x0.sa j v).g "lk_next" q := before
      obtain ⟨mono, next, keep⟩ := lender_tickets js.1 j v (lpath_reach hr j) q
      by_cases old : t < x0.p.g "lk_next" q
      · rcases ih q t (Nat.le_trans mono unserved') old with ⟨k', held⟩ | ⟨j', held⟩
        · exact Or.inl ⟨k', held⟩
        · refine Or.inr ⟨j', ?_⟩
          by_cases e : j' = j
          · subst e; exact keep t held unserved'
          · show lholds ((step RunQueue3.prog x0.sa j v).cpu j') q t
            rw [step_cpu_other RunQueue3.prog x0.sa j j' v e]; exact held
      · rcases next with same | ⟨incr, fresh⟩
        · omega
        · have eq : t = x0.p.g "lk_next" q := by omega
          exact Or.inr ⟨j, eq ▸ fresh⟩
    | call j hp =>
      intro q t unserved before
      rcases ih q t unserved before with ⟨k', held⟩ | ⟨j', held⟩
      · exact Or.inl ⟨k', held⟩
      · refine Or.inr ⟨j', ?_⟩
        by_cases e : j' = j
        · subst e
          have := held.1
          rw [hp] at this
          exact absurd (by decide : lph LRET = 0) this
        · show lholds (upd x0.ag j { x0.ag j with pc := 3 } j') q t
          rw [upd_ne _ _ _ _ e]; exact held

/-! ## A lender's rank falls -/

/-- From inside a lender's section a step goes to inside it or to
outside every phase: never back to the spin. -/
theorem lcritChecked :
    allPcs RunQueue3.prog 190 (fun p => !(lph p == 46) || !onPathB p)
      (fun p i => i.plain && (i.succs p).all (fun p' => lph p' == 46 || lph p' == 0)) = true := by
  decide +kernel

theorem lph_crit (c : Cpu) : lph c.pc = 46 ↔ RunQueue3.inCrit c ∧ 87 ≤ c.pc ∧ c.pc ≤ 143 := by
  unfold lph RunQueue3.inCrit
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; (repeat' split at h) <;> first | omega | (simp at h)
  · intro h; (repeat' split) <;> first | rfl | omega

/-- runqueue3's rank is positive inside the requeue's section. -/
theorem rank_pos_crit (c : Cpu) (h : RunQueue3.inCrit c) (h87 : 87 ≤ c.pc) (h143 : c.pc ≤ 143)
    (hne : c.pc ≠ 102) : 0 < RunQueue3.rank c := by
  unfold RunQueue3.inCrit at h
  pc_cases c.pc : 87 .. 144 with hp
  all_goals first
    | omega
    | (simp [RunQueue3.rank, hp, RunQueue3.NPRIO]; done)
    | (simp [RunQueue3.rank, hp, RunQueue3.NPRIO]; omega)

theorem lph_poll {p : Nat} (h0 : lph p ≠ 0) (h46 : lph p ≠ 46) : 82 ≤ p ∧ p ≤ 86 := by
  unfold lph at h0 h46
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0 h46
  by_cases a : (87 ≤ p ∧ p ≤ 89 ∨ 94 ≤ p ∧ p ≤ 108) ∨ 113 ≤ p ∧ p ≤ 143
  · simp [a] at h46
  · by_cases b : p = 83 ∨ p = 86
    · omega
    · by_cases c : 82 ≤ p ∧ p ≤ 86
      · exact c
      · simp [a, b, c] at h0

/-- runqueue3's rank inside the requeue's section reads the pc and
the scan's cursor only. -/
theorem rank_seat {c c' : Cpu} (hpc : c'.pc = c.pc) (hsq : c'.l "sq" = c.l "sq")
    (h87 : 87 ≤ c.pc) : RunQueue3.rank c' = RunQueue3.rank c := by
  have h1 : ¬ (28 ≤ c.pc ∧ c.pc ≤ 36) := by omega
  simp only [RunQueue3.rank, hpc, hsq, h1, ↓reduceIte]

/-- **A lender whose ticket is being served: its rank is positive,
at most LENDER_TENURE_MAX = 6 + REQUEUE_SECTION_MAX (69 at NPRIO =
4), and falls at each of its steps short of its release.** At most
NCPU = 4 CPUs, any number of lenders. In the spin (runqueue3's 82
to 86) by the listing; inside the section by runqueue3's own
`rank_dec`, of the lender's seat in the related state of
scheduler/whole4_lj.lean's `rel_jreach`, which has runqueue3's
invariant and takes the lender's step with it (`R_lstep`). This is
the one place the pass's ranking reads the run queues' relation,
and it reads the invariant, not a list. -/
theorem lender_work (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (j : Fin m)
    (v : Nat) {q : Nat} (held : lholds (x.ag j) q (x.p.g "lk_owner" q)) :
    0 < lrank (x.ag j) ∧ lrank (x.ag j) ≤ LENDER_TENURE_MAX ∧
      (lph ((lstep x j v).ag j).pc ≠ 0 → lrank ((lstep x j v).ag j) < lrank (x.ag j)) := by
  obtain ⟨hph, hq, htk⟩ := held
  have hl := lpath_reach hr j
  have hrange : 82 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 143 := by
    unfold lph at hph
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hph
    (repeat' split at hph) <;> first | omega | (exact absurd rfl hph)
  have hN := RunQueue3.NPRIO_pos
  by_cases hc : lph (x.ag j).pc = 46
  · obtain ⟨hin, h87, h143⟩ := (lph_crit _).1 hc
    obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
    have e0 := (hR.lend j)
    have r0 : RunQueue3.rank (S.cpu (seatL j)) = RunQueue3.rank (x.ag j) :=
      rank_seat e0.1 (e0.2 "sq" (by decide) (fun e => absurd e (by decide))) h87
    have hnp : ¬ (82 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 86) := by omega
    have lr0 : lrank (x.ag j) = RunQueue3.rank (x.ag j) := by
      simp only [lrank, hnp, ↓reduceIte]
    refine ⟨?_, lrank_le _ hrange, fun hne => ?_⟩
    · rw [lr0]
      exact rank_pos_crit _ hin h87 h143 (by unfold LPath at hl; omega)
    · have hb : (x.ag j).pc < 190 := by omega
      obtain ⟨i, hi, hf⟩ := allPcs_get lcritChecked hb
        (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
            exact ⟨hc, onPathB_of hl⟩)
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
      have pc := step_pc_succs (v := v) hi' hf.1
      have hc' : lph ((lstep x j v).ag j).pc = 46 := (hf.2 _ pc).resolve_right hne
      obtain ⟨hin', h87', _⟩ := (lph_crit _).1 hc'
      obtain ⟨inv', hR'⟩ := R_lstep hr inv hR j v
      have e1 := hR'.lend j
      have r1 : RunQueue3.rank ((step RunQueue3.prog S (seatL j) v).cpu (seatL j)) =
          RunQueue3.rank ((lstep x j v).ag j) :=
        rank_seat e1.1 (e1.2 "sq" (by decide) (fun e => absurd e (by decide))) h87'
      have sin : RunQueue3.inCrit (S.cpu (seatL j)) := by
        unfold RunQueue3.inCrit at hin ⊢; rw [e0.1]; exact hin
      have sin' : RunQueue3.inCrit ((step RunQueue3.prog S (seatL j) v).cpu (seatL j)) := by
        unfold RunQueue3.inCrit at hin' ⊢; rw [e1.1]; exact hin'
      have dec := RunQueue3.rank_dec inv (seatL j) v sin sin'
      rw [r0, r1] at dec
      have hnp' : ¬ (82 ≤ ((lstep x j v).ag j).pc ∧ ((lstep x j v).ag j).pc ≤ 86) := by omega
      have lr1 : lrank ((lstep x j v).ag j) = RunQueue3.rank ((lstep x j v).ag j) := by
        simp only [lrank, hnp', ↓reduceIte]
      rw [lr0, lr1]; exact dec
  · have hpoll : 82 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 86 := lph_poll hph hc
    refine ⟨?_, lrank_le _ hrange, fun _ => ?_⟩
    · simp only [lrank, hpoll, and_self, ↓reduceIte]
      unfold RunQueue3.REQUEUE_SECTION_MAX; omega
    · have es : x.sa.g = x.p.g := rfl
      show lrank ((step RunQueue3.prog x.sa j v).cpu j) < lrank (x.ag j)
      rcases (by omega : (x.ag j).pc = 82 ∨ (x.ag j).pc = 83 ∨ (x.ag j).pc = 84 ∨
        (x.ag j).pc = 85 ∨ (x.ag j).pc = 86) with hp | hp | hp | hp | hp
      all_goals
        have hp' : (x.sa.cpu j).pc = _ := hp
        step_simp hp' RunQueue3.prog_eq
        first
        | (guard_hyp hp : (x.ag j).pc = 83;
           by_cases hit : (x.ag j).l "sv" = x.p.g "lk_owner" q)
        | (guard_hyp hp : (x.ag j).pc = 86;
           by_cases hit : (x.ag j).l "sv" = x.p.g "lk_owner" q)
        | skip
        all_goals
          simp [lrank, lnotice, RunQueue3.rank, RunQueue3.REQUEUE_SECTION_MAX, upd_apply,
            Joint.sa, hp, hq, htk, *]
          all_goals first | done | omega

/-- info: 'Scheduler.Whole4.jlink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jlink

/-- info: 'Scheduler.Whole4.jcovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jcovered

/-- info: 'Scheduler.Whole4.lender_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lender_work

end Scheduler.Whole4
