-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok

/-!
# threads/life2_tok_tac.lean

The tactics of the token's step theorem (threads/life2_tok.lean,
threads/life2_tok_w1.lean and _w2.lean), and what the cases take
from the scheduler (threads/life2_sched.lean), from the lifetime
invariant (threads/life2_inv.lean) and from the cache's lock
(threads/life2_cache.lean).

A case opens the step at its pc (`t_open`), has the stepping CPU's
clauses at the old pc as facts (`t_old`), and applies the frame lemma
its instruction calls for: `TI.local` where no word the token reads
is written (`t_local`, `t_br`), `TI.keep` where the scheduler writes
(`t_keep`), `TI.one`, `TI.push` or `TI.pop` where a worker changes
its place. The stepping CPU's clauses at the new pc are `t_tc`, its
hands and its way `t_hands`. The broad simp sets are why
`linter.unusedSimpArgs` is off.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (nx readL readW gR)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-- What a `choose` below 8 leaves in its local (the instance an
implicit: the step's `if` does not carry the default one). -/
theorem choose_lt8 {v : Nat} {d : Decidable (v < 8)} : @ite Nat (v < 8) d v 0 < 8 := by
  split <;> omega

/-! ## The tactics -/

set_option hygiene false in
macro "t_open " hp:ident n:num : tactic =>
  `(tactic| (sstep $hp $n
             unfold T at h ⊢
             simp only [keyG_upd]))

set_option hygiene false in
/-- The stepping CPU's clauses at its old pc, as facts. -/
macro "t_old " hp:ident : tactic =>
  `(tactic| (obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
               p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30⟩ := h.cpu k
             simp [keyG, tcls, awOf, tL, tW, gM, exitingK, armedK, $hp:ident]
               at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22
                 p23 p24 p25 p26 p27 p28 p29 p30))

set_option hygiene false in
macro "t_fin" : tactic =>
  `(tactic| (first | done | omega | (intros; omega) | (simp_all; done) | (intros; simp_all; done)
                   | (intros; simp_all; omega)
                   | exact choose_lt8
                   | (intros; grind)
                   | trace_state))

/-- The stepping CPU's clauses at its new pc. -/
macro "t_tc" : tactic =>
  `(tactic| (constructor <;>
               (try simp [keyG, tcls, awOf, tL, tW, gM, exitingK, armedK, upd_apply,
                 Store.set_def]) <;> t_fin))

set_option hygiene false in
/-- The stepping CPU's hands, or its way, at the new pc against the old. -/
macro "t_hands " hp:ident : tactic =>
  `(tactic| (intro τ hw hf
             rw [isWorker_iff] at hw
             (try simp [firmK, tentK, heldK, wayK, pubK, armedK, keyG, tcls, awOf, tL, tW, gM,
               upd_apply, Store.set_def, $hp:ident] at hf ⊢) <;> t_fin))

set_option hygiene false in
/-- The same, of a worker other than the one the step is about. -/
macro "t_hands' " hp:ident : tactic =>
  `(tactic| (intro τ hw hne hf
             rw [isWorker_iff] at hw
             (try simp [firmK, tentK, heldK, wayK, pubK, armedK, keyG, tcls, awOf, tL, tW, gM,
               upd_apply, Store.set_def, $hp:ident] at hf ⊢) <;> t_fin))

set_option hygiene false in
macro "t_local " hp:ident n:num : tactic =>
  `(tactic| (t_old $hp
             t_open $hp $n
             refine TI.local h ?_ ?_ ?_ ?_
             · t_tc
             · t_hands $hp
             · t_hands $hp
             · t_hands $hp))

set_option hygiene false in
macro "t_br " hp:ident n:num : tactic =>
  `(tactic| (t_old $hp
             t_open $hp $n
             split <;> rename_i hc <;>
               (try simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq,
                 Bool.not_eq_true, not_and, Decidable.not_not] at hc) <;>
             · refine TI.local h ?_ ?_ ?_ ?_
               · t_tc
               · t_hands $hp
               · t_hands $hp
               · t_hands $hp))

/-- A word of a store after a set of another word. -/
macro "t_w" : tactic =>
  `(tactic| (first | (funext i; simp [Store.set_def]; done) | (intros; simp [Store.set_def]; done)))

set_option hygiene false in
/-- The other CPUs' clauses across a write of a word they do not read. -/
macro "t_oth" : tactic =>
  `(tactic| (intro c hck
             refine (h.cpu c).congr ?_ ?_ ?_ <;> intro _ <;> simp [Store.set_def]))

set_option hygiene false in
/-- A scheduler's store, through `TI.keep`: what is left is that a
BLOCKED worker stays BLOCKED (`hst`), the other CPUs' records of the
thread switched from (`hpv`), and the stepping CPU's way (`hwp`). -/
macro "t_keep' " hp:ident w:str : tactic =>
  `(tactic| (rw [gM_set (w := $w) rfl]
             refine TI.keep h ?hK ?hO ?hb ?hd ?he ?hch ?hrn ?hst ?hpv ?hfirm ?htent ?hwp
             case hK => t_tc
             case hb => first | t_w | skip
             case hd => first | t_w | skip
             case he => first | t_w | skip
             case hch => first | t_w | skip
             case hfirm => t_hands $hp
             case htent => t_hands $hp))

set_option hygiene false in
macro "t_keep " hp:ident n:num w:str : tactic =>
  `(tactic| (t_old $hp
             t_open $hp $n
             t_keep' $hp $w))

macro "t_hst" : tactic => `(tactic| (intro τ _ hs; simpa [Store.set_def] using hs))
macro "t_hpv" : tactic => `(tactic| (intro c _; simp [Store.set_def]))
macro "t_hrn" : tactic => `(tactic| (intro Lc hT a ha; simp [Store.set_def]))

set_option hygiene false in
/-- The other CPUs' clauses across a write of the cache's head or of
a link, by a CPU inside a section of the cache: no other CPU is where
its clauses read either. -/
macro "t_oth_cache " hp:ident : tactic =>
  `(tactic| (intro c hck
             have hn : ¬ inCache (s.cpu c).pc := fun hi =>
               hck (hC.mutex hi (by rw [$hp:ident]; unfold inCache; omega))
             unfold inCache at hn
             refine (h.cpu c).congr ?_ ?_ ?_ <;> intro hh <;>
               first | (simp [Store.set_def]; done) | (exfalso; simp [keyG, tcls] at hh; omega)))

set_option hygiene false in
/-- A step about one worker, through `TI.one`: what is left is the
worker's flags (`hbR`, `he01`, `hd01`) and its clauses (`hX`). -/
macro "t_one " hp:ident x:term : tactic =>
  `(tactic| (refine TI.one h $x ?hK ?hO ?hbR ?he01 ?hd01 ?hoth ?hch ?hrn ?hpv ?hfirm ?htent
               ?hwp ?hX
             case hK => t_tc
             case hO => t_oth
             case hoth => intro τ hne; simp [Store.set_def, hne]
             case hch => t_w
             case hrn => t_w
             case hpv => intro c _; simp [Store.set_def]
             case hfirm => t_hands' $hp
             case htent => t_hands' $hp
             case hwp => t_hands' $hp))

/-! ## The pc classes, read backwards -/

theorem aw_range {p : Nat} (h : awOf p ≠ 0) : 207 ≤ p ∧ p ≤ 382 := by
  unfold awOf at h
  repeat' split at h
  all_goals omega

theorem armed_aw {G : Store} {κ : TKey} (h : armedK G κ) : κ.k.aw ≠ 0 := by
  unfold armedK at h
  omega

/-! ## From the cache's lock -/

/-- While one CPU is inside a section of the cache, no other is where
its clauses read the head or a link. -/
theorem cache_other (hC : CL s) (hk : inCache (s.cpu k).pc) {c : Fin n} (hck : c ≠ k) :
    (tkey (s.cpu c)).k.hH = false ∧ (tkey (s.cpu c)).k.cH = false ∧
      (tkey (s.cpu c)).k.a52 = false ∧ (tkey (s.cpu c)).k.a104 = false := by
  have hn : ¬ inCache (s.cpu c).pc := fun hi => hck (hC.mutex hi hk)
  unfold inCache at hn
  simp [keyG, tcls]
  omega

/-! ## From the scheduler -/

/-- A worker a CPU owns is on no other CPU's way to a block, and no
other CPU is publishing it. -/
theorem no_wp (hF : Sch2 s) {x : Nat} (hx : isWorker x) (ho : own2 s.g (s.cpu k) x) (c : Fin n)
    (h : wayK (gM tW s.g) (tkey (s.cpu c)) x ∨ pubK (gM tW s.g) (tkey (s.cpu c)) x) : c = k := by
  refine hF.ownU c k x hx ?_ ho
  rcases h with ⟨hs, hw⟩ | ⟨hp, hpr, -⟩
  · have hpc : 206 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 382 := by
      rcases hw with h1 | h1
      · simp [keyG, tcls] at h1; omega
      · have := aw_range (armed_aw h1); omega
    refine Or.inl ?_
    have hs' : (s.cpu c).l "self" = x := by simpa [keyG, tL] using hs
    have hne : ¬ (((s.cpu c).pc = 383 ∨ (s.cpu c).pc = 384) ∧ (s.cpu c).l "fresh" = 1) := by omega
    simp only [run2, hne, ite_false]
    exact hs'
  · refine Or.inr (Or.inr ⟨by simpa [keyG, gM, tW] using hpr, ?_⟩)
    simp [keyG, tcls] at hp
    omega

/-- The thread a CPU runs in the work and in `schedule`: RUNNING, and
the CPU owns it. -/
theorem self_run (hF : Sch2 s) (hlo : 7 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 382) :
    s.g "state" ((s.cpu k).l "self") = RUNNING ∧ own2 s.g (s.cpu k) ((s.cpu k).l "self") ∧
      ((s.cpu k).l "self" = (s.cpu k).id + 1 ∨ isWorker ((s.cpu k).l "self")) := by
  have hr : run2 (s.cpu k) = (s.cpu k).l "self" := by
    have hne : ¬ (((s.cpu k).pc = 383 ∨ (s.cpu k).pc = 384) ∧ (s.cpu k).l "fresh" = 1) := by omega
    simp only [run2, hne, ite_false]
  have h1 := hF.runState k (by omega)
  have h2 := hF.runKind k (by omega)
  rw [hr] at h1 h2
  exact ⟨h1, Or.inl hr, h2⟩

/-- `cur` is the running thread, from its load to the switch. -/
theorem self_cur (hF : Sch2 s) (hlo : 220 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 382) :
    (s.cpu k).l "cur" = (s.cpu k).l "self" := by
  have h1 := hF.curLocal k ⟨hlo, hhi⟩
  have hne : ¬ (((s.cpu k).pc = 383 ∨ (s.cpu k).pc = 384) ∧ (s.cpu k).l "fresh" = 1) := by omega
  simpa only [run2, hne, ite_false] using h1

/-- `idl` is the CPU's idle thread, in `schedule` and in sched_finish. -/
theorem idl_a (hF : Sch2 s) (hlo : 221 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 382) :
    (s.cpu k).l "idl" = (s.cpu k).id + 1 := by
  rw [hF.idlA k ⟨hlo, hhi⟩, hF.idleSlot k (by omega)]

theorem idl_b (hF : Sch2 s) (hlo : 392 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 437) :
    (s.cpu k).l "idl" = (s.cpu k).id + 1 := by
  rw [hF.idlB k ⟨hlo, hhi⟩, hF.idleSlot k (by omega)]

/-- A CPU's index is below the workers. -/
theorem id_small (hF : Sch2 s) (k : Fin n) : (s.cpu k).id + 1 ≤ 4 := by
  have h1 := hF.ids k
  have h2 := hF.small
  have h3 := k.isLt
  unfold NCPU at h2
  omega

/-! ## From the lifetime invariant -/

set_option maxRecDepth 100000 in
/-- Where a CPU is publishing the thread it switched from. -/
theorem pub_pcs : ∀ p, p < 439 → (pcc p).pub = true →
    (383 ≤ p ∧ p ≤ 392) ∨ p = 395 ∨ p = 428 ∨ p = 429 := by decide +kernel

/-- An exited worker a CPU owns: the CPU is on the exit's way out, or
is publishing it. -/
theorem dead_owner (hF : Sch2 s) (hL : L2 s) {x : Nat} (hx : isWorker x)
    (hd : s.g "dead" x = 1) (ho : own2 s.g (s.cpu k) x) :
    (kpc2 (s.cpu k)).ex = true ∨ (pcc (s.cpu k).pc).pub = true := by
  have hd' : gR s.g "dead" x = 1 := by simpa [gR, readW] using hd
  rcases (hL.dead x hd').2 with ⟨c, hc, hs⟩ | ⟨c, hc, hpr, -⟩ | hst
  · have hpc : 193 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 382 := by
      simp [key2, kpc2, pcc] at hc
      omega
    have hs' : (s.cpu c).l "self" = x := by simpa [key2, readL] using hs
    have hoc : own2 s.g (s.cpu c) x := by
      refine Or.inl ?_
      have hne : ¬ (((s.cpu c).pc = 383 ∨ (s.cpu c).pc = 384) ∧ (s.cpu c).l "fresh" = 1) := by
        omega
      simp only [run2, hne, ite_false]
      exact hs'
    have := hF.ownU c k x hx hoc ho
    rw [← this]; exact Or.inl hc
  · have hpc : (383 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392) ∨ (s.cpu c).pc = 395 ∨
        (s.cpu c).pc = 428 ∨ (s.cpu c).pc = 429 := by
      have hlt := hF.pcLt c
      have hc' : (pcc (s.cpu c).pc).pub = true := hc
      exact pub_pcs _ hlt hc'
    have hoc : own2 s.g (s.cpu c) x :=
      Or.inr (Or.inr ⟨by simpa [key2, gR, readW] using hpr, by omega, by omega, by omega⟩)
    have := hF.ownU c k x hx hoc ho
    rw [← this]; exact Or.inr hc
  · have h1 := hF.ownS k x hx ho
    simp [gR, readW, h1, RUNNING] at hst

end Threads.Life2
