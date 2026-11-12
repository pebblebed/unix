-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_bytes

/-!
# files/pipe_wake.lean

The pipe's program (files/pipe.lean): the wake owed to a sleeper, and
what a read, a write and a poll decide on. The fourth layer of the
invariant: its statement and the instructions a table covers.
files/pipe_wake_step.lean has the others and files/pipe_wakeup.lean
the theorems of the reachable states.

A sleeper is a CPU in `sleepq_wait`'s loop: it read its channel's
sequence word under the pipe's lock (`sq`), released the lock, and
loops until the word is no longer `sq` (or a signal). A wake counts
the word up. The invariant `WI`:

* a reader in the loop whose word is still `sq` has nothing to read
  and a write end open (it is right to sleep), or some CPU owes its
  channel a wake (`oweR`): a writer between its store of len and its
  wake, or the closer of a write end between its store of the count
  and its wake, unless it is the one to free the pipe (`slr`); the
  same of a writer in the loop, with room for less than it needs and
  a read end open, and `oweW` (`slw`);
* each CPU's facts at its pc (`WkOK`): under the lock, a reader with
  nothing to read has `len` zero and its `wr` the count of write ends;
  a writer's `rd` is the count of read ends; a poll's `ln`, `wr`, `rd`
  are the words and its `ev` what they say.

What is here: `WI_init`; `WkOK.frame`; `WI.gen`, the lemma a step goes
through; `WI.quiet`, the 321 instructions `quiet4_table` covers (the
other 45 are `special4`). files/pipe_sim.py's `check_wake_pc` checks
the same clauses on executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The invariant -/

/-- Owes the readers of pipe `p` a wake: a writer from its store of
len to its wake; the closer of a write end from its store of the
count to its wake, unless it is to free the pipe. -/
def oweR (c : Cpu) (p : Nat) : Prop :=
  c.l "p" = p ∧
  (inR [(197, 200), (282, 286), (289, 289), (292, 292), (295, 295)] c.pc = true ∨
   (inR [(290, 291)] c.pc = true ∧ c.l "last" = 0))

/-- Owes the writers of pipe `p` a wake: a reader from its store of
len; the closer of a read end from its store of the count. -/
def oweW (c : Cpu) (p : Nat) : Prop :=
  c.l "p" = p ∧
  (inR [(81, 83), (222, 222), (225, 229), (232, 232), (235, 236)] c.pc = true ∨
   (inR [(233, 234)] c.pc = true ∧ c.l "last" = 0))

/-- What a CPU knows at its pc, under its pipe's lock or of its own
locals. -/
structure WkOK (g : Store) (c : Cpu) : Prop where
  e1 : inR [(87, 89), (93, 94), (98, 99)] c.pc = true → g "len" (c.l "p") = 0
  e2 : inR [(88, 89), (93, 94), (98, 99)] c.pc = true → c.l "wr" = g "writers" (c.l "p")
  e3 : inR [(89, 89)] c.pc = true → c.l "wr" = 0
  e4 : inR [(93, 94), (98, 99)] c.pc = true → c.l "wr" ≠ 0
  sr : inR [(99, 108)] c.pc = true → c.l "sq" ≤ g "rseq" (c.l "p")
  f1 : inR [(139, 140), (149, 157), (164, 165), (183, 199)] c.pc = true → c.l "rd" = g "readers" (c.l "p")
  f2 : inR [(140, 140)] c.pc = true → c.l "rd" = 0
  f3 : inR [(149, 157), (164, 165), (183, 199)] c.pc = true → c.l "rd" ≠ 0
  f4 : inR [(156, 157), (164, 165)] c.pc = true → c.l "ln" = g "len" (c.l "p") ∧ c.l "room" = 4096 - c.l "ln" ∧ c.l "room" < c.l "need"
  sw : inR [(165, 174)] c.pc = true → c.l "sq" ≤ g "wseq" (c.l "p")
  p1 : inR [(332, 333)] c.pc = true → c.l "ln" = g "len" (c.l "p")
  p2 : inR [(333, 333)] c.pc = true → c.l "wr" = g "writers" (c.l "p")
  p3 : inR [(335, 335)] c.pc = true → c.l "ev" = 0
  p4 : inR [(336, 336)] c.pc = true → c.l "ev" = 0 ∧ c.l "ln" ≠ 0
  p5 : inR [(337, 337)] c.pc = true → c.l "ev" = 1 ∧ c.l "ln" ≠ 0
  p6 : inR [(338, 338)] c.pc = true → c.l "ev" = if c.l "ln" = 0 then 0 else 1
  p7 : inR [(339, 339)] c.pc = true → c.l "ev" = (if c.l "ln" = 0 then 0 else 1) ∧ c.l "wr" = 0
  p8 : inR [(340, 340)] c.pc = true → c.l "ev" = (if c.l "ln" = 0 then 0 else 1) + 16 ∧ c.l "wr" = 0
  p9 : inR [(341, 341)] c.pc = true → c.l "ev" = (if c.l "ln" = 0 then 0 else 1) + (if c.l "wr" = 0 then 16 else 0)
  q1 : inR [(355, 356)] c.pc = true → c.l "ln" = g "len" (c.l "p")
  q2 : inR [(356, 356)] c.pc = true → c.l "rd" = g "readers" (c.l "p")
  q3 : inR [(358, 358)] c.pc = true → c.l "ev" = 0
  q4 : inR [(359, 359)] c.pc = true → c.l "ev" = 0 ∧ c.l "ln" < 4096
  q5 : inR [(360, 360)] c.pc = true → c.l "ev" = 4 ∧ c.l "ln" < 4096
  q6 : inR [(361, 361)] c.pc = true → c.l "ev" = if c.l "ln" < 4096 then 4 else 0
  q7 : inR [(362, 362)] c.pc = true → c.l "ev" = (if c.l "ln" < 4096 then 4 else 0) ∧ c.l "rd" = 0
  q8 : inR [(363, 363)] c.pc = true → c.l "ev" = (if c.l "ln" < 4096 then 4 else 0) + 8 ∧ c.l "rd" = 0
  q9 : inR [(364, 364)] c.pc = true → c.l "ev" = (if c.l "ln" < 4096 then 4 else 0) + (if c.l "rd" = 0 then 8 else 0)

/-- The wake's invariant. -/
structure WI (s : Sys n) : Prop where
  cpu : ∀ c, WkOK s.g (s.cpu c)
  slr : ∀ c, inR [(99, 108)] (s.cpu c).pc = true →
    s.g "rseq" ((s.cpu c).l "p") = (s.cpu c).l "sq" →
    (s.g "len" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") ≠ 0) ∨
    ∃ x, oweR (s.cpu x) ((s.cpu c).l "p")
  slw : ∀ c, inR [(165, 174)] (s.cpu c).pc = true →
    s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq" →
    (4096 - s.g "len" ((s.cpu c).l "p") < (s.cpu c).l "need" ∧
      s.g "readers" ((s.cpu c).l "p") ≠ 0) ∨
    ∃ x, oweW (s.cpu x) ((s.cpu c).l "p")

theorem WI_init : WI (init n) where
  cpu := fun c => by constructor <;> simp [init, inR]
  slr := fun c hr => by simp [init, inR] at hr
  slw := fun c hr => by simp [init, inR] at hr

/-! ## Another CPU's facts -/

macro "sub_held" : tactic =>
  `(tactic| (simp only [heldPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at *; omega))

/-- A CPU's facts survive a step that leaves its pipe's three counted
words as they were while it holds the lock, and counts no sequence
word down. -/
theorem WkOK.frame {g g' : Store} {c : Cpu} (h : WkOK g c)
    (hg : heldPc c.pc = true → g' "len" (c.l "p") = g "len" (c.l "p") ∧
      g' "readers" (c.l "p") = g "readers" (c.l "p") ∧
      g' "writers" (c.l "p") = g "writers" (c.l "p"))
    (hs : g "rseq" (c.l "p") ≤ g' "rseq" (c.l "p") ∧ g "wseq" (c.l "p") ≤ g' "wseq" (c.l "p")) :
    WkOK g' c := by
  refine ⟨?_, ?_, h.e3, h.e4, ?_, ?_, h.f2, h.f3, ?_, ?_, ?_, ?_, h.p3, h.p4, h.p5, h.p6, h.p7,
    h.p8, h.p9, ?_, ?_, h.q3, h.q4, h.q5, h.q6, h.q7, h.q8, h.q9⟩
  · intro hr; rw [(hg (by sub_held)).1]; exact h.e1 hr
  · intro hr; rw [(hg (by sub_held)).2.2]; exact h.e2 hr
  · intro hr; exact Nat.le_trans (h.sr hr) hs.1
  · intro hr; rw [(hg (by sub_held)).2.1]; exact h.f1 hr
  · intro hr; rw [(hg (by sub_held)).1]; exact h.f4 hr
  · intro hr; exact Nat.le_trans (h.sw hr) hs.2
  · intro hr; rw [(hg (by sub_held)).1]; exact h.p1 hr
  · intro hr; rw [(hg (by sub_held)).2.2]; exact h.p2 hr
  · intro hr; rw [(hg (by sub_held)).1]; exact h.q1 hr
  · intro hr; rw [(hg (by sub_held)).2.1]; exact h.q2 hr

/-! ## The lemma a step goes through -/

theorem WI.gen (h : WI s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hfr : ∀ c, c ≠ k → heldPc (s.cpu c).pc = true →
      g' "len" ((s.cpu c).l "p") = s.g "len" ((s.cpu c).l "p") ∧
      g' "readers" ((s.cpu c).l "p") = s.g "readers" ((s.cpu c).l "p") ∧
      g' "writers" ((s.cpu c).l "p") = s.g "writers" ((s.cpu c).l "p"))
    (hseq : ∀ P, s.g "rseq" P ≤ g' "rseq" P ∧ s.g "wseq" P ≤ g' "wseq" P)
    (hown : WkOK g' c')
    (hkR : inR [(99, 108)] c'.pc = true → g' "rseq" (c'.l "p") = c'.l "sq" →
      (g' "len" (c'.l "p") = 0 ∧ g' "writers" (c'.l "p") ≠ 0) ∨
      ∃ x, oweR (upd s.cpu k c' x) (c'.l "p"))
    (hkW : inR [(165, 174)] c'.pc = true → g' "wseq" (c'.l "p") = c'.l "sq" →
      (4096 - g' "len" (c'.l "p") < c'.l "need" ∧ g' "readers" (c'.l "p") ≠ 0) ∨
      ∃ x, oweW (upd s.cpu k c' x) (c'.l "p"))
    (hoR : ∀ c, c ≠ k → inR [(99, 108)] (s.cpu c).pc = true →
      g' "rseq" ((s.cpu c).l "p") = s.g "rseq" ((s.cpu c).l "p") →
      ((s.g "len" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") ≠ 0) →
        (g' "len" ((s.cpu c).l "p") = 0 ∧ g' "writers" ((s.cpu c).l "p") ≠ 0) ∨
        oweR c' ((s.cpu c).l "p")) ∧
      (oweR (s.cpu k) ((s.cpu c).l "p") → oweR c' ((s.cpu c).l "p")))
    (hoW : ∀ c, c ≠ k → inR [(165, 174)] (s.cpu c).pc = true →
      g' "wseq" ((s.cpu c).l "p") = s.g "wseq" ((s.cpu c).l "p") →
      ((4096 - s.g "len" ((s.cpu c).l "p") < (s.cpu c).l "need" ∧
          s.g "readers" ((s.cpu c).l "p") ≠ 0) →
        (4096 - g' "len" ((s.cpu c).l "p") < (s.cpu c).l "need" ∧
          g' "readers" ((s.cpu c).l "p") ≠ 0) ∨
        oweW c' ((s.cpu c).l "p")) ∧
      (oweW (s.cpu k) ((s.cpu c).l "p") → oweW c' ((s.cpu c).l "p"))) :
    WI { s with g := g', cpu := upd s.cpu k c' } where
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (hfr c hck) (hseq _)
  slr := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkR
    · simp only [upd_ne _ _ _ _ hck]
      intro hr hprem
      have hsr := (h.cpu c).sr hr
      have hsq := (hseq ((s.cpu c).l "p")).1
      obtain ⟨hA, hB⟩ := hoR c hck hr (by omega)
      have hk1 : oweR c' ((s.cpu c).l "p") → ∃ x, oweR (upd s.cpu k c' x) ((s.cpu c).l "p") :=
        fun ho => ⟨k, by rw [upd_same]; exact ho⟩
      rcases h.slr c hr (by omega) with hc | ⟨x, hx⟩
      · rcases hA hc with hc' | ho
        · exact Or.inl hc'
        · exact Or.inr (hk1 ho)
      · by_cases hxk : x = k
        · rw [hxk] at hx; exact Or.inr (hk1 (hB hx))
        · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx⟩
  slw := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkW
    · simp only [upd_ne _ _ _ _ hck]
      intro hr hprem
      have hsr := (h.cpu c).sw hr
      have hsq := (hseq ((s.cpu c).l "p")).2
      obtain ⟨hA, hB⟩ := hoW c hck hr (by omega)
      have hk1 : oweW c' ((s.cpu c).l "p") → ∃ x, oweW (upd s.cpu k c' x) ((s.cpu c).l "p") :=
        fun ho => ⟨k, by rw [upd_same]; exact ho⟩
      rcases h.slw c hr (by omega) with hc | ⟨x, hx⟩
      · rcases hA hc with hc' | ho
        · exact Or.inl hc'
        · exact Or.inr (hk1 ho)
      · by_cases hxk : x = k
        · rw [hxk] at hx; exact Or.inr (hk1 (hB hx))
        · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx⟩

/-! ## A step that writes none of its words -/

/-- The words the wake's invariant reads. -/
def wkWord (w : String) : Bool := ["len", "readers", "writers", "rseq", "wseq"].contains w

/-- Each fact's range and the locals it reads. -/
def checks4 : List (List (Nat × Nat) × List String) :=
  [([(87, 89), (93, 94), (98, 99)], ["p"]),
   ([(88, 89), (93, 94), (98, 99)], ["wr", "p"]),
   ([(89, 89)], ["wr"]),
   ([(93, 94), (98, 99)], ["wr"]),
   ([(99, 108)], ["sq", "p"]),
   ([(139, 140), (149, 157), (164, 165), (183, 199)], ["rd", "p"]),
   ([(140, 140)], ["rd"]),
   ([(149, 157), (164, 165), (183, 199)], ["rd"]),
   ([(156, 157), (164, 165)], ["ln", "p", "room", "need"]),
   ([(165, 174)], ["sq", "p"]),
   ([(332, 333)], ["ln", "p"]),
   ([(333, 333)], ["wr", "p"]),
   ([(335, 335)], ["ev"]),
   ([(336, 336)], ["ev", "ln"]),
   ([(337, 337)], ["ev", "ln"]),
   ([(338, 338)], ["ev", "ln"]),
   ([(339, 339)], ["ev", "ln", "wr"]),
   ([(340, 340)], ["ev", "ln", "wr"]),
   ([(341, 341)], ["ev", "ln", "wr"]),
   ([(355, 356)], ["ln", "p"]),
   ([(356, 356)], ["rd", "p"]),
   ([(358, 358)], ["ev"]),
   ([(359, 359)], ["ev", "ln"]),
   ([(360, 360)], ["ev", "ln"]),
   ([(361, 361)], ["ev", "ln"]),
   ([(362, 362)], ["ev", "ln", "rd"]),
   ([(363, 363)], ["ev", "ln", "rd"]),
   ([(364, 364)], ["ev", "ln", "rd"])]

/-- An instruction the wake's invariant does not see. -/
def edge4 (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => !wkWord r.name
    | none => true) &&
  (succs pc ins).all fun q =>
    (checks4.all fun t => keepL ins (inR t.1) t.2 pc q) &&
    keepL ins (inR [(99, 108)]) ["sq", "p"] pc q &&
    keepL ins (inR [(165, 174)]) ["sq", "p", "need"] pc q &&
    stayL ins (inR [(197, 200), (282, 286), (289, 289), (292, 292), (295, 295)]) ["p"] pc q &&
    stayL ins (inR [(290, 291)]) ["p", "last"] pc q &&
    stayL ins (inR [(81, 83), (222, 222), (225, 229), (232, 232), (235, 236)]) ["p"] pc q &&
    stayL ins (inR [(233, 234)]) ["p", "last"] pc q

/-- The instructions with a case of their own. -/
def special4 (pc : Nat) : Bool :=
  [11, 14, 15, 66, 80, 83, 87, 88, 98, 138, 139, 155, 164, 196, 200, 221, 229, 232, 234, 235, 236,
   281, 286, 289, 291, 292, 295, 331, 332, 334, 335, 336, 337, 338, 339, 340, 354, 355, 357, 358,
   359, 360, 361, 362, 363].contains pc

set_option maxRecDepth 100000 in
theorem quiet4_table :
    allPcs prog (fun pc ins => special4 pc || deadPc pc || dead2Pc pc || edge4 pc ins) = true := by
  decide +kernel

theorem WI.quiet (h : WI s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edge4 (s.cpu k).pc ins = true) :
    WI (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edge4] at he
    · rintro t p rfl; simp [edge4] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  simp only [edge4, Bool.and_eq_true] at he
  obtain ⟨⟨-, hwr⟩, hall⟩ := he
  have hall' := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨⟨⟨⟨⟨hall', hk1⟩, hk2⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩ := hall'
  have hch : ∀ t ∈ checks4, keepL ins (inR t.1) t.2 (s.cpu k).pc
      (execInstr s.g (s.cpu k) v ins).2.pc = true := fun t ht => List.all_eq_true.1 hall' t ht
  have hw : ∀ w i, wkWord w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.not_eq_true'] at hwr
    rw [← e.1, hlw] at hwr; cases hwr
  have hlen := fun i => hw "len" i (by decide)
  have hrd := fun i => hw "readers" i (by decide)
  have hwr' := fun i => hw "writers" i (by decide)
  have hrs := fun i => hw "rseq" i (by decide)
  have hws := fun i => hw "wseq" i (by decide)
  have hk := h.cpu k
  have hstR : ∀ P, oweR (s.cpu k) P → oweR (execInstr s.g (s.cpu k) v ins).2 P := by
    rintro P ⟨e, hr | ⟨hr, hl⟩⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs1 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inl hq⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs2 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inr ⟨hq, by rw [hx "last" (by simp)]; exact hl⟩⟩
  have hstW : ∀ P, oweW (s.cpu k) P → oweW (execInstr s.g (s.cpu k) v ins).2 P := by
    rintro P ⟨e, hr | ⟨hr, hl⟩⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs3 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inl hq⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs4 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inr ⟨hq, by rw [hx "last" (by simp)]; exact hl⟩⟩
  refine h.gen k _ _ (fun c _ _ => ⟨hlen _, hrd _, hwr' _⟩)
    (fun P => ⟨Nat.le_of_eq (hrs P).symm, Nat.le_of_eq (hws P).symm⟩) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(87, 89), (93, 94), (98, 99)], ["p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e1 hp
      simpa only [hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(88, 89), (93, 94), (98, 99)], ["wr", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e2 hp
      simpa only [hx "wr" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(89, 89)], ["wr"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e3 hp
      simpa only [hx "wr" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(93, 94), (98, 99)], ["wr"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e4 hp
      simpa only [hx "wr" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(99, 108)], ["sq", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.sr hp
      simpa only [hx "sq" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(139, 140), (149, 157), (164, 165), (183, 199)], ["rd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f1 hp
      simpa only [hx "rd" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(140, 140)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f2 hp
      simpa only [hx "rd" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(149, 157), (164, 165), (183, 199)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f3 hp
      simpa only [hx "rd" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(156, 157), (164, 165)], ["ln", "p", "room", "need"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f4 hp
      simpa only [hx "ln" (by simp), hx "p" (by simp), hx "room" (by simp), hx "need" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(165, 174)], ["sq", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.sw hp
      simpa only [hx "sq" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(332, 333)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p1 hp
      simpa only [hx "ln" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(333, 333)], ["wr", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p2 hp
      simpa only [hx "wr" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(335, 335)], ["ev"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p3 hp
      simpa only [hx "ev" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(336, 336)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p4 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(337, 337)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p5 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(338, 338)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p6 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(339, 339)], ["ev", "ln", "wr"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p7 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "wr" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(340, 340)], ["ev", "ln", "wr"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p8 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "wr" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(341, 341)], ["ev", "ln", "wr"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.p9 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "wr" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(355, 356)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q1 hp
      simpa only [hx "ln" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(356, 356)], ["rd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q2 hp
      simpa only [hx "rd" (by simp), hx "p" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(358, 358)], ["ev"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q3 hp
      simpa only [hx "ev" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(359, 359)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q4 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(360, 360)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q5 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(361, 361)], ["ev", "ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q6 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(362, 362)], ["ev", "ln", "rd"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q7 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "rd" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(363, 363)], ["ev", "ln", "rd"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q8 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "rd" (by simp), hlen, hrd, hwr', hrs, hws] using this
    · intro hr
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(364, 364)], ["ev", "ln", "rd"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.q9 hp
      simpa only [hx "ev" (by simp), hx "ln" (by simp), hx "rd" (by simp), hlen, hrd, hwr', hrs, hws] using this
  · intro hr hprem
    obtain ⟨hp, hx⟩ := keepL_use hk1 hr s.g (s.cpu k) v
    simp only [hx "sq" (by simp), hx "p" (by simp), hlen, hwr', hrs] at hprem ⊢
    rcases h.slr k hp hprem with hc | ⟨x, hx'⟩
    · exact Or.inl hc
    · by_cases hxk : x = k
      · rw [hxk] at hx'
        exact Or.inr ⟨k, by rw [upd_same]; exact hstR _ hx'⟩
      · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx'⟩
  · intro hr hprem
    obtain ⟨hp, hx⟩ := keepL_use hk2 hr s.g (s.cpu k) v
    simp only [hx "sq" (by simp), hx "p" (by simp), hx "need" (by simp), hlen, hrd, hws]
      at hprem ⊢
    rcases h.slw k hp hprem with hc | ⟨x, hx'⟩
    · exact Or.inl hc
    · by_cases hxk : x = k
      · rw [hxk] at hx'
        exact Or.inr ⟨k, by rw [upd_same]; exact hstW _ hx'⟩
      · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx'⟩
  · intro c _ _ _
    exact ⟨fun hc => Or.inl (by simpa only [hlen, hwr'] using hc), hstR _⟩
  · intro c _ _ _
    exact ⟨fun hc => Or.inl (by simpa only [hlen, hrd] using hc), hstW _⟩

end Files.Pipe
