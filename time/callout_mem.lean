-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_step

/-!
# time/callout_mem.lean

The callouts' step theorem at an instruction that writes memory: the
tools. `Same` is what one CPU's facts read of memory and of the lists,
by pc, and `CpuOK.frame` carries the facts across a write that leaves
those alone; `Inv.store` is the step of a CPU `k` that writes, from
its own new facts, `Same` of every other CPU, and the shared clauses
of the new memory. `reads` is the words a CPU's facts read, so that a
store elsewhere is `Same.of_set`. The rest is whose callout is whose
(`co_ne`, `rc_ne`, `popped_co_ne`), the shared clauses across a store
that leaves `armed` or the lists alone, and the closers
(`cl_store hp` and what follows it).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

theorem head0_mem : ∀ {B : List Nat}, B ≠ [] → head0 B ∈ B
  | [], h => absurd rfl h
  | _ :: _, _ => List.mem_cons_self

/-- A walk's cursor is on the list, or null. -/
theorem Walk.cu_mem {L A B : List Nat} {pv cu : Nat} (h : Walk L pv cu A B) (hcu : cu ≠ 0) :
    cu ∈ L := by
  obtain ⟨hl, -, hc⟩ := h
  have hB : B ≠ [] := by
    intro hB; subst hB; exact hcu hc
  rw [hl, hc]; exact List.mem_append_right _ (head0_mem hB)

/-- The timer thread's `rc` is a callout its facts read. -/
def rcLive (c : Cpu) : Prop :=
  c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 36 ∨ c.pc = 39 ∨ c.pc = 40 ∨ popAt c ∨
  ((c.pc = 37 ∨ c.pc = 38) ∧ c.l "due" = 1)

/-- What one CPU's facts read, unchanged from `g`, `Q` to `g'`, `Q'`. -/
structure Same (g g' : Store) (Q Q' : Nat → List Nat) (c : Cpu) : Prop where
  ticks : g' "ticks" c.id = g "ticks" c.id
  crun : g' "crun" c.id = g "crun" c.id
  head : (30 ≤ c.pc ∧ c.pc ≤ 40) → g' "chead" c.id = g "chead" c.id
  rcdl : rcLive c → g' "dl" (c.l "rc") = g "dl" (c.l "rc")
  rcnx : c.pc = 40 → g' "cnext" (c.l "rc") = g "cnext" (c.l "rc")
  rcpop : popAt c → g' "ccpu" (c.l "rc") = g "ccpu" (c.l "rc") ∧
    g' "armed" (c.l "rc") = g "armed" (c.l "rc") ∧ ((∀ q, c.l "rc" ∉ Q q) → ∀ q, c.l "rc" ∉ Q' q)
  qme : (84 ≤ c.pc ∧ c.pc ≤ 100) → Q' c.id = Q c.id ∧ ∀ a ∈ Q c.id, g' "dl" a = g "dl" a
  coarm : (c.pc = 74 ∨ (84 ≤ c.pc ∧ c.pc ≤ 99) ∨ (122 ≤ c.pc ∧ c.pc ≤ 144)) →
    g' "armed" (c.l "co") = g "armed" (c.l "co")
  codl : (80 ≤ c.pc ∧ c.pc ≤ 99) → g' "dl" (c.l "co") = g "dl" (c.l "co")
  cocc : ((83 ≤ c.pc ∧ c.pc ≤ 99) ∨ (110 ≤ c.pc ∧ c.pc ≤ 149)) →
    g' "ccpu" (c.l "co") = g "ccpu" (c.l "co")
  conx : (c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 99 ∨ c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 132) →
    g' "cnext" (c.l "co") = g "cnext" (c.l "co")
  coQ : ((84 ≤ c.pc ∧ c.pc ≤ 99) ∨ c.pc = 131 ∨ c.pc = 133) →
    (∀ q, c.l "co" ∉ Q q) → ∀ q, c.l "co" ∉ Q' q
  qcc : (124 ≤ c.pc ∧ c.pc ≤ 139) → Q' (c.l "cc") = Q (c.l "cc")

/-- A CPU's facts survive a write that leaves what they read alone. -/
theorem CpuOK.frame {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hs : Same g g' Q Q' c) : CpuOK g' Q' c :=
  { h with
    rcHead := fun hp => by rw [hs.head hp]; exact h.rcHead hp
    rd := fun hp => by rw [hs.rcdl (by rcases hp with e | e <;> simp [rcLive, e])]; exact h.rd hp
    now := fun hp => by rw [hs.ticks]; exact h.now hp
    isDue := fun hp => by rw [hs.rcdl (Or.inr (Or.inr hp)), hs.ticks]; exact h.isDue hp
    nx := fun hp => by rw [hs.rcnx hp]; exact h.nx hp
    pop := fun hp => by
      obtain ⟨e1, e2, e3⟩ := hs.rcpop hp
      obtain ⟨p1, p2, p3, p4⟩ := h.pop hp
      rw [e1, e2]; exact ⟨e3 p1, p2, p3, p4⟩
    run := fun hp h1 h2 => by rw [hs.crun]; exact h.run hp h1 h2
    sA := fun hp => by rw [hs.coarm (by omega)]; exact h.sA hp
    sNow := fun hp => by rw [hs.ticks]; exact h.sNow hp
    sDl := fun hp => by rw [hs.codl hp]; exact h.sDl hp
    sCc := fun hp => by rw [hs.cocc (by omega)]; exact h.sCc hp
    sOff := fun hp => by
      rw [hs.coarm (by omega), hs.cocc (by omega)]
      exact ⟨(h.sOff hp).1, (h.sOff hp).2.1, hs.coQ (by omega) (h.sOff hp).2.2⟩
    sWalk := fun hp => by
      obtain ⟨A, B, hw, hA, hB⟩ := h.sWalk hp
      obtain ⟨eq, edl⟩ := hs.qme (by omega)
      refine ⟨A, B, eq ▸ hw, fun a ha => ?_, fun hc => ?_⟩
      · rw [edl a (by rw [hw.1]; exact List.mem_append_left _ ha)]; exact hA a ha
      · obtain ⟨hne, hlt⟩ := hB hc
        refine ⟨hne, ?_⟩
        rw [edl _ (by rw [hw.1]; exact List.mem_append_right _ (head0_mem hne))]; exact hlt
    sWalk93 := fun hp => by
      obtain ⟨hcp, A, B, hq, hne, hpv, hA⟩ := h.sWalk93 hp
      obtain ⟨eq, edl⟩ := hs.qme (by omega)
      refine ⟨hcp, A, B, eq ▸ hq, hne, hpv, fun a ha => ?_⟩
      rw [edl a (by rw [hq]; exact List.mem_append_left _ ha)]; exact hA a ha
    sCd := fun hp => by
      obtain ⟨A, B, hw, -⟩ := h.sWalk (by omega)
      rw [(hs.qme (by omega)).2 _ (hw.cu_mem (h.sCuNZ (by omega)))]; exact h.sCd hp
    sLe := fun hp => by
      obtain ⟨A, B, hw, -⟩ := h.sWalk (by omega)
      rw [(hs.qme (by omega)).2 _ (hw.cu_mem (h.sCuNZ (by omega)))]; exact h.sLe hp
    sLink := fun hp => by rw [hs.conx (by omega)]; exact h.sLink hp
    sOn := fun hp => by rw [(hs.qme (by omega)).1]; exact h.sOn hp
    cCc := fun hp => by rw [hs.cocc (Or.inr hp)]; exact h.cCc hp
    cA := fun hp => by rw [hs.coarm (by omega)]; exact h.cA hp
    cArmed := fun hp hnd => by rw [hs.coarm (by omega)]; exact h.cArmed hp hnd
    cWalk := fun hp hnd => by rw [hs.qcc (by omega)]; exact h.cWalk hp hnd
    cWalk138 := fun hp => by rw [hs.qcc (by omega)]; exact h.cWalk138 hp
    cNx := fun hp => by rw [hs.conx (by omega)]; exact h.cNx hp
    cOff := fun hp => hs.coQ (by omega) (h.cOff hp)
    cA0 := fun hp => by rw [hs.coarm (by omega)]; exact h.cA0 hp }

/-- `Same` of a write that touches none of the seven words and no list. -/
theorem Same.of_words {g g' : Store} {Q : Nat → List Nat} {c : Cpu}
    (h : ∀ w, w = "ticks" ∨ w = "chead" ∨ w = "dl" ∨ w = "cnext" ∨ w = "ccpu" ∨ w = "armed" ∨
      w = "crun" → ∀ x, g' w x = g w x) : Same g g' Q Q c :=
  { ticks := h _ (by simp) _, crun := h _ (by simp) _, head := fun _ => h _ (by simp) _, rcdl := fun _ => h _ (by simp) _,
    rcnx := fun _ => h _ (by simp) _, rcpop := fun _ => ⟨h _ (by simp) _, h _ (by simp) _, id⟩,
    qme := fun _ => ⟨rfl, fun _ _ => h _ (by simp) _⟩, coarm := fun _ => h _ (by simp) _,
    codl := fun _ => h _ (by simp) _, cocc := fun _ => h _ (by simp) _,
    conx := fun _ => h _ (by simp) _, coQ := fun _ hq => hq, qcc := fun _ => rfl }

/-- The words a CPU's facts read, by pc. -/
def reads (Q : Nat → List Nat) (c : Cpu) (w : String) (x : Nat) : Prop :=
  (w = "ticks" ∧ x = c.id) ∨
  (w = "chead" ∧ x = c.id ∧ 30 ≤ c.pc ∧ c.pc ≤ 40) ∨
  (w = "dl" ∧ x = c.l "rc" ∧ rcLive c) ∨
  (w = "cnext" ∧ x = c.l "rc" ∧ c.pc = 40) ∨
  ((w = "ccpu" ∨ w = "armed") ∧ x = c.l "rc" ∧ popAt c) ∨
  (w = "dl" ∧ x ∈ Q c.id ∧ 84 ≤ c.pc ∧ c.pc ≤ 100) ∨
  (w = "armed" ∧ x = c.l "co" ∧
    (c.pc = 74 ∨ (84 ≤ c.pc ∧ c.pc ≤ 99) ∨ (122 ≤ c.pc ∧ c.pc ≤ 144))) ∨
  (w = "dl" ∧ x = c.l "co" ∧ 80 ≤ c.pc ∧ c.pc ≤ 99) ∨
  (w = "ccpu" ∧ x = c.l "co" ∧ ((83 ≤ c.pc ∧ c.pc ≤ 99) ∨ (110 ≤ c.pc ∧ c.pc ≤ 149))) ∨
  (w = "cnext" ∧ x = c.l "co" ∧
    (c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 99 ∨ c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 132)) ∨
  (w = "crun" ∧ x = c.id)

/-- `Same` from the words read and the lists read. -/
theorem Same.of_reads {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu}
    (h : ∀ w x, reads Q c w x → g' w x = g w x)
    (hme : (84 ≤ c.pc ∧ c.pc ≤ 100) → Q' c.id = Q c.id)
    (hcc : (124 ≤ c.pc ∧ c.pc ≤ 139) → Q' (c.l "cc") = Q (c.l "cc"))
    (hrc : popAt c → (∀ q, c.l "rc" ∉ Q q) → ∀ q, c.l "rc" ∉ Q' q)
    (hco : ((84 ≤ c.pc ∧ c.pc ≤ 99) ∨ c.pc = 131 ∨ c.pc = 133) →
      (∀ q, c.l "co" ∉ Q q) → ∀ q, c.l "co" ∉ Q' q) : Same g g' Q Q' c :=
  { ticks := h _ _ (Or.inl ⟨rfl, rfl⟩)
    crun := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, rfl⟩))))))))))
    head := fun hp => h _ _ (Or.inr (Or.inl ⟨rfl, rfl, hp⟩))
    rcdl := fun hp => h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp⟩)))
    rcnx := fun hp => h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp⟩))))
    rcpop := fun hp =>
      ⟨h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, hp⟩))))),
       h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl, hp⟩))))), hrc hp⟩
    qme := fun hp =>
      ⟨hme hp, fun _ ha => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, hp⟩))))))⟩
    coarm := fun hp =>
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp⟩)))))))
    codl := fun hp =>
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp⟩))))))))
    cocc := fun hp =>
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, hp⟩)))))))))
    conx := fun hp =>
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, hp⟩))))))))))
    coQ := hco
    qcc := hcc }

/-- `Same` across one store to a word the CPU does not read. -/
theorem Same.of_set {g : Store} {Q : Nat → List Nat} {c : Cpu} {w : String} {i v : Nat}
    (h : ¬ reads Q c w i) : Same g (g.set w i v) Q Q c :=
  Same.of_reads (fun w' x hr => by
    rw [Store.set_def]; split
    · rename_i e; exact absurd (e.1 ▸ e.2 ▸ hr) h
    · rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hq => hq) (fun _ hq => hq)

/-- The storing CPU's own facts: carried across its store at the old
pc, then stepped. -/
theorem CpuOK.after_set {g : Store} {Q : Nat → List Nat} {c c' : Cpu} {w : String} {i v : Nat}
    (hk : CpuOK g Q c) (hr : ¬ reads Q c w i)
    (hstep : CpuOK (g.set w i v) Q c → CpuOK (g.set w i v) Q c') : CpuOK (g.set w i v) Q c' :=
  hstep (hk.frame (Same.of_set hr))

/-- The step of a CPU `k` that writes memory. -/
theorem Inv.store {Q Q' : Nat → List Nat} (h : Inv s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hlock : LockInv ({ s with g := g', cpu := upd s.cpu k c' } : Sys n))
    (hown : ∀ x, g' "cown" x = s.g "cown" x)
    (hcpu : CpuOK g' Q' c')
    (hoth : ∀ j, j ≠ k → Same s.g g' Q Q' (s.cpu j))
    (hchain : ∀ c, Chain (Nxt g') (g' "chead" c) (Q' c))
    (hnodup : ∀ c, (Q' c).Nodup)
    (hsorted : ∀ c, SortedBy (g' "dl") (Q' c))
    (hmem : ∀ c x, x ∈ Q' c → g' "armed" x = 1 ∧ g' "ccpu" x = c)
    (harmedOn : ∀ x, g' "armed" x = 1 →
      x ∈ Q' (g' "ccpu" x) ∨ offWin c' x ∨ ∃ j, j ≠ k ∧ offWin (s.cpu j) x)
    (harmed1 : ∀ x, g' "armed" x = 0 ∨ g' "armed" x = 1)
    (hpop : ∀ x, popped c' x →
      popped (s.cpu k) x ∨ (s.g "armed" x = 1 ∧ ¬ setting c' x ∧ ¬ cancelling c' x))
    (hact : ∀ x, acting c' x ↔ acting (s.cpu k) x)
    (harm0 : ∀ x, s.g "armed" x = 0 → g' "armed" x = 0 ∨ acting (s.cpu k) x)
    (hsetk : ∀ x, setting c' x → c'.pc ≤ 83 → g' "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x)
    (hcank : ∀ x, cancelling c' x → cancelDone c' →
      g' "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x) :
    Inv ({ s with g := g', cpu := upd s.cpu k c' } : Sys n) Q' := by
  have hpop' : ∀ j x, popped (upd s.cpu k c' j) x →
      popped (s.cpu j) x ∨ (s.g "armed" x = 1 ∧ ¬ setting c' x ∧ ¬ cancelling c' x) := by
    intro j x hj
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact hpop x hj
    · exact Or.inl (by simpa [upd_ne _ _ _ _ hjk] using hj)
  have hact' : ∀ j x, acting (upd s.cpu k c' j) x ↔ acting (s.cpu j) x := by
    intro j x
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hact x
    · simp [upd_ne _ _ _ _ hjk]
  have harm0' : ∀ j x, j ≠ k → acting (s.cpu j) x → s.g "armed" x = 0 → g' "armed" x = 0 := by
    intro j x hjk hj h0
    rcases harm0 x h0 with h1 | h1
    · exact h1
    · exact absurd (h.claimU j k x hj h1) hjk
  refine
    { ids := fun c => ?_, lock := hlock, cpu := fun c => ?_, chain := hchain, nodup := hnodup,
      sorted := hsorted, mem := hmem, armedOn := fun x hx => ?_, armed01 := harmed1,
      claim := fun x => ?_, claimU := fun a b x ha hb => ?_, cown := fun x => ?_,
      free := fun x hx => ?_, setFresh := fun j x hj hp => ?_, cancDone := fun j x hj hd => ?_ }
  · show (upd s.cpu k c' c).id = c.val
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  · show CpuOK g' Q' (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]; exact (h.cpu c).frame (hoth c hck)
  · rcases harmedOn x hx with hq | hk | ⟨j, hjk, hj⟩
    · exact Or.inl hq
    · exact Or.inr ⟨k, by simpa using hk⟩
    · exact Or.inr ⟨j, by simpa [upd_ne _ _ _ _ hjk] using hj⟩
  · show g' "cown" x = 2 ↔ ∃ j, acting (upd s.cpu k c' j) x
    rw [hown, h.claim x]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, (hact' j x).2 hj⟩, fun ⟨j, hj⟩ => ⟨j, (hact' j x).1 hj⟩⟩
  · exact h.claimU a b x ((hact' a x).1 ha) ((hact' b x).1 hb)
  · show g' "cown" x = 0 ∨ g' "cown" x = 1 ∨ g' "cown" x = 2
    rw [hown]; exact h.cown x
  · have hx' : s.g "cown" x = 0 := by rw [← hown]; exact hx
    refine ⟨?_, fun j hj => ?_⟩
    · rcases harm0 x (h.free x hx').1 with h1 | h1
      · exact h1
      · have := (h.claim x).2 ⟨k, h1⟩; omega
    · rcases hpop' j x hj with h1 | h1
      · exact (h.free x hx').2 j h1
      · have := (h.free x hx').1; omega
  · have hj' : setting (upd s.cpu k c' j) x := hj
    have hp' : (upd s.cpu k c' j).pc ≤ 83 := hp
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hp'
      refine ⟨(hsetk x hj' hp').1, fun i hi => ?_⟩
      rcases hpop' i x hi with h1 | h1
      · exact (hsetk x hj' hp').2 i h1
      · exact h1.2.1 hj'
    · simp only [upd_ne _ _ _ _ hjk] at hj' hp'
      refine ⟨harm0' j x hjk (Or.inl hj') (h.setFresh j x hj' hp').1, fun i hi => ?_⟩
      rcases hpop' i x hi with h1 | h1
      · exact (h.setFresh j x hj' hp').2 i h1
      · have := (h.setFresh j x hj' hp').1; omega
  · have hj' : cancelling (upd s.cpu k c' j) x := hj
    have hd' : cancelDone (upd s.cpu k c' j) := hd
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hd'
      refine ⟨(hcank x hj' hd').1, fun i hi => ?_⟩
      rcases hpop' i x hi with h1 | h1
      · exact (hcank x hj' hd').2 i h1
      · exact h1.2.2 hj'
    · simp only [upd_ne _ _ _ _ hjk] at hj' hd'
      refine ⟨harm0' j x hjk (Or.inr hj') (h.cancDone j x hj' hd').1, fun i hi => ?_⟩
      rcases hpop' i x hi with h1 | h1
      · exact (h.cancDone j x hj' hd').2 i h1
      · have := (h.cancDone j x hj' hd').1; omega

/-! ## The lists across a write that leaves them alone -/

theorem Inv.chain_same {Q : Nat → List Nat} (h : Inv s Q) {g' : Store}
    (hh : ∀ c, g' "chead" c = s.g "chead" c)
    (hnx : ∀ c a, a ∈ Q c → g' "cnext" a = s.g "cnext" a) (c : Nat) :
    Chain (Nxt g') (g' "chead" c) (Q c) := by
  rw [hh]
  exact (h.chain c).mono_on (fun a ha b hr => by unfold Nxt at *; rw [hnx c a ha]; exact hr)

theorem Inv.sorted_same {Q : Nat → List Nat} (h : Inv s Q) {g' : Store}
    (hdl : ∀ c a, a ∈ Q c → g' "dl" a = s.g "dl" a) (c : Nat) : SortedBy (g' "dl") (Q c) := by
  unfold SortedBy
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (h.sorted c)
  rw [hdl c a ha, hdl c b hb]; exact hab

theorem Inv.mem_same {Q : Nat → List Nat} (h : Inv s Q) {g' : Store}
    (ha : ∀ c a, a ∈ Q c → g' "armed" a = s.g "armed" a)
    (hc : ∀ c a, a ∈ Q c → g' "ccpu" a = s.g "ccpu" a) (c x : Nat) (hx : x ∈ Q c) :
    g' "armed" x = 1 ∧ g' "ccpu" x = c := by
  rw [ha c x hx, hc c x hx]; exact h.mem c x hx

/-! ## Whose callout is whose -/

theorem Inv.id_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) :
    (s.cpu j).id ≠ (s.cpu k).id := by
  rw [h.ids j, h.ids k]; exact fun e => hjk (Fin.ext e)

/-- Two CPUs inside lock sections are inside two locks' sections. -/
theorem Inv.lock_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hj : inCrit (s.cpu j)) (hk : inCrit (s.cpu k)) : lq (s.cpu j) ≠ lq (s.cpu k) :=
  fun e => hjk (h.lock.mutex j k hj hk e)

/-- The owner's actor is alone with its callout. -/
theorem Inv.co_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} {x : Nat} (hjk : j ≠ k)
    (hk : acting (s.cpu k) x)
    (hj : (63 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 103) ∨ (108 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 149)) :
    (s.cpu j).l "co" ≠ x := by
  intro e
  refine hjk (h.claimU j k x ?_ hk)
  rcases hj with hj | hj
  · exact Or.inl ⟨e, Or.inr hj⟩
  · exact Or.inr ⟨e, Or.inr hj⟩

/-- The timer thread's callout is its list's head, or popped. -/
theorem Inv.rc_mem {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (hl : rcLive (s.cpu j)) :
    ((s.cpu j).pc ≤ 40 ∧ (s.cpu j).l "rc" ∈ Q (s.cpu j).id) ∨ popped (s.cpu j) ((s.cpu j).l "rc") := by
  have hc := h.cpu j
  by_cases hp : popAt (s.cpu j)
  · right; exact ⟨rfl, hp⟩
  · left
    unfold popAt at hp
    have h1 : 30 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 40 := by unfold rcLive popAt at hl; omega
    have hnz : (s.cpu j).l "rc" ≠ 0 := hc.rcNZ (by unfold rcLive popAt at hl; omega)
    refine ⟨h1.2, ?_⟩
    have := (h.chain (s.cpu j).id).head_mem (by rw [← hc.rcHead h1]; exact hnz)
    rw [hc.rcHead h1]; exact this

/-- A callout on no list that `j` has not popped is not `j`'s. -/
theorem Inv.rc_ne {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) {x : Nat} (hl : rcLive (s.cpu j))
    (hx : ∀ q, x ∉ Q q) (hnp : ¬ popped (s.cpu j) x) : (s.cpu j).l "rc" ≠ x := by
  intro e
  rcases h.rc_mem j hl with ⟨-, hm⟩ | hpj
  · exact hx _ (e ▸ hm)
  · exact hnp (e ▸ hpj)

/-- An unarmed callout is on no list. -/
theorem Inv.unlisted {Q : Nat → List Nat} (h : Inv s Q) {x : Nat} (h0 : s.g "armed" x = 0) :
    ∀ q, x ∉ Q q := fun q hm => by have := (h.mem q x hm).1; omega

/-! ## The shared clauses across a write that leaves `armed` alone -/

/-- An armed callout is on its list or in a window, after a write:
what was armed keeps its cpu word, stays on its list or enters the
writer's window, and the writer's window keeps what it held. -/
theorem Inv.armedOn_of {Q Q' : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (ha : ∀ x, g' "armed" x = 1 → s.g "armed" x = 1 ∨ offWin c' x)
    (hc : ∀ x, s.g "armed" x = 1 → g' "ccpu" x = s.g "ccpu" x)
    (hoff : ∀ x, g' "armed" x = 1 → offWin (s.cpu k) x → offWin c' x ∨ x ∈ Q' (s.g "ccpu" x))
    (hQ : ∀ x, g' "armed" x = 1 → x ∈ Q (s.g "ccpu" x) → x ∈ Q' (s.g "ccpu" x) ∨ offWin c' x)
    (x : Nat) (hx : g' "armed" x = 1) :
    x ∈ Q' (g' "ccpu" x) ∨ offWin c' x ∨ ∃ j, j ≠ k ∧ offWin (s.cpu j) x := by
  rcases ha x hx with h1 | h1
  · rw [hc x h1]
    rcases h.armedOn x h1 with h2 | ⟨j, hj⟩
    · rcases hQ x hx h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · by_cases hjk : j = k
      · subst hjk
        rcases hoff x hx hj with h3 | h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inl h3
      · exact Or.inr (Or.inr ⟨j, hjk, hj⟩)
  · exact Or.inr (Or.inl h1)

theorem Inv.armedOn_same {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (ha : ∀ x, g' "armed" x = s.g "armed" x)
    (hc : ∀ x, s.g "armed" x = 1 → g' "ccpu" x = s.g "ccpu" x)
    (hoff : ∀ x, offWin (s.cpu k) x → offWin c' x) :
    ∀ x, g' "armed" x = 1 → x ∈ Q (g' "ccpu" x) ∨ offWin c' x ∨ ∃ j, j ≠ k ∧ offWin (s.cpu j) x :=
  h.armedOn_of (fun x hx => Or.inl (by rw [← ha]; exact hx)) hc (fun x _ hk => Or.inl (hoff x hk))
    (fun _ _ hq => Or.inl hq)

theorem Inv.setk_same {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (ha : ∀ x, g' "armed" x = s.g "armed" x)
    (hset : ∀ x, setting c' x → c'.pc ≤ 83 → setting (s.cpu k) x ∧ (s.cpu k).pc ≤ 83)
    (x : Nat) (h1 : setting c' x) (h2 : c'.pc ≤ 83) :
    g' "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x := by
  rw [ha]; exact h.setFresh k x (hset x h1 h2).1 (hset x h1 h2).2

theorem Inv.cank_same {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (ha : ∀ x, g' "armed" x = s.g "armed" x)
    (hcan : ∀ x, cancelling c' x → cancelDone c' → cancelling (s.cpu k) x ∧ cancelDone (s.cpu k))
    (x : Nat) (h1 : cancelling c' x) (h2 : cancelDone c') :
    g' "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x := by
  rw [ha]; exact h.cancDone k x (hcan x h1 h2).1 (hcan x h1 h2).2

/-- A callout a timer thread has popped is no other CPU's: not a
set's (it finds its callout unarmed and unpopped, then holds it off
every list with its own cpu word, then has it on its own list), and,
while the popper is still inside its section (to pc 46), not a
cancel's inside the section (the lock is the popper's). Past the
release a cancel may be inside that section with the popped callout:
it is the cancel that waits. -/
theorem Inv.popped_co_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} {x : Nat} (hjk : j ≠ k)
    (hk : popped (s.cpu k) x)
    (hj : (63 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 100) ∨
      ((121 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 145) ∧ (s.cpu k).pc ≤ 46)) :
    (s.cpu j).l "co" ≠ x := by
  intro e
  have hpk := (h.cpu k).pop hk.2
  have hrc : (s.cpu k).l "rc" = x := hk.1
  rw [hrc] at hpk
  have hcj := h.cpu j
  rcases hj with hj | hj
  · by_cases h83 : (s.cpu j).pc ≤ 83
    · exact (h.setFresh j x ⟨e, Or.inr ⟨hj.1, by omega⟩⟩ h83).2 k hk
    · by_cases h98 : (s.cpu j).pc = 98 ∨ (s.cpu j).pc = 100
      · exact hpk.1 _ (e ▸ hcj.sOn h98)
      · have := (hcj.sOff (by omega)).2.1
        rw [e, hpk.2.1] at this
        exact h.id_ne hjk this.symm
  · obtain ⟨hj, hk46⟩ := hj
    have hk41 : 41 ≤ (s.cpu k).pc := by have := hk.2; unfold popAt at this; omega
    have hcc := hcj.cCc (by omega)
    rw [e, hpk.2.1] at hcc
    refine h.lock_ne hjk (Or.inr (Or.inr hj)) (Or.inl ⟨by omega, by omega⟩) ?_
    rw [lq_cc (by omega) (by omega), lq_me (Or.inl (by omega)), hcc]
    exact ((h.cpu k).me (Or.inl ⟨by omega, by omega⟩)).symm

/-! ## The closers for a store -/

/-- The step at pc `hp`, as its post-state. -/
macro "cl_step " hp:ident : tactic =>
  `(tactic| (step_simp $hp progL_eq'
             simp only [progL, List.getElem?_cons_succ, List.getElem?_cons_zero, execInstr, Expr.eval,
               Cond.eval, Ref.eval, Ref.at, $hp:ident]))

set_option hygiene false in
/-- A write's post-state as `Inv.store`'s fifteen goals; the claim
word's and the roles' are tried. -/
macro "cl_goals0 " hp:ident : tactic =>
  `(tactic| (refine Inv.store h k _ _ rfl ?lock ?own ?cpu ?oth ?chain ?nodup ?sorted ?mem ?armedOn
               ?armed01 ?pop ?act ?arm0 ?setk ?cank
             case' own => (intro x; simp [Store.set_def])
             case' pop => cl_roles $hp
             case' act => cl_roles $hp))

set_option hygiene false in
/-- The same, with the lock's goal closed: the write is of no lock
word. -/
macro "cl_goals " hp:ident : tactic =>
  `(tactic| (cl_goals0 $hp
             case' lock =>
               (refine h.lock.local k _ _ (fun q => by simp [Store.set_def])
                  (fun q => by simp [Store.set_def]) ?_ ?_
                · have hl := h.lock.2.1 k
                  simp only [LockCpu, holding, freshSv, inCrit, lq, $hp:ident, upd_apply] at hl ⊢
                  simp at hl ⊢ <;> first | omega | exact hl | simp_all
                · simp [holding, lq, $hp:ident, upd_apply])))

/-- The step at a store: `cl_step`, then `cl_goals`. -/
macro "cl_store " hp:ident : tactic => `(tactic| (cl_step $hp; cl_goals $hp))

set_option hygiene false in
/-- After `cl_store`, for a store that is not of `armed`: the four
clauses that read it. -/
macro "cl_quiet " hp:ident : tactic =>
  `(tactic| (case' armed01 => (intro x; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.armed01 x)
             case' arm0 => (intro x hx; left; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact hx)
             case' setk =>
               (refine h.setk_same (k := k) (fun x => by simp [Store.set_def]) ?_
                cl_roles $hp)
             case' cank =>
               (refine h.cank_same (k := k) (fun x => by simp [Store.set_def]) ?_
                cl_roles $hp)))

set_option hygiene false in
/-- After `cl_store`, for a store of no list's word: the lists, where
`simp` sees that the word is not theirs. -/
macro "cl_nolist" : tactic =>
  `(tactic| (case' chain =>
               try (refine h.chain_same ?_ ?_
                    · intro c; simp [Store.set_def]; done
                    · intro c a _; simp [Store.set_def]; done)
             case' nodup => exact h.nodup
             case' sorted => try (refine h.sorted_same ?_; intro c a _; simp [Store.set_def]; done)
             case' mem =>
               try (refine h.mem_same ?_ ?_
                    · intro c a _; simp [Store.set_def]; done
                    · intro c a _; simp [Store.set_def]; done)))

set_option hygiene false in
/-- CPU `k`'s facts in the context, from a proof `t` of them (over
any memory), simplified at its pc. -/
macro "cl_fields_of " hp:ident t:term : tactic =>
  `(tactic| (have ⟨me, co, co59, dead, pcMax, rcHead, rcNZ, due01, dueP, dueN, due0, rd, now, isDue, nx, pop, run, sA, sNow,
               sDl, sCc, sOff, sPv0, sGo, sWalk, sWalk93, sCuNZ, sGo1, sCd, sLe, sLink, sPvH, sPvM, sOn, cCc,
               cA, cArmed, cGo, cWalk, cWalk138, cPv0, cCuNZ, cFound, cNe, cGo1, cGo0, cNx, cPvH, cPvM, cOff,
               cEnd, cAg, cAg01, cAg1, cA0⟩ := $t
             have hid := h.ids k
             simp only [$hp:ident, cancelDone, popAt, NCO, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
               false_and, and_false, or_false, false_or, true_or, or_true, false_implies, implies_true,
               forall_const, not_false_eq_true, not_true_eq_false, and_self, or_self, reduceCtorEq,
               ne_eq] at me co co59 dead pcMax rcHead rcNZ due01 dueP dueN due0 rd now isDue nx pop run sA sNow sDl sCc sOff sPv0 sGo sWalk sWalk93 sCuNZ sGo1 sCd sLe sLink sPvH sPvM sOn cCc cA cArmed cGo cWalk cWalk138 cPv0 cCuNZ cFound cNe cGo1 cGo0 cNx cPvH cPvM cOff cEnd cAg cAg01 cAg1 cA0))

set_option hygiene false in
/-- The storing CPU's own facts after its store, from its facts over
the new memory at the old pc (`t`); what is not closed is left. -/
macro "cl_cpu " hp:ident : tactic =>
  `(tactic| (intro hk'
             cl_fields_of $hp hk'
             constructor <;> (try cl_clause) <;> (try cl_norm)))

set_option hygiene false in
/-- `cl_cpu` with the stored memory made opaque first: for a store no
fact of the storing CPU is about (and whose index may be a local a
fact equates with a word, which `simp_all` would chase for ever). -/
macro "cl_cpug " hp:ident : tactic =>
  `(tactic| (generalize Store.set _ _ _ _ = g'
             cl_cpu $hp))

/-- What is left of `reads` once the word is known. -/
macro "cl_reads" : tactic =>
  `(tactic| simp only [reads, String.reduceEq, false_and, and_false, false_or, or_false, true_and,
      not_or, not_and, false_implies, implies_true, and_true, not_false_eq_true, and_self])

/-- `cl_clause` for a clause over the stored memory. -/
macro "cl_clause_s" : tactic =>
  `(tactic| (first
      | (intro hh; exfalso; simp only [upd_apply] at hh; omega)
      | omega
      | (simp_all [upd_apply, cancelDone, popAt, NCO, Store.set_def]; done)
      | (simp_all [upd_apply, cancelDone, popAt, NCO, Store.set_def]; omega)
      | (intros; simp_all [upd_apply, cancelDone, popAt, NCO, Store.set_def]; omega)))

set_option hygiene false in
/-- The storing CPU's own facts after a store of a word it reads,
from its facts before. -/
macro "cl_cpu0 " hp:ident : tactic =>
  `(tactic| (cl_fields_of $hp (h.cpu k)
             constructor <;> (try cl_clause_s) <;> (try cl_norm)))

end Time.Callout
