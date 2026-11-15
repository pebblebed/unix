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

/-- The timer thread's `rc` is a callout its facts read. -/
def rcLive (c : Cpu) : Prop := (50 ≤ c.pc ∧ c.pc ≤ 65) ∨ popAt c

/-- Inside the section of the CPU's own list's lock. -/
def ownSec (c : Cpu) : Prop := (27 ≤ c.pc ∧ c.pc ≤ 75) ∨ (100 ≤ c.pc ∧ c.pc ≤ 122)

/-- Inside the cancel's section. -/
def ccSec (c : Cpu) : Prop := 143 ≤ c.pc ∧ c.pc ≤ 165

theorem Cut.cu_mem {L A B : List Nat} {cu : Nat} (h : Cut L cu A B) (hcu : cu ≠ 0) : cu ∈ L := by
  obtain ⟨hl, hc⟩ := h
  have hB : B ≠ [] := by rintro rfl; exact hcu hc
  rw [hl, hc]; exact List.mem_append_right _ (head0_mem hB)

/-- What one CPU's facts read, unchanged from `g`, `Q` to `g'`, `Q'`. -/
structure Same (g g' : Store) (Q Q' : Nat → List Nat) (c : Cpu) : Prop where
  ticks : g' "ticks" c.id = g "ticks" c.id
  crun : g' "crun" c.id = g "crun" c.id
  own : ownSec c → Q' c.id = Q c.id ∧ g' "cmin" c.id = g "cmin" c.id ∧
    g' "cscan" c.id = g "cscan" c.id ∧ g' "chead" c.id = g "chead" c.id ∧
    ∀ a ∈ Q c.id, g' "dl" a = g "dl" a ∧ g' "cprev" a = g "cprev" a ∧ g' "cnext" a = g "cnext" a
  rcdl : rcLive c → g' "dl" (c.l "rc") = g "dl" (c.l "rc")
  rcpop : popAt c → g' "ccpu" (c.l "rc") = g "ccpu" (c.l "rc") ∧
    g' "armed" (c.l "rc") = g "armed" (c.l "rc") ∧ ((∀ q, c.l "rc" ∉ Q q) → ∀ q, c.l "rc" ∉ Q' q)
  coarm : (c.pc = 101 ∨ (118 ≤ c.pc ∧ c.pc ≤ 121) ∨ (144 ≤ c.pc ∧ c.pc ≤ 164)) →
    g' "armed" (c.l "co") = g "armed" (c.l "co")
  codl : (107 ≤ c.pc ∧ c.pc ≤ 121) → g' "dl" (c.l "co") = g "dl" (c.l "co")
  cocc : ((110 ≤ c.pc ∧ c.pc ≤ 121) ∨ (132 ≤ c.pc ∧ c.pc ≤ 169)) →
    g' "ccpu" (c.l "co") = g "ccpu" (c.l "co")
  conx : (116 ≤ c.pc ∧ c.pc ≤ 121) → g' "cnext" (c.l "co") = g "cnext" (c.l "co")
  copv : (117 ≤ c.pc ∧ c.pc ≤ 121) → g' "cprev" (c.l "co") = g "cprev" (c.l "co")
  coQ : ((118 ≤ c.pc ∧ c.pc ≤ 121) ∨ c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) →
    (∀ q, c.l "co" ∉ Q q) → ∀ q, c.l "co" ∉ Q' q
  cc : ccSec c → Q' (c.l "cc") = Q (c.l "cc") ∧ g' "cscan" (c.l "cc") = g "cscan" (c.l "cc") ∧
    ∀ a ∈ Q (c.l "cc"), g' "cprev" a = g "cprev" a ∧ g' "cnext" a = g "cnext" a

theorem HintOK.congr {g g' : Store} {q a : Nat} (hm : g' "cmin" q = g "cmin" q)
    (hd : g' "dl" a = g "dl" a) (h : HintOK g q a) : HintOK g' q a := by
  unfold HintOK at *; rw [hm, hd]; exact h

theorem Gap.congr {g g' : Store} {L : List Nat} {pv nx : Nat}
    (he : ∀ a ∈ L, g' "cprev" a = g "cprev" a) (h : Gap g L pv nx) : Gap g' L pv nx := by
  obtain ⟨A, B, hl, hpv, hnx, hA, hB⟩ := h
  refine ⟨A, B, hl, hpv, hnx, hA.congr (fun x hx => he x (hl ▸ List.mem_append_left _ hx)),
    fun b r e => (hB b r e).congr (fun x hx => he x ?_)⟩
  rw [hl, e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

/-- A CPU's facts survive a write that leaves what they read alone. -/
theorem CpuOK.frame {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hs : Same g g' Q Q' c) : CpuOK g' Q' c := by
  have own := hs.own
  have hcu : ∀ {P : Prop}, scanAt c → c.l "cu" ≠ 0 → (g "dl" (c.l "cu") = g' "dl" (c.l "cu") → P) → P := by
    intro P hsc hnz hP
    obtain ⟨A, B, hcut, -⟩ := h.scan hsc
    exact hP ((own (by unfold scanAt at hsc; unfold ownSec; omega)).2.2.2.2 _ (hcut.cu_mem hnz)).1.symm
  exact
  { h with
    scan := fun hp => by
      obtain ⟨A, B, hcut, hA⟩ := h.scan hp
      obtain ⟨eq, em, -, -, ea⟩ := own (by unfold scanAt at hp; unfold ownSec; omega)
      refine ⟨A, B, eq ▸ hcut, fun a ha => (hA a ha).congr em (ea a ?_).1⟩
      rw [hcut.1]; exact List.mem_append_left _ ha
    cuHead := fun hp => by rw [(own (Or.inl ⟨by omega, by omega⟩)).2.2.2.1]; exact h.cuHead hp
    rd := fun hp => hcu (Or.inr (Or.inl ⟨by omega, by omega⟩)) (h.cuNZ (by omega)) fun e => by
      rw [← e]; exact h.rd hp
    now := fun hp => by rw [hs.ticks]; exact h.now hp
    isDue := fun hp => by
      refine hcu (Or.inr (Or.inl ⟨by omega, by omega⟩)) (h.cuNZ (by omega)) fun e => ?_
      rw [← e, hs.ticks]; exact h.isDue hp
    isDueR := fun hp => by rw [hs.rcdl hp, hs.ticks]; exact h.isDueR hp
    mn40 := fun hp => by rw [(own (Or.inl ⟨by omega, by omega⟩)).2.1]; exact h.mn40 hp
    hintCu := fun hp => by
      obtain ⟨-, em, -, -, -⟩ := own (Or.inl ⟨by omega, by omega⟩)
      exact hcu (Or.inr (Or.inl ⟨by omega, by omega⟩)) (h.cuNZ (by omega)) fun e => (h.hintCu hp).congr em e.symm
    rcOn := fun hp => by rw [(own (Or.inl ⟨by omega, by omega⟩)).1]; exact h.rcOn hp
    pPv := fun hp => by
      rw [((own (Or.inl ⟨by omega, by omega⟩)).2.2.2.2 _ (h.rcOn (by omega))).2.1]; exact h.pPv hp
    pNx := fun hp => by
      rw [((own (Or.inl ⟨by omega, by omega⟩)).2.2.2.2 _ (h.rcOn (by omega))).2.2]; exact h.pNx hp
    pScNe := fun hp => by rw [(own (Or.inl ⟨by omega, by omega⟩)).2.2.1]; exact h.pScNe hp
    pGap := fun hp => by
      obtain ⟨eq, -, -, -, ea⟩ := own (Or.inl ⟨by omega, by omega⟩)
      rw [eq]; exact (h.pGap hp).congr (fun a ha => (ea a ha).2.1)
    pop := fun hp => by
      obtain ⟨e1, e2, e3⟩ := hs.rcpop hp
      obtain ⟨p1, p2, p3, p4⟩ := h.pop hp
      rw [e1, e2]; exact ⟨e3 p1, p2, p3, p4⟩
    run := fun hp h1 => by rw [hs.crun]; exact h.run hp h1
    sAll := fun hp => by
      obtain ⟨eq, em, -, -, ea⟩ := own (Or.inl ⟨by omega, by omega⟩)
      rw [eq]; exact fun a ha => (h.sAll hp a ha).congr em (ea a ha).1
    eMn := fun hp => by rw [(own (Or.inl ⟨by omega, by omega⟩)).2.1]; exact h.eMn hp
    clean := fun hp => by
      obtain ⟨eq, -, -, -, ea⟩ := own (Or.inl ⟨by omega, by omega⟩)
      rw [eq]; exact fun a ha => by rw [(ea a ha).1]; exact h.clean hp a ha
    sA := fun hp => by rw [hs.coarm (by omega)]; exact h.sA hp
    sNow := fun hp => by rw [hs.ticks]; exact h.sNow hp
    sDl := fun hp => by rw [hs.codl hp]; exact h.sDl hp
    sCc := fun hp => by rw [hs.cocc (by omega)]; exact h.sCc hp
    sMn := fun hp => by rw [(own (Or.inr ⟨by omega, by omega⟩)).2.1]; exact h.sMn hp
    sHint := fun hp => by rw [(own (Or.inr ⟨by omega, by omega⟩)).2.1]; exact h.sHint hp
    sCu := fun hp => by rw [(own (Or.inr ⟨by omega, by omega⟩)).2.2.2.1]; exact h.sCu hp
    sLink := fun hp => by rw [hs.conx hp]; exact h.sLink hp
    sPrev0 := fun hp => by rw [hs.copv hp]; exact h.sPrev0 hp
    sOff := fun hp => by
      rw [hs.coarm (by omega), hs.cocc (by omega)]
      exact ⟨(h.sOff hp).1, (h.sOff hp).2.1, hs.coQ (by omega) (h.sOff hp).2.2⟩
    sP := fun hp => by
      obtain ⟨eq, -, -, -, ea⟩ := own (Or.inr ⟨by omega, by omega⟩)
      rw [eq]; exact (h.sP hp).congr (fun a ha => (ea a ha).2.1)
    sOn := fun hp => by rw [(own (Or.inr ⟨by omega, by omega⟩)).1]; exact h.sOn hp
    cCc := fun hp => by rw [hs.cocc (Or.inr hp)]; exact h.cCc hp
    cA := fun hp => by rw [hs.coarm (by omega)]; exact h.cA hp
    cArmed := fun hp => by rw [hs.coarm (by omega)]; exact h.cArmed hp
    cOn := fun hp => by rw [(hs.cc (by unfold ccSec; omega)).1]; exact h.cOn hp
    cPv := fun hp => by
      rw [((hs.cc (by unfold ccSec; omega)).2.2 _ (h.cOn (by omega))).1]; exact h.cPv hp
    cNx := fun hp => by
      rw [((hs.cc (by unfold ccSec; omega)).2.2 _ (h.cOn (by omega))).2]; exact h.cNx hp
    cSc := fun hp => by rw [(hs.cc (by unfold ccSec; omega)).2.1]; exact h.cSc hp
    cScEq := fun hp => by rw [(hs.cc (by unfold ccSec; omega)).2.1]; exact h.cScEq hp
    cScNe := fun hp => by rw [(hs.cc (by unfold ccSec; omega)).2.1]; exact h.cScNe hp
    cGap := fun hp => by
      obtain ⟨eq, -, ea⟩ := hs.cc (by unfold ccSec; omega)
      rw [eq]; exact (h.cGap hp).congr (fun a ha => (ea a ha).1)
    cOff := fun hp => hs.coQ (by omega) (h.cOff hp)
    cA0 := fun hp => by rw [hs.coarm (by omega)]; exact h.cA0 hp }

/-- The words a CPU's facts read, by pc. -/
def reads (Q : Nat → List Nat) (c : Cpu) (w : String) (x : Nat) : Prop :=
  ((w = "ticks" ∨ w = "crun") ∧ x = c.id) ∨
  ((w = "cmin" ∨ w = "cscan" ∨ w = "chead") ∧ x = c.id ∧ ownSec c) ∨
  ((w = "dl" ∨ w = "cprev" ∨ w = "cnext") ∧ x ∈ Q c.id ∧ ownSec c) ∨
  (w = "dl" ∧ x = c.l "rc" ∧ rcLive c) ∨
  ((w = "ccpu" ∨ w = "armed") ∧ x = c.l "rc" ∧ popAt c) ∨
  (w = "armed" ∧ x = c.l "co" ∧
    (c.pc = 101 ∨ (118 ≤ c.pc ∧ c.pc ≤ 121) ∨ (144 ≤ c.pc ∧ c.pc ≤ 164))) ∨
  (w = "dl" ∧ x = c.l "co" ∧ 107 ≤ c.pc ∧ c.pc ≤ 121) ∨
  (w = "ccpu" ∧ x = c.l "co" ∧ ((110 ≤ c.pc ∧ c.pc ≤ 121) ∨ (132 ≤ c.pc ∧ c.pc ≤ 169))) ∨
  (w = "cnext" ∧ x = c.l "co" ∧ 116 ≤ c.pc ∧ c.pc ≤ 121) ∨
  (w = "cprev" ∧ x = c.l "co" ∧ 117 ≤ c.pc ∧ c.pc ≤ 121) ∨
  (w = "cscan" ∧ x = c.l "cc" ∧ ccSec c) ∨
  ((w = "cprev" ∨ w = "cnext") ∧ x ∈ Q (c.l "cc") ∧ ccSec c)

/-- `Same` from the words read and the lists read. -/
theorem Same.of_reads {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu}
    (h : ∀ w x, reads Q c w x → g' w x = g w x)
    (hme : ownSec c → Q' c.id = Q c.id)
    (hcc : ccSec c → Q' (c.l "cc") = Q (c.l "cc"))
    (hrc : popAt c → (∀ q, c.l "rc" ∉ Q q) → ∀ q, c.l "rc" ∉ Q' q)
    (hco : ((118 ≤ c.pc ∧ c.pc ≤ 121) ∨ c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) →
      (∀ q, c.l "co" ∉ Q q) → ∀ q, c.l "co" ∉ Q' q) : Same g g' Q Q' c :=
  { ticks := h _ _ (by simp [reads])
    crun := h _ _ (by simp [reads])
    own := fun hp =>
      ⟨hme hp, h _ _ (by simp [reads, hp]), h _ _ (by simp [reads, hp]), h _ _ (by simp [reads, hp]),
       fun a ha => ⟨h _ _ (by simp [reads, hp, ha]), h _ _ (by simp [reads, hp, ha]),
         h _ _ (by simp [reads, hp, ha])⟩⟩
    rcdl := fun hp => h _ _ (by simp [reads, hp])
    rcpop := fun hp => ⟨h _ _ (by simp [reads, hp]), h _ _ (by simp [reads, hp]), hrc hp⟩
    coarm := fun hp => h _ _ (by simp [reads, hp])
    codl := fun hp => h _ _ (by simp [reads, hp])
    cocc := fun hp => h _ _ (by simp [reads, hp])
    conx := fun hp => h _ _ (by simp [reads, hp])
    copv := fun hp => h _ _ (by simp [reads, hp])
    coQ := hco
    cc := fun hp =>
      ⟨hcc hp, h _ _ (by simp [reads, hp]),
       fun a ha => ⟨h _ _ (by simp [reads, hp, ha]), h _ _ (by simp [reads, hp, ha])⟩⟩ }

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
    (hmem : ∀ c x, x ∈ Q' c → g' "armed" x = 1 ∧ g' "ccpu" x = c)
    (harmedOn : ∀ x, g' "armed" x = 1 →
      x ∈ Q' (g' "ccpu" x) ∨ offWin c' x ∨ ∃ j, j ≠ k ∧ offWin (s.cpu j) x)
    (harmed1 : ∀ x, g' "armed" x = 0 ∨ g' "armed" x = 1)
    (hprev : ∀ q, PrevOK g' 0 (Q' q) ∨ (prevWin c' ∧ lq c' = q) ∨
      ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q)
    (hscan : ∀ q, (scanAt c' → c'.id ≠ q) → (∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q) →
      ∃ A B, Cut (Q' q) (g' "cscan" q) A B ∧
        ∀ a ∈ A, HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a)
    (hmin : ∀ q, g' "cmin" q ≤ NEVER)
    (hpop : ∀ x, popped c' x →
      popped (s.cpu k) x ∨ (s.g "armed" x = 1 ∧ ¬ setting c' x ∧ ¬ cancelling c' x))
    (hact : ∀ x, acting c' x ↔ acting (s.cpu k) x)
    (harm0 : ∀ x, s.g "armed" x = 0 → g' "armed" x = 0 ∨ acting (s.cpu k) x)
    (hsetk : ∀ x, setting c' x → c'.pc ≤ 117 → g' "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x)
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
      mem := hmem, armedOn := fun x hx => ?_, armed01 := harmed1,
      prev := fun q => ?_, scanG := fun q hq => ?_, minLe := hmin,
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
  · rcases hprev q with hq | hk | ⟨j, hjk, hj⟩
    · exact Or.inl hq
    · exact Or.inr ⟨k, by simpa using hk⟩
    · exact Or.inr ⟨j, by simpa [upd_ne _ _ _ _ hjk] using hj⟩
  · obtain ⟨A, B, hcut, hA⟩ := hscan q (by simpa using hq k)
      (fun j hjk hj => by simpa [upd_ne _ _ _ _ hjk] using hq j (by simpa [upd_ne _ _ _ _ hjk] using hj))
    refine ⟨A, B, hcut, fun a ha => ?_⟩
    rcases hA a ha with h1 | h1 | ⟨j, hjk, hj⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, by simpa using h1⟩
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
    have hp' : (upd s.cpu k c' j).pc ≤ 117 := hp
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

theorem Inv.mem_same {Q : Nat → List Nat} (h : Inv s Q) {g' : Store}
    (ha : ∀ c a, a ∈ Q c → g' "armed" a = s.g "armed" a)
    (hc : ∀ c a, a ∈ Q c → g' "ccpu" a = s.g "ccpu" a) (c x : Nat) (hx : x ∈ Q c) :
    g' "armed" x = 1 ∧ g' "ccpu" x = c := by
  rw [ha c x hx, hc c x hx]; exact h.mem c x hx

/-- The back links across a write that leaves the listed ones alone. -/
theorem Inv.prev_same {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (hpv : ∀ c a, a ∈ Q c → g' "cprev" a = s.g "cprev" a)
    (hw : prevWin (s.cpu k) → prevWin c' ∧ lq c' = lq (s.cpu k)) (q : Nat) :
    PrevOK g' 0 (Q q) ∨ (prevWin c' ∧ lq c' = q) ∨ ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q := by
  rcases h.prev q with h1 | ⟨j, hj, hjq⟩
  · exact Or.inl (h1.congr (hpv q))
  · by_cases hjk : j = k
    · subst hjk; exact Or.inr (Or.inl ⟨(hw hj).1, (hw hj).2.trans hjq⟩)
    · exact Or.inr (Or.inr ⟨j, hjk, hj, hjq⟩)

/-- The cursors and the hints across a write that leaves them and the
listed deadlines alone. -/
theorem Inv.scan_same {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu}
    (hid : c'.id = (s.cpu k).id)
    (hsc : ∀ q, g' "cscan" q = s.g "cscan" q) (hmn : ∀ q, g' "cmin" q = s.g "cmin" q)
    (hdl : ∀ c a, a ∈ Q c → g' "dl" a = s.g "dl" a)
    (hs : scanAt (s.cpu k) → scanAt c') (hl : ∀ x, leaving (s.cpu k) x → leaving c' x) (q : Nat)
    (h1 : scanAt c' → c'.id ≠ q) (h2 : ∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q) :
    ∃ A B, Cut (Q q) (g' "cscan" q) A B ∧
      ∀ a ∈ A, HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
  obtain ⟨A, B, hcut, hA⟩ := h.scanG q (fun j hj => by
    by_cases hjk : j = k
    · subst hjk; rw [← hid]; exact h1 (hs hj)
    · exact h2 j hjk hj)
  refine ⟨A, B, by rw [hsc]; exact hcut, fun a ha => ?_⟩
  rcases hA a ha with h3 | ⟨j, hj⟩
  · exact Or.inl (h3.congr (hmn q) (hdl q a (hcut.1 ▸ List.mem_append_left _ ha)))
  · by_cases hjk : j = k
    · subst hjk; exact Or.inr (Or.inl (hl a hj))
    · exact Or.inr (Or.inr ⟨j, hjk, hj⟩)

/-! ## Whose callout is whose -/

theorem Inv.id_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) :
    (s.cpu j).id ≠ (s.cpu k).id := by
  rw [h.ids j, h.ids k]; exact fun e => hjk (Fin.ext e)

/-- Two CPUs inside lock sections are inside two locks' sections. -/
theorem Inv.lock_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hj : inCrit (s.cpu j)) (hk : inCrit (s.cpu k)) : lq (s.cpu j) ≠ lq (s.cpu k) :=
  fun e => hjk (h.lock.mutex j k hj hk e)

theorem Inv.own_lq {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (hj : ownSec (s.cpu j)) :
    inCrit (s.cpu j) ∧ lq (s.cpu j) = (s.cpu j).id := by
  have hme := (h.cpu j).me (by unfold ownSec at hj; omega)
  exact ⟨by unfold ownSec at hj; unfold inCrit; omega,
    (lq_me (by unfold ownSec at hj; omega)).trans hme⟩

theorem Inv.cc_lq {Q : Nat → List Nat} (_h : Inv s Q) (j : Fin n) (hj : ccSec (s.cpu j)) :
    inCrit (s.cpu j) ∧ lq (s.cpu j) = (s.cpu j).l "cc" := by
  unfold ccSec at hj
  exact ⟨by unfold inCrit; omega, lq_cc (by omega) (by omega)⟩

/-- Another CPU inside its own list's section: not the list of the
lock `k` is inside. -/
theorem Inv.own_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) (hj : ownSec (s.cpu j)) : (s.cpu j).id ≠ lq (s.cpu k) := by
  obtain ⟨hc, hq⟩ := h.own_lq j hj
  exact fun e => h.lock_ne hjk hc hk (hq.trans e)

theorem Inv.cc_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) (hj : ccSec (s.cpu j)) : (s.cpu j).l "cc" ≠ lq (s.cpu k) := by
  obtain ⟨hc, hq⟩ := h.cc_lq j hj
  exact fun e => h.lock_ne hjk hc hk (hq.trans e)

/-- A callout is on one list. -/
theorem Inv.list_of {Q : Nat → List Nat} (h : Inv s Q) {x q q' : Nat} (hx : x ∈ Q q) (hx' : x ∈ Q q') :
    q = q' := (h.mem q x hx).2.symm.trans (h.mem q' x hx').2

/-- A callout on the list whose lock `k` is inside is on no list
another CPU's facts read. -/
theorem Inv.listed_not_read {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) {x : Nat} (hx : x ∈ Q (lq (s.cpu k))) :
    (ownSec (s.cpu j) → x ∉ Q (s.cpu j).id) ∧ (ccSec (s.cpu j) → x ∉ Q ((s.cpu j).l "cc")) :=
  ⟨fun hj hm => h.own_ne hjk hk hj (h.list_of hm hx),
   fun hj hm => h.cc_ne hjk hk hj (h.list_of hm hx)⟩

/-- The owner's actor is alone with its callout. -/
theorem Inv.co_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} {x : Nat} (hjk : j ≠ k)
    (hk : acting (s.cpu k) x)
    (hj : (90 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 125) ∨ (130 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 169)) :
    (s.cpu j).l "co" ≠ x := by
  intro e
  refine hjk (h.claimU j k x ?_ hk)
  rcases hj with hj | hj
  · exact Or.inl ⟨e, Or.inr hj⟩
  · exact Or.inr ⟨e, Or.inr hj⟩

/-- The timer thread's callout is on its list, or popped. -/
theorem Inv.rc_mem {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (hl : rcLive (s.cpu j)) :
    ((s.cpu j).pc ≤ 56 ∧ (s.cpu j).l "rc" ∈ Q (s.cpu j).id) ∨ popped (s.cpu j) ((s.cpu j).l "rc") := by
  by_cases hp : popAt (s.cpu j)
  · right; exact ⟨rfl, hp⟩
  · left
    have h1 : (50 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 54) ∨ (s.cpu j).pc = 56 := by
      unfold rcLive at hl; unfold popAt at hp hl; omega
    exact ⟨by omega, (h.cpu j).rcOn h1⟩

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

/-- An unlink at the end of its list leaves the back links right. -/
theorem Inv.gap_nil {Q : Nat → List Nat} (h : Inv s Q) {q pv nx : Nat} (hg : Gap s.g (Q q) pv nx)
    (hnx : nx = 0) : PrevOK s.g 0 (Q q) := by
  obtain ⟨A, B, hQ, -, hn, hcut⟩ := hg
  rw [hQ]
  cases B with
  | nil => exact hcut.nil
  | cons b r =>
    exfalso
    have := (h.chain q).mem_ne_zero (a := b) (by rw [hQ]; simp)
    simp only [head0] at hn; omega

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
    (hset : ∀ x, setting c' x → c'.pc ≤ 117 → setting (s.cpu k) x ∧ (s.cpu k).pc ≤ 117)
    (x : Nat) (h1 : setting c' x) (h2 : c'.pc ≤ 117) :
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
while the popper is still inside its section (to pc 65), not a
cancel's inside the section (the lock is the popper's). Past the
release a cancel may be inside that section with the popped callout:
it is the cancel that waits. -/
theorem Inv.popped_co_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} {x : Nat} (hjk : j ≠ k)
    (hk : popped (s.cpu k) x)
    (hj : (90 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 122) ∨
      ((143 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 165) ∧ (s.cpu k).pc ≤ 65)) :
    (s.cpu j).l "co" ≠ x := by
  intro e
  have hpk := (h.cpu k).pop hk.2
  have hrc : (s.cpu k).l "rc" = x := hk.1
  rw [hrc] at hpk
  have hcj := h.cpu j
  rcases hj with hj | hj
  · by_cases h117 : (s.cpu j).pc ≤ 117
    · exact (h.setFresh j x ⟨e, Or.inr ⟨hj.1, by omega⟩⟩ h117).2 k hk
    · by_cases h122 : (s.cpu j).pc = 122
      · exact hpk.1 _ (e ▸ hcj.sOn h122)
      · have := (hcj.sOff (by omega)).2.1
        rw [e, hpk.2.1] at this
        exact h.id_ne hjk this.symm
  · obtain ⟨hj, hk65⟩ := hj
    have hk55 : 55 ≤ (s.cpu k).pc := by have := hk.2; unfold popAt at this; omega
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
/-- A write's post-state as `Inv.store`'s seventeen goals; the claim
word's and the roles' are tried. -/
macro "cl_goals0 " hp:ident : tactic =>
  `(tactic| (refine Inv.store h k _ _ rfl ?lock ?own ?cpu ?oth ?chain ?nodup ?mem ?armedOn
               ?armed01 ?prev ?scanG ?minLe ?pop ?act ?arm0 ?setk ?cank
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
             case' mem =>
               try (refine h.mem_same ?_ ?_
                    · intro c a _; simp [Store.set_def]; done
                    · intro c a _; simp [Store.set_def]; done)
             case' minLe => try (intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q)))

set_option hygiene false in
/-- CPU `k`'s facts in the context, from a proof `t` of them (over
any memory), simplified at its pc. -/
macro "cl_fields_of " hp:ident t:term : tactic =>
  `(tactic| (have ⟨me, co, co86, dead, pcMax, due01, scan, cuHead, cuNZ, due0, rd, now, isDue, isDueR, mn40, low41, hintCu,
               rcCu, rcOn, pPv, pNx, pScNe, pHead, pMid, pGap, pNxNZ, dueP, dueN, pop, run, sAll, eMn, clean,
               sA, sNow, sDl, sCc, sMn, sLow, sHint, sCu, sLink, sPrev0, sOff, sCuNZ, sP, sOn, cCc, cA, cArmed,
               cOn, cPv, cNx, cSc, cScEq, cScNe, cPvH, cPvM, cGap, cNxNZ, cOff, cAg, cAg01, cAg1, cA0⟩ := $t
             have hid := h.ids k
             simp only [$hp:ident, cancelDone, popAt, scanAt, NCO, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
               false_and, and_false, or_false, false_or, true_or, or_true, false_implies, implies_true,
               forall_const, not_false_eq_true, not_true_eq_false, and_self, or_self, reduceCtorEq,
               ne_eq] at me co co86 dead pcMax due01 scan cuHead cuNZ due0 rd now isDue isDueR mn40 low41 hintCu rcCu rcOn pPv pNx pScNe pHead pMid pGap pNxNZ dueP dueN pop run sAll eMn clean sA sNow sDl sCc sMn sLow sHint sCu sLink sPrev0 sOff sCuNZ sP sOn cCc cA cArmed cOn cPv cNx cSc cScEq cScNe cPvH cPvM cGap cNxNZ cOff cAg cAg01 cAg1 cA0))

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
      | (simp_all [upd_apply, cancelDone, popAt, scanAt, NCO, Store.set_def]; done)
      | (simp_all [upd_apply, cancelDone, popAt, scanAt, NCO, Store.set_def]; omega)
      | (intros; simp_all [upd_apply, cancelDone, popAt, scanAt, NCO, Store.set_def]; omega)))

set_option hygiene false in
/-- The storing CPU's own facts after a store of a word it reads,
from its facts before. -/
macro "cl_cpu0 " hp:ident : tactic =>
  `(tactic| (cl_fields_of $hp (h.cpu k)
             constructor <;> (try cl_clause_s) <;> (try cl_norm)))

set_option hygiene false in
/-- After `cl_store`, for a store of no back link, cursor, hint or
deadline: the three clauses that read them. -/
macro "cl_noscan " hp:ident : tactic =>
  `(tactic| (case' prev =>
               (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_
                cl_role0 $hp)
             case' scanG =>
               (refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def])
                  (fun q => by simp [Store.set_def]) (fun c a _ => by simp [Store.set_def]) ?_ ?_
                · cl_role0 $hp
                · cl_roles $hp)))

end Time.Callout
