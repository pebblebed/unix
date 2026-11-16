-- Copyright 2026 Pebblebed Management Company, LLC.
import files.epoll
import model.Cut
import model.TSO

/-!
# files/epoll_inv.lean

The epoll's program (files/epoll.lean): its invariant, the step
theorem, and what they say of a run. files/epoll_sim.py checks these
clauses' consequences on executions, and two that are not proved
here (below).

The invariant `Inv`:

* each CPU's facts at its pc (`CpuOK`). The lock's: a holder's lock
  is its epoll's and the owner word names it (`holdsH`, `holdsT`).
  The search's, in epoll_ctl under the lock: with no slot found
  (`hit` is EPOLL_WATCH_MAX) no slot in use below the cursor is for
  the descriptor and the caller's serial (`nm`, `nmW`); a slot found
  is in use and for both (`hitv`); the free slot kept is not in use
  (`frv`). The
  scan's: its slot index is below EPOLL_WATCH_MAX (`jb`); what it
  reports it found ready by its probe, the descriptor still naming
  the registered file (`idp`, `mn`), and an edge-triggered one armed
  or at another generation (`edg`); a slot it clears is stale and
  the registration its first look saw (`stl`, `ii0`); its copy is
  of event `cnt` below `max` (`cm`, `qv`);
* `nodup`: no two slots in use of one epoll are for one descriptor
  and serial (e4: a registration is keyed by both, and one
  descriptor can have a stale one beside another).

Proved of every reachable state (`Inv_reach`), whence:

* `epoll_mutex`: two CPUs inside sections of one epoll's lock are
  one CPU;
* `list_nodup`: a descriptor and serial have at most one
  registration in an epoll, so EEXIST, ENOENT and a DEL speak of the
  one slot;
* `slot_in_bounds`: every access to a slot is at an index below
  EPOLL_WATCH_MAX (the C's `ep->slot[j]` is inside the array);
* `report_sound`, `stale_only`, `copy_in_range`: the scan's facts
  above, at the pcs where it reports, clears and copies;
* `epoll_tso`: every state an x86-TSO run reaches is one a
  sequentially consistent run reaches, every store buffer empty: the
  program has no plain store (`prog_storeFree`).

No lost wakeup for a waiter is files/epoll_wake.lean's (e1's, and
e2's for every slot, the generation's clause included, with the
recorded generation's bounds). Not proved, and what stands in: at
most one report of an edge-triggered registration an event on one
CPU is files/epoll_sim.py's `edge`, on executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Epoll
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- Inside a section of the lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop :=
  p = 50 ∨ (53 ≤ p ∧ p ≤ 100) ∨ p = 127 ∨ (130 ≤ p ∧ p ≤ 134) ∨ p = 148 ∨ (151 ≤ p ∧ p ≤ 175) ∨
    p = 192 ∨ (195 ≤ p ∧ p ≤ 196)
/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 49 ∨ p = 126 ∨ p = 147 ∨ p = 191
abbrev meP (p : Nat) : Prop :=
  (46 ≤ p ∧ p ≤ 52) ∨ (123 ≤ p ∧ p ≤ 129) ∨ (144 ≤ p ∧ p ≤ 150) ∨ (188 ≤ p ∧ p ≤ 194)
abbrev selfP (p : Nat) : Prop :=
  (47 ≤ p ∧ p ≤ 52) ∨ (124 ≤ p ∧ p ≤ 129) ∨ (145 ≤ p ∧ p ≤ 150) ∨ (189 ≤ p ∧ p ≤ 194)
abbrev lpP (p : Nat) : Prop :=
  (45 ≤ p ∧ p ≤ 52) ∨ (122 ≤ p ∧ p ≤ 129) ∨ (143 ≤ p ∧ p ≤ 150) ∨ (187 ≤ p ∧ p ≤ 194)

/-- This CPU's thread owns its lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- Slot `j` of the CPU's epoll. -/
abbrev sa (c : Cpu) (j : Nat) : Nat := c.l "ep" * 64 + j

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = c.l "ep"
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  jb     : (57 ≤ c.pc ∧ c.pc ≤ 68) ∨ (120 ≤ c.pc ∧ c.pc ≤ 200) → c.l "j" < 64
  jle    : 56 ≤ c.pc ∧ c.pc ≤ 69 → c.l "j" ≤ 64
  j0     : 54 ≤ c.pc ∧ c.pc ≤ 55 → c.l "j" = 0
  h0     : c.pc = 55 → c.l "hit" = 64
  hn     : c.pc = 91 → c.l "hit" ≠ 64
  uv     : c.pc = 58 → c.l "u" = g "used" (sa c (c.l "j"))
  un     : 59 ≤ c.pc ∧ c.pc ≤ 62 → g "used" (sa c (c.l "j")) ≠ 0
  fv     : 60 ≤ c.pc ∧ c.pc ≤ 61 → c.l "f" = g "sfd" (sa c (c.l "j"))
  fiv    : c.pc = 61 → c.l "fi" = g "sid" (sa c (c.l "j"))
  fe     : c.pc = 62 → g "sfd" (sa c (c.l "j")) = c.l "fd" ∧ g "sid" (sa c (c.l "j")) = c.l "id"
  uz     : 65 ≤ c.pc ∧ c.pc ≤ 66 → g "used" (sa c (c.l "j")) = 0
  nmj    : 63 ≤ c.pc ∧ c.pc ≤ 68 → c.l "hit" = 64 → g "used" (sa c (c.l "j")) ≠ 0 →
             g "sfd" (sa c (c.l "j")) ≠ c.l "fd" ∨ g "sid" (sa c (c.l "j")) ≠ c.l "id"
  nm     : 56 ≤ c.pc ∧ c.pc ≤ 69 → c.l "hit" = 64 →
             ∀ j', j' < c.l "j" → g "used" (sa c j') ≠ 0 →
               g "sfd" (sa c j') ≠ c.l "fd" ∨ g "sid" (sa c j') ≠ c.l "id"
  nmW    : 70 ≤ c.pc ∧ c.pc ≤ 85 → c.l "hit" = 64 →
             ∀ j', j' < 64 → g "used" (sa c j') ≠ 0 →
               g "sfd" (sa c j') ≠ c.l "fd" ∨ g "sid" (sa c j') ≠ c.l "id"
  hitv   : 56 ≤ c.pc ∧ c.pc ≤ 98 → c.l "hit" ≠ 64 →
             c.l "hit" < 64 ∧ g "used" (sa c (c.l "hit")) ≠ 0 ∧ g "sfd" (sa c (c.l "hit")) = c.l "fd" ∧
               g "sid" (sa c (c.l "hit")) = c.l "id"
  jh     : 92 ≤ c.pc ∧ c.pc ≤ 98 → c.l "j" = c.l "hit" ∧ c.l "j" < 64
  frv    : 56 ≤ c.pc ∧ c.pc ≤ 85 → c.l "fr" ≠ 64 →
             c.l "fr" < 64 ∧ g "used" (sa c (c.l "fr")) = 0
  hW     : 74 ≤ c.pc ∧ c.pc ≤ 85 → c.l "hit" = 64
  frn    : c.pc = 77 → c.l "fr" ≠ 64
  jf     : 78 ≤ c.pc ∧ c.pc ≤ 85 → c.l "j" = c.l "fr" ∧ c.l "j" < 64
  sfv    : 79 ≤ c.pc ∧ c.pc ≤ 85 → g "sfd" (sa c (c.l "j")) = c.l "fd"
  siv    : 80 ≤ c.pc ∧ c.pc ≤ 85 → g "sid" (sa c (c.l "j")) = c.l "id"
  stl    : c.pc = 157 → c.l "id" ≠ c.l "pid"
  ii0    : 156 ≤ c.pc ∧ c.pc ≤ 157 → c.l "id" = c.l "id0"
  idp    : 159 ≤ c.pc ∧ c.pc ≤ 171 → c.l "id" = c.l "pid"
  mn     : 160 ≤ c.pc ∧ c.pc ≤ 171 → c.l "m" ≠ 0
  edg    : 164 ≤ c.pc ∧ c.pc ≤ 171 → c.l "et" = 0 ∨ c.l "a" ≠ 0 ∨ c.l "g" ≠ c.l "pgen"
  cm     : (119 ≤ c.pc ∧ c.pc ≤ 178) ∨ (181 ≤ c.pc ∧ c.pc ≤ 183) → c.l "cnt" < c.l "max"
  qv     : c.pc = 183 → c.l "q" = c.l "p" + 12 * c.l "cnt"

/-- No two slots in use of one epoll are for one descriptor and
serial (e4; one descriptor can have two, a stale one beside another). -/
def NoDup (g : Store) : Prop :=
  ∀ ep j1 j2, j1 < 64 → j2 < 64 → j1 ≠ j2 → g "used" (ep * 64 + j1) ≠ 0 →
    g "used" (ep * 64 + j2) ≠ 0 →
      g "sfd" (ep * 64 + j1) ≠ g "sfd" (ep * 64 + j2) ∨ g "sid" (ep * 64 + j1) ≠ g "sid" (ep * 64 + j2)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  cpu   : ∀ c, CpuOK s.g (s.cpu c)
  nodup : NoDup s.g

/-- Two holders of one lock are one CPU. -/
theorem mutex_l {s : Sys n} (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c))
    (hc' : holding (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have h1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
    rcases hc with hc | ⟨hc, ho⟩
    · exact (h.cpu c).holdsH hc
    · exact (h.cpu c).holdsT hc ho
  have h2 : s.g "owner" ((s.cpu c').l "l") = (s.cpu c').id + 1 := by
    rcases hc' with hc' | ⟨hc', ho⟩
    · exact (h.cpu c').holdsH hc'
    · exact (h.cpu c').holdsT hc' ho
  rw [hl, h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-- The words another CPU's clauses read are left as they were: its
`current` word, its lock's owner word while it holds, and, while it
is in epoll_ctl's section, its epoll's `used`, `sfd` and `sid`. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hsl : 56 ≤ c.pc ∧ c.pc ≤ 98 → ∀ j', j' < 64 →
      g' "used" (sa c j') = g "used" (sa c j') ∧ g' "sfd" (sa c j') = g "sfd" (sa c j') ∧
        g' "sid" (sa c j') = g "sid" (sa c j')) :
    CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lp := h.lp
  holdsH := fun hh => by rw [hown (Or.inl hh)]; exact h.holdsH hh
  holdsT := fun hh ho => by rw [hown (Or.inr ⟨hh, ho⟩)]; exact h.holdsT hh ho
  jb := h.jb
  jle := h.jle
  j0 := h.j0
  h0 := h.h0
  hn := h.hn
  uv := fun hp => by
    rw [(hsl (by omega) _ (h.jb (by omega))).1]; exact h.uv hp
  un := fun hp => by
    rw [(hsl (by omega) _ (h.jb (by omega))).1]; exact h.un hp
  fv := fun hp => by
    rw [(hsl (by omega) _ (h.jb (by omega))).2.1]; exact h.fv hp
  fiv := fun hp => by
    rw [(hsl (by omega) _ (h.jb (by omega))).2.2]; exact h.fiv hp
  fe := fun hp => by
    have e := hsl (by omega) _ (h.jb (by omega))
    rw [e.2.1, e.2.2]; exact h.fe hp
  uz := fun hp => by
    rw [(hsl (by omega) _ (h.jb (by omega))).1]; exact h.uz hp
  nmj := fun hp hh => by
    have e := hsl (by omega) _ (h.jb (Or.inl (by omega)))
    rw [e.1, e.2.1, e.2.2]; exact h.nmj hp hh
  nm := fun hp hh j' hj' => by
    have hjl : j' < 64 := by
      have := h.jle hp; omega
    have e := hsl (by omega) _ hjl
    rw [e.1, e.2.1, e.2.2]; exact h.nm hp hh j' hj'
  nmW := fun hp hh j' hj' => by
    have e := hsl (by omega) _ hj'
    rw [e.1, e.2.1, e.2.2]; exact h.nmW hp hh j' hj'
  hitv := fun hp hh => by
    obtain ⟨h1, h2, h3, h4⟩ := h.hitv hp hh
    have e := hsl (by omega) _ h1
    rw [e.1, e.2.1, e.2.2]; exact ⟨h1, h2, h3, h4⟩
  jh := h.jh
  frv := fun hp hh => by
    obtain ⟨h1, h2⟩ := h.frv hp hh
    rw [(hsl (by omega) _ h1).1]; exact ⟨h1, h2⟩
  hW := h.hW
  frn := h.frn
  jf := h.jf
  sfv := fun hp => by
    rw [(hsl (by omega) _ (h.jf (by omega)).2).2.1]; exact h.sfv hp
  siv := fun hp => by
    rw [(hsl (by omega) _ (h.jf (by omega)).2).2.2]; exact h.siv hp
  stl := h.stl
  ii0 := h.ii0
  idp := h.idp
  mn := h.mn
  edg := h.edg
  cm := h.cm
  qv := h.qv

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step that writes none of the words the invariant reads. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hcur : ∀ i, g' "current" i = s.g "current" i)
    (hown : ∀ i, g' "owner" i = s.g "owner" i)
    (hus : ∀ i, g' "used" i = s.g "used" i)
    (hsf : ∀ i, g' "sfd" i = s.g "sfd" i)
    (hsi : ∀ i, g' "sid" i = s.g "sid" i)
    (hk : CpuOK g' c') : Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa using hk
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (hcur _) (fun _ => hown _) (fun _ j' _ => ⟨hus _, hsf _, hsi _⟩)
  · intro ep j1 j2 h1 h2 h12
    simp only [hus, hsf, hsi]
    exact h.nodup ep j1 j2 h1 h2 h12

/-- A holder's store to a `used`, `sfd` or `sid` word of a slot of
its epoll: no other CPU's clause reads it. -/
theorem Inv.slotw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String)
    (hw : w = "used" ∨ w = "sfd" ∨ w = "sid") (x : Nat) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc) (hj : (s.cpu k).l "j" < 64)
    (hD : NoDup (s.g.set w (sa (s.cpu k) ((s.cpu k).l "j")) x))
    (hk : CpuOK (s.g.set w (sa (s.cpu k) ((s.cpu k).l "j")) x) c') :
    Inv { g := s.g.set w (sa (s.cpu k) ((s.cpu k).l "j")) x, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hwc : w ≠ "current" ∧ w ≠ "owner" := by rcases hw with rfl | rfl | rfl <;> decide
  refine ⟨ids_upd' h k c' hid, fun c => ?_, hD⟩
  by_cases hck : c = k
  · subst hck; simpa using hk
  · simp only [upd_ne _ _ _ _ hck]
    refine (h.cpu c).frame ?_ (fun _ => ?_) (fun hp j' hj' => ?_)
    · simp [Store.set_def, Ne.symm hwc.1]
    · simp [Store.set_def, Ne.symm hwc.2]
    · have hne : sa (s.cpu c) j' ≠ sa (s.cpu k) ((s.cpu k).l "j") := by
        intro e
        have hep : (s.cpu c).l "ep" = (s.cpu k).l "ep" := by simp only [sa] at e; omega
        have hlc := (h.cpu c).lp (Or.inr (Or.inr (Or.inl (by omega))))
        have hlk := (h.cpu k).lp (Or.inr hh)
        exact hck (mutex_l h c k (Or.inl (Or.inr (Or.inl (by omega)))) (Or.inl hh)
          (by rw [hlc, hlk, hep]))
      simp [Store.set_def, hne]

/-- An acquire's exchange that finds the lock free. -/
theorem Inv.acq {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hfree : s.g "owner" ((s.cpu k).l "l") = 0)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) c') :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"), cpu := upd s.cpu k c',
          ctx := s.ctx } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa using hk
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => ?_) (fun _ _ _ => by simp [Store.set_def])
      have h1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
        rcases hc with hc | ⟨hc, ho⟩
        · exact (h.cpu c).holdsH hc
        · exact (h.cpu c).holdsT hc ho
      have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := by
        intro e; rw [e, hfree] at h1; omega
      simp [Store.set_def, hne]
  · intro ep j1 j2 h1 h2 h12
    simpa [Store.set_def] using h.nodup ep j1 j2 h1 h2 h12

/-- A release. -/
theorem Inv.rel {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") 0) c') :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa using hk
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => ?_) (fun _ _ _ => by simp [Store.set_def])
      have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => hck (mutex_l h c k hc (Or.inl hh) e)
      simp [Store.set_def, hne]
  · intro ep j1 j2 h1 h2 h12
    simpa [Store.set_def] using h.nodup ep j1 j2 h1 h2 h12

theorem NoDup.clear {g : Store} (h : NoDup g) (a : Nat) : NoDup (g.set "used" a 0) := by
  intro ep j1 j2 h1 h2 h12 hu1 hu2
  simp only [Store.set_def] at hu1 hu2 ⊢
  have e1 : g "used" (ep * 64 + j1) ≠ 0 := by
    intro e; split at hu1 <;> simp_all
  have e2 : g "used" (ep * 64 + j2) ≠ 0 := by
    intro e; split at hu2 <;> simp_all
  simpa using h ep j1 j2 h1 h2 h12 e1 e2

theorem NoDup.w_unused {g : Store} (h : NoDup g) (w : String) (hw : w = "sfd" ∨ w = "sid")
    (a x : Nat) (hu : g "used" a = 0) : NoDup (g.set w a x) := by
  have hwu : "used" ≠ w := by rcases hw with rfl | rfl <;> decide
  intro ep j1 j2 h1 h2 h12 hu1 hu2
  have hu1' : g "used" (ep * 64 + j1) ≠ 0 := by simpa [Store.set_def, hwu] using hu1
  have hu2' : g "used" (ep * 64 + j2) ≠ 0 := by simpa [Store.set_def, hwu] using hu2
  have e1 : ep * 64 + j1 ≠ a := fun e => hu1' (e ▸ hu)
  have e2 : ep * 64 + j2 ≠ a := fun e => hu2' (e ▸ hu)
  simpa [Store.set_def, e1, e2] using h ep j1 j2 h1 h2 h12 hu1' hu2'

theorem NoDup.add {g : Store} (h : NoDup g) (ep j : Nat) (hj : j < 64)
    (hne : ∀ j', j' < 64 → g "used" (ep * 64 + j') ≠ 0 →
      g "sfd" (ep * 64 + j') ≠ g "sfd" (ep * 64 + j) ∨ g "sid" (ep * 64 + j') ≠ g "sid" (ep * 64 + j)) :
    NoDup (g.set "used" (ep * 64 + j) 1) := by
  intro ep' j1 j2 h1 h2 h12 hu1 hu2
  simp only [Store.set_def] at hu1 hu2 ⊢
  simp only [String.reduceEq, false_and, ite_false]
  by_cases a1 : ep' * 64 + j1 = ep * 64 + j <;> by_cases a2 : ep' * 64 + j2 = ep * 64 + j
  · omega
  · have he : ep' = ep := by omega
    subst he
    have hj1 : j1 = j := by omega
    subst hj1
    simp only [a2, and_false, ite_false] at hu2
    exact (hne j2 h2 hu2).imp Ne.symm Ne.symm
  · have he : ep' = ep := by omega
    subst he
    have hj2 : j2 = j := by omega
    subst hj2
    simp only [a1, and_false, ite_false] at hu1
    exact hne j1 h1 hu1
  · simp only [a1, a2, and_false, ite_false] at hu1 hu2
    exact h ep' j1 j2 h1 h2 h12 hu1 hu2

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, ?_⟩
  · constructor <;> simp [init, heldP, testP, meP, selfP, lpP]
  · intro ep j1 j2 _ _ _ hu; simp [init] at hu

/-! ## The step theorem -/

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_jb, c_jle, c_j0, c_h0, c_hn, c_uv, c_un, c_fv, c_fiv, c_fe, c_uz, c_nmj, c_nm, c_nmW, c_hitv, c_jh, c_frv, c_hW, c_frn, c_jf, c_sfv, c_siv, c_stl, c_ii0, c_idp, c_mn, c_edg, c_cm, c_qv⟩ := hk
             cut_clauses [$hp:ident, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, sa,
               Nat.reduceAdd, Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
macro "efr" : tactic =>
  `(tactic| first | (intro i; rfl) | (intro i; simp [Store.set_def]; done))

set_option hygiene false in
/-- An instruction that writes none of the words the invariant reads. -/
macro "eloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
             · efr
             · efr
             · efr
             · efr
             · efr
             · ecl $hp))

set_option hygiene false in
/-- A branch. -/
macro "ebr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             (refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
              ecl $hp)))

set_option hygiene false in
/-- An acquire's exchange. -/
macro "eacq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               refine Inv.acq h k _ rfl hc ?_
               ecl $hp
             · simp only [hc, ite_false]
               refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
               ecl $hp))

set_option hygiene false in
/-- A release. -/
macro "erel " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.rel h k _ rfl (by simp [heldP, $hp:ident]) ?_
             ecl $hp))

set_option hygiene false in
/-- pc 0: a CPU names its thread. -/
macro "eboot " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_⟩
             · by_cases hck : c = k
               · subst hck
                 simp only [upd_same]
                 constructor <;> simp [$hp:ident, heldP, testP, meP, selfP, lpP, Store.set_def]
               · simp only [upd_ne _ _ _ _ hck]
                 refine (h.cpu c).frame ?_ (fun _ => ?_) (fun _ _ _ => ?_)
                 · simp [Store.set_def, id_ne h hck]
                 · simp [Store.set_def]
                 · simp [Store.set_def]
             · intro ep j1 j2 h1 h2 h12
               simpa [Store.set_def] using h.nodup ep j1 j2 h1 h2 h12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 233 with hp
  · eboot hp      -- 0
  · eloc hp      -- 1
  · ebr hp      -- 2
  · eloc hp      -- 3
  · eloc hp      -- 4
  · eloc hp      -- 5
  · ebr hp      -- 6
  · ebr hp      -- 7
  · eloc hp      -- 8
  · ebr hp      -- 9
  · eloc hp      -- 10
  · ebr hp      -- 11
  · eloc hp      -- 12
  · eloc hp      -- 13
  · eloc hp      -- 14
  · eloc hp      -- 15
  · eloc hp      -- 16
  · eloc hp      -- 17
  · eloc hp      -- 18
  · ebr hp      -- 19
  · eloc hp      -- 20
  · ebr hp      -- 21
  · eloc hp      -- 22
  · eloc hp      -- 23
  · eloc hp      -- 24
  · ebr hp      -- 25
  · eloc hp      -- 26
  · eloc hp      -- 27
  · ebr hp      -- 28
  · eloc hp      -- 29
  · ebr hp      -- 30
  · eloc hp      -- 31
  · step_simp hp prog_eq
    by_cases hc : s.g "ftab" ((s.cpu k).l "tfd") = 0
    · simp only [hc, ite_true]
      refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · efr
      · efr
      · efr
      · efr
      · efr
      · ecl hp
    · simp only [hc, ite_false]
      refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      ecl hp      -- 32
  · eloc hp      -- 33
  · eloc hp      -- 34
  · ebr hp      -- 35
  · eloc hp      -- 36
  · eloc hp      -- 37
  · ebr hp      -- 38
  · eloc hp      -- 39
  · eloc hp      -- 40
  · eloc hp      -- 41
  · eloc hp      -- 42
  · ebr hp      -- 43
  · eloc hp      -- 44
  · eloc hp      -- 45
  · eloc hp      -- 46
  · ebr hp      -- 47
  · eacq hp      -- 48
  · ebr hp      -- 49
  · eloc hp      -- 50
  · eloc hp      -- 51
  · eloc hp      -- 52
  · eloc hp      -- 53
  · eloc hp      -- 54
  · eloc hp      -- 55
  · step_simp hp prog_eq
    split <;> rename_i hc <;>
      (first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx))) <;>
      refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    · ecl hp
    · ecl hp
      intro hq j' hj'
      exact c_nm hq j' (by have := Nat.not_lt.mp hc; omega)      -- 56
  · eloc hp      -- 57
  · ebr hp      -- 58
  · eloc hp      -- 59
  · eloc hp      -- 60
  · ebr hp      -- 61
  · eloc hp      -- 62
  · eloc hp      -- 63
  · eloc hp      -- 64
  · ebr hp      -- 65
  · eloc hp      -- 66
  · eloc hp      -- 67
  · step_simp hp prog_eq
    refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    ecl hp
    intro hq j' hj'
    by_cases e : j' = (s.cpu k).l "j"
    · subst e; exact c_nmj hq
    · exact c_nm hq j' (by omega)      -- 68
  · eloc hp      -- 69
  · ebr hp      -- 70
  · ebr hp      -- 71
  · eloc hp      -- 72
  · eloc hp      -- 73
  · ebr hp      -- 74
  · eloc hp      -- 75
  · eloc hp      -- 76
  · eloc hp      -- 77
  · step_simp hp prog_eq
    have hjf := (h.cpu k).jf (by omega)
    have hfr := (h.cpu k).frv (by omega) (by omega)
    refine Inv.slotw h k _ "sfd" (Or.inr (Or.inl rfl)) _ rfl (by simp [heldP, hp]) hjf.2
      (h.nodup.w_unused "sfd" (Or.inl rfl) _ _ (by rw [hjf.1]; exact hfr.2)) ?_
    ecl hp
    intro hq j' hj' hu
    by_cases e : j' = (s.cpu k).l "j"
    · rw [e, hjf.1] at hu; exact absurd hfr.2 hu
    · have e2 : (s.cpu k).l "ep" * 64 + j' ≠ (s.cpu k).l "ep" * 64 + (s.cpu k).l "j" := by omega
      simp only [e2, ite_false]
      exact c_nmW hq j' hj' hu      -- 78
  · step_simp hp prog_eq
    have hjf := (h.cpu k).jf (by omega)
    have hfr := (h.cpu k).frv (by omega) (by omega)
    refine Inv.slotw h k _ "sid" (Or.inr (Or.inr rfl)) _ rfl (by simp [heldP, hp]) hjf.2
      (h.nodup.w_unused "sid" (Or.inr rfl) _ _ (by rw [hjf.1]; exact hfr.2)) ?_
    ecl hp
    intro hq j' hj' hu
    by_cases e : j' = (s.cpu k).l "j"
    · rw [e, hjf.1] at hu; exact absurd hfr.2 hu
    · have e2 : (s.cpu k).l "ep" * 64 + j' ≠ (s.cpu k).l "ep" * 64 + (s.cpu k).l "j" := by omega
      simp only [e2, ite_false]
      exact c_nmW hq j' hj' hu      -- 79
  · eloc hp      -- 80
  · eloc hp      -- 81
  · eloc hp      -- 82
  · eloc hp      -- 83
  · eloc hp      -- 84
  · step_simp hp prog_eq
    have hjf := (h.cpu k).jf (by omega)
    have hnm := (h.cpu k).nmW (by omega) ((h.cpu k).hW (by omega))
    have hsf := (h.cpu k).sfv (by omega)
    have hsi := (h.cpu k).siv (by omega)
    refine Inv.slotw h k _ "used" (Or.inl rfl) 1 rfl (by simp [heldP, hp]) hjf.2
      (h.nodup.add _ _ hjf.2 (fun j' hj' hu => by rw [hsf, hsi]; exact hnm j' hj' hu)) ?_
    ecl hp      -- 85
  · eloc hp      -- 86
  · eloc hp      -- 87
  · ebr hp      -- 88
  · eloc hp      -- 89
  · eloc hp      -- 90
  · eloc hp      -- 91
  · ebr hp      -- 92
  · eloc hp      -- 93
  · eloc hp      -- 94
  · eloc hp      -- 95
  · eloc hp      -- 96
  · eloc hp      -- 97
  · step_simp hp prog_eq
    refine Inv.slotw h k _ "used" (Or.inl rfl) 0 rfl (by simp [heldP, hp]) ((h.cpu k).jh (by omega)).2
      (h.nodup.clear _) ?_
    ecl hp      -- 98
  · eloc hp      -- 99
  · erel hp      -- 100
  · ebr hp      -- 101
  · eloc hp      -- 102
  · eloc hp      -- 103
  · eloc hp      -- 104
  · eloc hp      -- 105
  · eloc hp      -- 106
  · eloc hp      -- 107
  · eloc hp      -- 108
  · eloc hp      -- 109
  · eloc hp      -- 110
  · ebr hp      -- 111
  · ebr hp      -- 112
  · eloc hp      -- 113
  · eloc hp      -- 114
  · eloc hp      -- 115
  · eloc hp      -- 116
  · eloc hp      -- 117
  · step_simp hp prog_eq
    split
    · rename_i hc
      simp at hc
      have hcm := of_decide_eq_true hc.2.1
      refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      ecl hp
    · refine Inv.quiet h k _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      ecl hp      -- 118
  · eloc hp      -- 119
  · eloc hp      -- 120
  · eloc hp      -- 121
  · eloc hp      -- 122
  · eloc hp      -- 123
  · ebr hp      -- 124
  · eacq hp      -- 125
  · ebr hp      -- 126
  · eloc hp      -- 127
  · eloc hp      -- 128
  · eloc hp      -- 129
  · eloc hp      -- 130
  · eloc hp      -- 131
  · eloc hp      -- 132
  · eloc hp      -- 133
  · erel hp      -- 134
  · ebr hp      -- 135
  · eloc hp      -- 136
  · ebr hp      -- 137
  · eloc hp      -- 138
  · eloc hp      -- 139
  · eloc hp      -- 140
  · eloc hp      -- 141
  · eloc hp      -- 142
  · eloc hp      -- 143
  · eloc hp      -- 144
  · ebr hp      -- 145
  · eacq hp      -- 146
  · ebr hp      -- 147
  · eloc hp      -- 148
  · eloc hp      -- 149
  · eloc hp      -- 150
  · eloc hp      -- 151
  · eloc hp      -- 152
  · eloc hp      -- 153
  · eloc hp      -- 154
  · ebr hp      -- 155
  · ebr hp      -- 156
  · step_simp hp prog_eq
    refine Inv.slotw h k _ "used" (Or.inl rfl) 0 rfl (by simp [heldP, hp]) ((h.cpu k).jb (by omega))
      (h.nodup.clear _) ?_
    ecl hp      -- 157
  · eloc hp      -- 158
  · ebr hp      -- 159
  · eloc hp      -- 160
  · eloc hp      -- 161
  · eloc hp      -- 162
  · ebr hp      -- 163
  · ebr hp      -- 164
  · eloc hp      -- 165
  · ebr hp      -- 166
  · eloc hp      -- 167
  · eloc hp      -- 168
  · eloc hp      -- 169
  · eloc hp      -- 170
  · eloc hp      -- 171
  · eloc hp      -- 172
  · eloc hp      -- 173
  · eloc hp      -- 174
  · erel hp      -- 175
  · eloc hp      -- 176
  · ebr hp      -- 177
  · ebr hp      -- 178
  · eloc hp      -- 179
  · eloc hp      -- 180
  · eloc hp      -- 181
  · eloc hp      -- 182
  · eloc hp      -- 183
  · ebr hp      -- 184
  · eloc hp      -- 185
  · eloc hp      -- 186
  · eloc hp      -- 187
  · eloc hp      -- 188
  · ebr hp      -- 189
  · eacq hp      -- 190
  · ebr hp      -- 191
  · eloc hp      -- 192
  · eloc hp      -- 193
  · eloc hp      -- 194
  · eloc hp      -- 195
  · erel hp      -- 196
  · eloc hp      -- 197
  · eloc hp      -- 198
  · eloc hp      -- 199
  · eloc hp      -- 200
  · eloc hp      -- 201
  · eloc hp      -- 202
  · eloc hp      -- 203
  · ebr hp      -- 204
  · eloc hp      -- 205
  · eloc hp      -- 206
  · ebr hp      -- 207
  · eloc hp      -- 208
  · eloc hp      -- 209
  · eloc hp      -- 210
  · eloc hp      -- 211
  · ebr hp      -- 212
  · eloc hp      -- 213
  · ebr hp      -- 214
  · eloc hp      -- 215
  · eloc hp      -- 216
  · ebr hp      -- 217
  · eloc hp      -- 218
  · eloc hp      -- 219
  · eloc hp      -- 220
  · eloc hp      -- 221
  · ebr hp      -- 222
  · eloc hp      -- 223
  · eloc hp      -- 224
  · eloc hp      -- 225
  · ebr hp      -- 226
  · eloc hp      -- 227
  · eloc hp      -- 228
  · eloc hp      -- 229
  · eloc hp      -- 230
  · eloc hp      -- 231
  · eloc hp      -- 232
  · step_halted prog prog_eq h (s.cpu k).pc

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- Two CPUs inside sections of one epoll's lock are one CPU. -/
theorem epoll_mutex {s : Sys n} (hr : Reach prog (init n) s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc)
    (he : (s.cpu c).l "ep" = (s.cpu c').l "ep") : c = c' := by
  have h := Inv_reach hr
  exact mutex_l h c c' (Or.inl hc) (Or.inl hc')
    (by rw [(h.cpu c).lp (Or.inr hc), (h.cpu c').lp (Or.inr hc'), he])

/-- A descriptor and serial have at most one registration in an
epoll (e4; before, a descriptor). -/
theorem list_nodup {s : Sys n} (hr : Reach prog (init n) s) (ep j1 j2 : Nat) (h1 : j1 < 64)
    (h2 : j2 < 64) (hu1 : s.g "used" (ep * 64 + j1) ≠ 0) (hu2 : s.g "used" (ep * 64 + j2) ≠ 0)
    (hf : s.g "sfd" (ep * 64 + j1) = s.g "sfd" (ep * 64 + j2))
    (hi : s.g "sid" (ep * 64 + j1) = s.g "sid" (ep * 64 + j2)) : j1 = j2 :=
  Classical.byContradiction fun hne =>
    ((Inv_reach hr).nodup ep j1 j2 h1 h2 hne hu1 hu2).elim (· hf) (· hi)

/-- The pcs of the instructions that read or write a word of a slot. -/
def slotAcc (p : Nat) : Bool :=
  p == 57 || p == 59 || p == 60 || (decide (78 ≤ p) && decide (p ≤ 85)) ||
    (decide (92 ≤ p) && decide (p ≤ 98)) || (decide (120 ≤ p) && decide (p ≤ 200))

/-- The word an instruction reads or writes. -/
def insRef : Instr → Option Ref
  | .load _ r => some r
  | .store r _ => some r
  | .fetchAdd _ r _ => some r
  | .cas _ r _ _ => some r
  | .xchg _ r _ => some r
  | _ => none

def slotWord (w : String) : Bool :=
  w == "used" || w == "sfd" || w == "sid" || w == "sev" || w == "set" || w == "sarm" ||
    w == "sdata" || w == "sgen"

set_option maxRecDepth 100000 in
/-- Every instruction on a slot's word is at a pc of `slotAcc`, and
names slot `j` of epoll `ep`. -/
theorem slot_pcs : (List.range prog.length).all (fun p =>
    match prog[p]? with
    | some ins =>
      (match insRef ins with
       | some r => !slotWord r.name ||
           (slotAcc p && decide (r.idx = some (.add (.mul (.var "ep") wMax) (.var "j"))))
       | none => true)
    | none => true) = true := by
  rw [prog_eq]; decide +kernel

/-- Every access to a slot is at an index below EPOLL_WATCH_MAX: the
C's `ep->slot[j]` is inside the array. -/
theorem slot_in_bounds {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : slotAcc (s.cpu k).pc = true) : (s.cpu k).l "j" < 64 := by
  have hk := (Inv_reach hr).cpu k
  simp only [slotAcc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · exact hk.jb (by omega)
  · exact hk.jb (by omega)
  · exact hk.jb (by omega)
  · exact (hk.jf (by omega)).2
  · exact (hk.jh (by omega)).2
  · exact hk.jb (by omega)

/-- What the scan reports its probe found ready, the descriptor
naming the registered file; an edge-triggered registration only when
armed or at a generation other than the one recorded. -/
theorem report_sound {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 171) :
    (s.cpu k).l "m" ≠ 0 ∧ (s.cpu k).l "id" = (s.cpu k).l "pid" ∧
      ((s.cpu k).l "et" = 0 ∨ (s.cpu k).l "a" ≠ 0 ∨ (s.cpu k).l "g" ≠ (s.cpu k).l "pgen") :=
  have hk := (Inv_reach hr).cpu k
  ⟨hk.mn (by omega), hk.idp (by omega), hk.edg (by omega)⟩

/-- The scan clears only the registration its first look saw, and
only when its probe found the descriptor naming another file or
none: the serial it read at its second look (`id`) is the one its
first look read (`id0`), and not its probe's (`pid`). Which slot
that is, and that its descriptor names its file no more, is
files/epoll_keep.lean's `stale_clear`. -/
theorem stale_only {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 157) :
    (s.cpu k).l "id" = (s.cpu k).l "id0" ∧ (s.cpu k).l "id0" ≠ (s.cpu k).l "pid" := by
  have hk := (Inv_reach hr).cpu k
  have h1 := hk.ii0 (by omega)
  exact ⟨h1, h1 ▸ hk.stl hp⟩

/-- The copy of an event is of entry `cnt` below `max`: inside
`[p, p + 12 * max)`, the range the dispatcher checked. -/
theorem copy_in_range {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 183) :
    (s.cpu k).l "q" = (s.cpu k).l "p" + 12 * (s.cpu k).l "cnt" ∧
      (s.cpu k).l "q" + 12 ≤ (s.cpu k).l "p" + 12 * (s.cpu k).l "max" := by
  have hk := (Inv_reach hr).cpu k
  have h1 := hk.qv hp
  have h2 := hk.cm (Or.inr (by omega))
  exact ⟨h1, by omega⟩

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem epoll_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem list_nodup_tso {T : SysT n} (h : ReachT prog (initT n) T) (ep j1 j2 : Nat) (h1 : j1 < 64)
    (h2 : j2 < 64) (hu1 : T.g "used" (ep * 64 + j1) ≠ 0) (hu2 : T.g "used" (ep * 64 + j2) ≠ 0)
    (hf : T.g "sfd" (ep * 64 + j1) = T.g "sfd" (ep * 64 + j2))
    (hi : T.g "sid" (ep * 64 + j1) = T.g "sid" (ep * 64 + j2)) : j1 = j2 :=
  list_nodup (epoll_tso h).1 ep j1 j2 h1 h2 hu1 hu2 hf hi

theorem epoll_mutex_tso {T : SysT n} (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : heldP (T.cpu c).pc) (hc' : heldP (T.cpu c').pc)
    (he : (T.cpu c).l "ep" = (T.cpu c').l "ep") : c = c' :=
  epoll_mutex (epoll_tso h).1 c c' hc hc' he

/-- info: 'Files.Epoll.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Epoll.slot_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slot_in_bounds
/-- info: 'Files.Epoll.epoll_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms epoll_tso

end Files.Epoll
