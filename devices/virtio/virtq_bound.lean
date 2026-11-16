-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.virtio.virtq_tso

/-!
# devices/virtio/virtq_bound.lean

`VIRTQ_SECTION_MAX` as a theorem (PLAN.md, q1; n1i's constant, by
reading until now): each of the four functions of virtq.lean ends
within a constant of the driver's own steps, whatever the device
does meanwhile and whatever the queue holds, by a ranking over the
listing (the method of arch/x86_64/hal/stub_line.lean, recipe 11,
on a part of a program with a loop around it).

The bodies, pcs of virtq.lean's listing, each left by a jump to pc
82 (the test loop's end, outside every body):

    virtq_alloc   pcs  3 to 11   ALLOC_MAX = 7
    virtq_offer   pcs 17 to 38   OFFER_MAX = 20
    virtq_reap    pcs 40 to 58   REAP_MAX  = 15
    virtq_free    pcs 61 to 72   FREE_MAX  = 10

The pcs between (the loop's test, the choice of the function and of
its arguments) are the test's, not the C's. `rk p` is the longest
path from `p` to pc 82, by a table over the listing; `rank_ok`
checks, by evaluation, that every next pc of every instruction in a
body is in the body with a smaller rank or is 82, and that the rank
is positive inside. The listing's control (`ctl`) is the same for
every `N`, so the check is made at `N = 0` and holds for all.

A run (`Run`) is the driver's own steps, taken only inside a body,
and between them anything that leaves the driver's pc and locals: a
move of any device (`Hav` keeps the driver's CPU, so every move of
`Dev` and of any device the machine protects against), and under
x86-TSO a store reaching memory (`RunT`, `run_view`).

What is proved: `section_bounded` (a run that is still inside a body
took fewer of the driver's steps than the rank it began at), so
`alloc_bounded`, `offer_bounded`, `reap_bounded`, `free_bounded`
from each entry. No rank depends on `N`, on a value read, or on what
waits in a ring: none of the four loops.

A lock section is what the C runs between its acquire and release
of `virtq_lock[]` (devices/virtio/virtio_net.c, trusted, by
reading): at most one `virtq_alloc` then one `virtq_offer`
(virtio_net_init's fill), or a batch of `VIRTQ_REAP_BATCH` reaps
each with at most one `virtq_free` (tx_one; rx_one reaps without
the free), or one call alone. So

    VIRTQ_SECTION_MAX = max (ALLOC_MAX + OFFER_MAX)
                            (VIRTQ_REAP_BATCH * (REAP_MAX + FREE_MAX))
                      = max 27 (1 * 25) = 27

(`section_max_eq`, `sections_le`), the batch being 1: the thread
reaps one entry a section. The lock's own acquire and release, and
virtio_net.c's queue of received frames (its own sections under
`VIRTQ_LOCK_RDQ`: a test and four stores, no loop), are outside
this count and stay by reading.
-/

set_option warningAsError true

namespace Devices.Virtq
open Model

/-! ## The listing's control -/

/-- The pcs an instruction at `p` can go to next. -/
def nexts (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

theorem exec_pc_nexts (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ nexts c.pc ins := by
  cases ins with
  | br cnd t =>
    simp only [execInstr, nexts]
    by_cases h : cnd.eval c = true <;> simp [h]
  | _ => simp [execInstr, nexts]

/-- An instruction's control alone: its expressions erased. -/
def ctl : Instr → Instr
  | .br _ t => .br .tt t
  | .jmp t => .jmp t
  | _ => .fence

theorem nexts_ctl (p : Nat) (i : Instr) : nexts p (ctl i) = nexts p i := by
  cases i <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The control is the same for every `N`. -/
theorem ctl_eq (N : Nat) : (prog N).map ctl = (prog 0).map ctl := by
  rw [prog_eq, prog_eq]; rfl

/-! ## The ranks -/

/-- A pc of one of the four functions' bodies. -/
def inBody (p : Nat) : Bool :=
  (3 ≤ p && p ≤ 11) || (17 ≤ p && p ≤ 38) || (40 ≤ p && p ≤ 58) || (61 ≤ p && p ≤ 72)

/-- The longest path to pc 82, for pcs 0 to 82; 0 outside the
bodies. -/
def rkT : List Nat :=
  [0, 0, 0, 7, 6, 3, 2, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0,
   20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 3, 2, 2, 1,
   0, 15, 14, 13, 3, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 3, 2, 2, 1,
   0, 0, 10, 9, 8, 7, 6, 5, 4, 3, 3, 2, 2, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def rk (p : Nat) : Nat := rkT.getD p 0

def ALLOC_MAX : Nat := 7
def OFFER_MAX : Nat := 20
def REAP_MAX : Nat := 15
def FREE_MAX : Nat := 10

/-- The check at one pc of a body. -/
def okAt (p : Nat) (i : Instr) : Bool :=
  0 < rk p && (nexts p i).all fun q => (inBody q && rk q < rk p) || q == 82

set_option maxRecDepth 100000 in
/-- **Every step inside a body lowers the rank or leaves to pc 82**,
by evaluation over the listing. -/
theorem rank_ok : (List.range 83).all (fun p => !inBody p ||
    (((prog 0).map ctl)[p]?.map (okAt p)).getD false) = true := by
  rw [prog_eq]; decide +kernel

theorem okAt_of {N p : Nat} {ins : Instr} (hb : inBody p = true)
    (hi : (prog N)[p]? = some ins) : okAt p ins = true := by
  have hp : p < 83 := by
    have := List.getElem?_eq_some_iff.1 hi
    obtain ⟨h, -⟩ := this
    rw [prog_len] at h; exact h
  have h := List.all_eq_true.1 rank_ok p (List.mem_range.2 hp)
  rw [hb] at h
  have hc : ((prog 0).map ctl)[p]? = some (ctl ins) := by
    rw [← ctl_eq N, List.getElem?_map, hi]; rfl
  rw [hc] at h
  simpa [okAt, nexts_ctl] using h

/-- The driver's step inside a body: to pc 82, or inside a body at a
smaller rank. -/
theorem drv_lowers {N : Nat} (m : M) (val : Nat) (hb : inBody m.c.pc = true) :
    (drv N m val).c.pc = 82 ∨
      (inBody (drv N m val).c.pc = true ∧ rk (drv N m val).c.pc < rk m.c.pc) := by
  have hp : m.c.pc < 83 := by
    simp only [inBody, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
  obtain ⟨ins, hi⟩ : ∃ ins, (prog N)[m.c.pc]? = some ins :=
    ⟨_, List.getElem?_eq_getElem (by rw [prog_len]; exact hp)⟩
  have hok := okAt_of hb hi
  have hd : (drv N m val).c = (execInstr m.g m.c val ins).2 := by unfold drv; rw [hi]
  rw [hd]
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hok
  rcases hok.2 _ (exec_pc_nexts m.g m.c val ins) with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem rk_pos {p : Nat} (hb : inBody p = true) : 0 < rk p := by
  have hp : p < 83 := by
    simp only [inBody, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
  have h := List.all_eq_true.1 rank_ok p (List.mem_range.2 hp)
  rw [hb] at h
  obtain ⟨i, hi⟩ : ∃ i, ((prog 0).map ctl)[p]? = some i :=
    ⟨_, List.getElem?_eq_getElem (by simp [prog_len]; exact hp)⟩
  rw [hi] at h
  simp only [Bool.not_true, Bool.false_or, Option.map_some, Option.getD_some, okAt,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-! ## The bound -/

/-- The driver's own steps, `c` of them, each taken inside a body,
and between them anything that keeps the driver's pc and locals. -/
inductive Run (N : Nat) : M → M → Nat → Prop
  | refl (m : M) : Run N m m 0
  | own {m m' : M} {c : Nat} (val : Nat) :
      inBody m.c.pc = true → Run N (drv N m val) m' c → Run N m m' (c + 1)
  | other {m m' m'' : M} {c : Nat} : m'.c = m.c → Run N m' m'' c → Run N m m'' c

/-- **A run still inside a body took fewer of the driver's steps
than the rank it began at.** -/
theorem section_bounded {N : Nat} {m m' : M} {c : Nat} (h : Run N m m' c)
    (hin : inBody m'.c.pc = true) : c < rk m.c.pc := by
  induction h with
  | refl m => exact rk_pos hin
  | @own m m' c val hb _ ih =>
    rcases drv_lowers (N := N) m val hb with h | ⟨_, h⟩
    · have := ih hin; rw [h] at this; simp [rk, rkT] at this
    · have := ih hin; omega
  | other he _ ih => rw [← he]; exact ih hin

theorem alloc_bounded {N : Nat} {m m' : M} {c : Nat} (h : Run N m m' c) (h0 : m.c.pc = 3)
    (hin : inBody m'.c.pc = true) : c < ALLOC_MAX := by
  have := section_bounded h hin; rw [h0] at this; exact this

theorem offer_bounded {N : Nat} {m m' : M} {c : Nat} (h : Run N m m' c) (h0 : m.c.pc = 17)
    (hin : inBody m'.c.pc = true) : c < OFFER_MAX := by
  have := section_bounded h hin; rw [h0] at this; exact this

theorem reap_bounded {N : Nat} {m m' : M} {c : Nat} (h : Run N m m' c) (h0 : m.c.pc = 40)
    (hin : inBody m'.c.pc = true) : c < REAP_MAX := by
  have := section_bounded h hin; rw [h0] at this; exact this

theorem free_bounded {N : Nat} {m m' : M} {c : Nat} (h : Run N m m' c) (h0 : m.c.pc = 61)
    (hin : inBody m'.c.pc = true) : c < FREE_MAX := by
  have := section_bounded h hin; rw [h0] at this; exact this

/-! ## Under x86-TSO -/

/-- The same run with the driver's store buffer: its own steps
through the buffer, and between them a store reaching memory or a
move of any device. -/
inductive RunT (N : Nat) : T → T → Nat → Prop
  | refl (t : T) : RunT N t t 0
  | own {t t' : T} {c : Nat} (val : Nat) :
      inBody t.m.c.pc = true → RunT N (tdrv N t val) t' c → RunT N t t' (c + 1)
  | other {t t' t'' : T} {c : Nat} : t'.m.c = t.m.c → RunT N t' t'' c → RunT N t t'' c

theorem run_view {N : Nat} {t t' : T} {c : Nat} (h : RunT N t t' c) :
    Run N (view t) (view t') c := by
  induction h with
  | refl t => exact .refl _
  | own val hb _ ih => exact .own val hb (by rw [← view_tdrv]; exact ih)
  | other he _ ih => exact Run.other (m' := view _) (by exact he) ih

/-- **Under x86-TSO the same bound**: the stores' reaching memory
are no steps of the driver's. -/
theorem section_bounded_tso {N : Nat} {t t' : T} {c : Nat} (h : RunT N t t' c)
    (hin : inBody t'.m.c.pc = true) : c < rk t.m.c.pc :=
  section_bounded (m := view t) (m' := view t') (run_view h) hin

/-! ## The sections the C runs -/

/-- Reaps a section: virtio_net.c's thread reaps one entry a
section (rx_one, tx_one). -/
def VIRTQ_REAP_BATCH : Nat := 1

/-- The longest lock section of the virtq class, in the driver's
steps of virtq.lean's functions. -/
def VIRTQ_SECTION_MAX : Nat :=
  max (ALLOC_MAX + OFFER_MAX) (VIRTQ_REAP_BATCH * (REAP_MAX + FREE_MAX))

theorem section_max_eq : VIRTQ_SECTION_MAX = 27 := by decide

/-- Every section virtio_net.c runs under a queue's lock is within
it: an alloc then an offer, a batch of reaps each with a free, and
every call alone. -/
theorem sections_le :
    ALLOC_MAX + OFFER_MAX ≤ VIRTQ_SECTION_MAX ∧
      VIRTQ_REAP_BATCH * (REAP_MAX + FREE_MAX) ≤ VIRTQ_SECTION_MAX ∧
      ALLOC_MAX ≤ VIRTQ_SECTION_MAX ∧ OFFER_MAX ≤ VIRTQ_SECTION_MAX ∧
      REAP_MAX ≤ VIRTQ_SECTION_MAX ∧ FREE_MAX ≤ VIRTQ_SECTION_MAX := by decide

/-- info: 'Devices.Virtq.section_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end Devices.Virtq
