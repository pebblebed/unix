-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.virtio.virtq_tso
import devices.virtio.virtq_thm

/-!
# devices/virtio/virtq_join.lean

The virtqueue under x86-TSO with the device bound by its contract:
virtq_tso.lean's store-buffer machine joined to virtq_thm.lean's
invariant (PLAN.md, q1; n1i's owed theorem).

The machine `StepTC`: the driver's instruction through its store
buffer (`tdrv`), the oldest buffered store reaching memory
(`tflush`), or a move of the device within its contract (`Dev`,
virtq.lean) made on memory: a `take` tests and reads memory, a
`write`, `fill`, `publish` or `flags` writes memory. The device
never sees the buffer.

The words shared with the device, and who writes each:

* `d_addr[d]`, `d_len[d]`, `d_flags[d]`: the driver writes them
  (virtq_offer, pcs 23, 24, 25); the device reads them (`take`).
* `a_ring[i]`: the driver writes it (pc 27); the device reads it.
* `a_idx`: the driver writes it (pc 30); the device reads it, the
  test of its `take`.
* `u_id[i]`, `u_len[i]`: the device writes them (`fill`); the driver
  reads them (virtq_reap, pcs 45, 46).
* `u_idx`: the device writes it (`publish`); the driver reads it
  (pc 40).
* `u_flags`: the device writes it (`flags`); the driver reads it
  (pc 32).
* `mem[a]`: the caller writes a buffer it holds (pc 79); the device
  writes a buffer it has taken (`write`). Neither reads it here.

The driver's own words (`priv`: `st`, `free`, `nfree`, `a_sh`,
`l_used`, `r_len`, `baddr`) the device neither reads nor writes.
The one fence is pc 31, after the index's store and before the load
of `u_flags`; the program has no read-modify-write. Under x86-TSO a
load is not passed by a later load, and the driver's loads of the
device's words see memory (no store of the driver's is to them,
`TB.dev`), so the order of its three loads in virtq_reap is the
listing's.

The device's steps, as the contract has them (`Dev`):

    take    m.dl % 65536 ≠ m.g "a_idx" 0: reads a_ring[dl % N] and
            that descriptor's three fields; dl + 1
    write   e ∈ infl, e.fl = 2: mem[e.a] := x
    fill    e ∈ infl, w ≤ e.len: u_id[dw % N] := e.h,
            u_len[dw % N] := w; e out of infl; dw + 1
    publish du < k ≤ dw: u_idx := k % 65536; du := k
    flags   u_flags := f

What is proved, from a queue as virtq_init leaves it (`Start`) with
an empty buffer, for every `N` dividing 65536 with `N < 65536` (the
kernel's 64; virtio's largest split ring is 32768):

* `join_reach`: every state the machine reaches is related to a
  state of virtq_thm.lean's machine with ghosts that it reaches,
  whose driver's state is this one's view (memory with the buffer
  applied) and which keeps `Inv`; and the buffer has the shape
  `TB`. So every theorem of virtq_thm.lean holds of the view
  (`tsoc_reach`: the view's run is a run of the sequentially
  consistent machine with the same device).
* `covered_flushed`: **the device never sees an available index
  that covers a descriptor whose stores are still buffered**. The
  index in memory is `taM` (the offers whose index's store has
  reached memory) modulo 65536, and for every entry it covers past
  the device's count, the ring's slot and that descriptor's three
  fields have no store in the buffer: memory holds what the driver
  wrote, the descriptor is below `N`, marked offered, and its
  address field is its buffer's.
* `reap_reads_filled`: **a used entry the driver reads is one the
  device finished writing**: at the two loads of virtq_reap (pcs 45,
  46) the slot is the reaped total's, below the published count, and
  the load reads memory, no store of the driver's being to the used
  ring. (`fill` writes the entry's two words in one move, which is
  the contract's: "atomic in the model and not in a device", PLAN.md,
  n1i.)

Why it holds (`TB`): the buffer holds no store to a word the device
writes; a store of the index waits only at the fence, newest
(virtq_tso.lean, `Sh`), and while one waits memory's index is one
offer behind and the device has taken fewer than that; a waiting
store to the ring is to the slot of the offer under way; a waiting
store to a descriptor's field or to a buffer is to a descriptor that
is the driver's, or that is the one just published while its index
still waits. A `take` reads an entry the memory's index covers, so
none of these.

The difference from n1i's statement: `N < 65536` is assumed. At
`N = 65536` with every descriptor out and none taken, memory's index
(one offer behind) lets the device take an entry the view's index,
equal to the device's count modulo 65536, does not; that take is not
a step of the sequentially consistent machine. The kernel's `N` is
64.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Virtq
open Model

/-! ## The machine -/

/-- Under TSO with the device within its contract, on memory. -/
inductive StepTC (N : Nat) : T → T → Prop
  | drv (t : T) (val : Nat) : StepTC N t (tdrv N t val)
  | flush (t : T) : StepTC N t (tflush t)
  | dev {t : T} {m' : M} : Dev N t.m m' → StepTC N t { t with m := m' }

inductive ReachTC (N : Nat) (t0 : T) : T → Prop
  | refl : ReachTC N t0 t0
  | next {t t' : T} : ReachTC N t0 t → StepTC N t t' → ReachTC N t0 t'

/-- A contract device is one that leaves the driver's words. -/
theorem ReachTC.toT {N : Nat} {t0 t : T} (h : ReachTC N t0 t) : ReachT N t0 t := by
  induction h with
  | refl => exact .refl
  | next _ hs ih =>
    cases hs with
    | drv val => exact .next ih (.drv _ val)
    | flush => exact .next ih (.flush _)
    | dev hd => exact .next ih (.dev hd.hav)

/-- The ghost machine's run, ghosts dropped, is a run. -/
theorem GReach.toReach {N : Nat} {s0 s : G} (h : GReach N s0 s) : Reach N s0.m s.m := by
  induction h with
  | refl => exact .refl
  | next _ hs ih =>
    cases hs with
    | drv val => rw [gdrv_m]; exact .next ih (.drv _ val)
    | dev hd => exact .next ih (.dev hd.dev)

/-! ## The buffer's shape -/

/-- A store of the available index waits in the buffer. -/
def pnd (b : Buf) : Bool := b.any fun e => e.1 == "a_idx"

/-- The offers whose index's store has reached memory. -/
def taM (b : Buf) (ta : Nat) : Nat := if pnd b = true then ta - 1 else ta

/-- A waiting store's descriptor: the driver's, or the one just
published while its index's store waits. -/
def Oc (b : Buf) (gh : Store) (ta y : Nat) : Prop :=
  gh "own" y = 0 ∨ (pnd b = true ∧ gh "own" y = 1 ∧ gh "at" y + 1 = ta)

/-- The buffer's shape, against memory `gm`, the view `gv` and the
ghosts. -/
structure TB (N : Nat) (b : Buf) (gm gv gh : Store) (ta tl dl : Nat) : Prop where
  dev : ∀ e ∈ b, e.1 ≠ "u_id" ∧ e.1 ≠ "u_len" ∧ e.1 ≠ "u_idx" ∧ e.1 ≠ "u_flags"
  idx : pnd b = true → gm "a_idx" 0 = (ta - 1) % 65536 ∧ dl + 1 ≤ ta
  ring : ∀ e ∈ b, e.1 = "a_ring" → e.2.1 = taM b ta % N ∧ taM b ta < N + tl
  desc : ∀ e ∈ b, (e.1 = "d_addr" ∨ e.1 = "d_len" ∨ e.1 = "d_flags") → Oc b gh ta e.2.1
  buf : ∀ e ∈ b, e.1 = "mem" → ∃ y, y < N ∧ gv "baddr" y = e.2.1 ∧ Oc b gh ta y

theorem pnd_none {b : Buf} (h : pnd b = false) : ∀ e ∈ b, ¬(e.1 = "a_idx" ∧ e.2.1 = 0) := by
  intro e he ⟨h1, _⟩
  have : pnd b = true := List.any_eq_true.2 ⟨e, he, by simp [h1]⟩
  rw [h] at this; cases this

theorem pnd_snoc (b : Buf) (x : String × Nat × Nat) (hx : x.1 ≠ "a_idx") :
    pnd (b ++ [x]) = pnd b := by
  simp [pnd, List.any_append, hx]

theorem Sh.pc31 {t : T} (h : Sh t) (hp : pnd t.buf = true) : t.m.c.pc = 31 := by
  rcases h with h | ⟨h, -⟩
  · obtain ⟨e, he, he'⟩ := List.any_eq_true.1 hp
    exact absurd (by simpa using he') (h e he)
  · exact h

/-- When the index's store is the oldest, it is the only one. -/
theorem Sh.head {t : T} (h : Sh t) {e : String × Nat × Nat} {rest : Buf}
    (hb : t.buf = e :: rest) (he : e.1 = "a_idx") : rest = [] := by
  rcases h with hn | ⟨-, pre, v', hpre, hn⟩
  · exact absurd he (hn e (by rw [hb]; exact List.mem_cons.2 (Or.inl rfl)))
  · rw [hb] at hpre
    cases pre with
    | nil => simp at hpre; exact hpre.2
    | cons a pre' =>
      simp at hpre
      exact absurd (hpre.1 ▸ he) (hn a (List.mem_cons.2 (Or.inl rfl)))

theorem Oc.ne {b : Buf} {gh : Store} {ta y h k : Nat} (ho : Oc b gh ta y) (hk : k < taM b ta)
    (h1 : gh "own" h = 1) (ha : gh "at" h = k) : y ≠ h := by
  rintro rfl
  rcases ho with h0 | ⟨hp, -, hat⟩
  · omega
  · simp only [taM, hp, ite_true] at hk; omega

theorem tb_nil (N : Nat) (gm gv gh : Store) (ta tl dl : Nat) : TB N [] gm gv gh ta tl dl :=
  ⟨by simp, by simp [pnd], by simp, by simp, by simp⟩

/-- The oldest store reaches memory. -/
theorem TB.flush {N : Nat} {e : String × Nat × Nat} {rest : Buf} {gm gv gh : Store}
    {ta tl dl : Nat} (h : TB N (e :: rest) gm gv gh ta tl dl) (hl : e.1 = "a_idx" → rest = []) :
    TB N rest (gm.set e.1 e.2.1 e.2.2) gv gh ta tl dl := by
  by_cases he : e.1 = "a_idx"
  · rw [hl he]; exact tb_nil _ _ _ _ _ _ _
  · have hp : pnd (e :: rest) = pnd rest := by simp [pnd, he]
    obtain ⟨d1, i1, r1, s1, b1⟩ := h
    refine ⟨fun x hx => d1 x (List.mem_cons_of_mem _ hx), ?_, ?_, ?_, ?_⟩
    · intro hq
      rw [← hp] at hq
      obtain ⟨a, b⟩ := i1 hq
      refine ⟨?_, b⟩
      have hne : ¬("a_idx" = e.1 ∧ 0 = e.2.1) := fun h' => he h'.1.symm
      simp only [Store.set_def, hne, ite_false]; exact a
    · intro x hx hn
      have := r1 x (List.mem_cons_of_mem _ hx) hn
      simpa [taM, hp] using this
    · intro x hx hn
      have := s1 x (List.mem_cons_of_mem _ hx) hn
      simpa [Oc, hp] using this
    · intro x hx hn
      obtain ⟨y, a, b, c⟩ := b1 x (List.mem_cons_of_mem _ hx) hn
      exact ⟨y, a, b, by simpa [Oc, hp] using c⟩

/-- A store appended that is not the index's. -/
theorem TB.snoc {N : Nat} {b : Buf} {gm gv gh gh' : Store} {ta tl tl' dl : Nat}
    (h : TB N b gm gv gh ta tl dl) {w : String} {i x : Nat}
    (hw : w ≠ "a_idx") (hdev : w ≠ "u_id" ∧ w ≠ "u_len" ∧ w ≠ "u_idx" ∧ w ≠ "u_flags")
    (hba : w ≠ "baddr")
    (hoc : ∀ y, Oc b gh ta y → Oc b gh' ta y) (htl : tl ≤ tl')
    (hring : w = "a_ring" → i = taM b ta % N ∧ taM b ta < N + tl')
    (hdesc : (w = "d_addr" ∨ w = "d_len" ∨ w = "d_flags") → Oc b gh' ta i)
    (hmem : w = "mem" → ∃ y, y < N ∧ gv "baddr" y = i ∧ Oc b gh' ta y) :
    TB N (b ++ [(w, i, x)]) gm (gv.set w i x) gh' ta tl' dl := by
  have hp : pnd (b ++ [(w, i, x)]) = pnd b := pnd_snoc b _ hw
  have hoc' : ∀ y, Oc (b ++ [(w, i, x)]) gh' ta y ↔ Oc b gh' ta y := by
    intro y; simp only [Oc, hp]
  have htm : taM (b ++ [(w, i, x)]) ta = taM b ta := by simp only [taM, hp]
  obtain ⟨d1, i1, r1, s1, b1⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact d1 e he
    · simp at he; subst he; exact hdev
  · rw [hp]; exact i1
  · intro e he hn
    rw [htm]
    rcases List.mem_append.1 he with he | he
    · have := r1 e he hn; exact ⟨this.1, by omega⟩
    · simp at he; subst he; exact hring hn
  · intro e he hn
    rw [hoc']
    rcases List.mem_append.1 he with he | he
    · exact hoc _ (s1 e he hn)
    · simp at he; subst he; exact hdesc hn
  · intro e he hn
    rcases List.mem_append.1 he with he | he
    · obtain ⟨y, a, b', c⟩ := b1 e he hn
      refine ⟨y, a, ?_, (hoc' y).2 (hoc y c)⟩
      simpa [Store.set_def, Ne.symm hba] using b'
    · simp at he; subst he
      obtain ⟨y, a, b', c⟩ := hmem hn
      refine ⟨y, a, ?_, (hoc' y).2 c⟩
      simpa [Store.set_def, Ne.symm hba] using b'

/-- The index's store appended: the descriptor is the ring's. -/
theorem TB.ix {N : Nat} {b : Buf} {gm gv gh : Store} {ta tl dl : Nat}
    (h : TB N b gm gv gh ta tl dl) (hp : pnd b = false) (hm : gm "a_idx" 0 = ta % 65536)
    (hdl : dl ≤ ta) (d x : Nat) :
    TB N (b ++ [("a_idx", 0, x)]) gm (gv.set "a_idx" 0 x) ((gh.set "own" d 1).set "at" d ta)
      (ta + 1) tl dl := by
  have hp' : pnd (b ++ [("a_idx", 0, x)]) = true := by simp [pnd, List.any_append]
  have htm : taM (b ++ [("a_idx", 0, x)]) (ta + 1) = taM b ta := by simp [taM, hp, hp']
  have hoc : ∀ y, Oc b gh ta y → Oc (b ++ [("a_idx", 0, x)]) ((gh.set "own" d 1).set "at" d ta)
      (ta + 1) y := by
    intro y hy
    rcases hy with h0 | ⟨hq, -⟩
    · by_cases hyd : y = d
      · subst hyd; right; simp [hp', Store.set_def]
      · left; simp [Store.set_def, hyd, h0]
    · rw [hp] at hq; cases hq
  obtain ⟨d1, i1, r1, s1, b1⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact d1 e he
    · simp at he; subst he; simp
  · intro _; exact ⟨by simpa using hm, by omega⟩
  · intro e he hn
    rw [htm]
    rcases List.mem_append.1 he with he | he
    · exact r1 e he hn
    · simp at he; subst he; simp at hn
  · intro e he hn
    rcases List.mem_append.1 he with he | he
    · exact hoc _ (s1 e he hn)
    · simp at he; subst he; simp at hn
  · intro e he hn
    rcases List.mem_append.1 he with he | he
    · obtain ⟨y, a, b', c⟩ := b1 e he hn
      exact ⟨y, a, by simpa [Store.set_def] using b', hoc y c⟩
    · simp at he; subst he; simp at hn

/-! ## The listing's stores -/

/-- Every store of the listing: to one of the driver's own words
other than `baddr`, at a pc other than 30; or one of the five
stores to a word the device sees. -/
theorem store_cases (N : Nat) {p : Nat} {r : Ref} {e : Expr}
    (h : (prog N)[p]? = some (.store r e)) :
    (p ≠ 30 ∧ (r.name = "st" ∨ r.name = "nfree" ∨ r.name = "free" ∨ r.name = "a_sh" ∨
        r.name = "l_used" ∨ r.name = "r_len")) ∨
      (p = 23 ∧ r = Ref.at "d_addr" (.var "d")) ∨ (p = 24 ∧ r = Ref.at "d_len" (.var "d")) ∨
      (p = 25 ∧ r = Ref.at "d_flags" (.var "d")) ∨
      (p = 27 ∧ r = Ref.at "a_ring" (.mod (.var "a") (.sym "VIRTQ_N" N))) ∨
      (p = 30 ∧ r = Ref.scalar "a_idx" ∧ e = .var "a") ∨
      (p = 79 ∧ r = Ref.at "mem" (.var "ad")) := by
  by_cases hlt : p < 83
  · have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 ∨ p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47 ∨ p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 54 ∨ p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 ∨ p = 61 ∨ p = 62 ∨ p = 63 ∨ p = 64 ∨ p = 65 ∨ p = 66 ∨ p = 67 ∨ p = 68 ∨ p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 ∨ p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [prog_eq] at h <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Instr.store.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [Ref.at, Ref.scalar]
  · have hn : (prog N)[p]? = none := by rw [List.getElem?_eq_none_iff, prog_len]; omega
    rw [hn] at h; cases h

theorem at48 (N : Nat) : (prog N)[48]? = some (.store (Ref.scalar "l_used") (.var "l")) := by
  rw [prog_eq]; rfl

/-- What an instruction does under TSO: no store, nothing drained
and the view's instruction writes no word; or the buffer drained; or
one store appended. -/
theorem execT_cases (g : Store) (b : Buf) (c : Cpu) (val : Nat) (ins : Instr) :
    ((execT g b c val ins).1 = g ∧ (execT g b c val ins).2.1 = b ∧
        (∀ g', (execInstr g' c val ins).1 = g') ∧ ∀ r e, ins ≠ .store r e) ∨
      (execT g b c val ins).2.1 = [] ∨
      ∃ r e, ins = .store r e ∧ (execT g b c val ins).1 = g ∧
        (execT g b c val ins).2.1 = b ++ [(r.name, r.eval c, e.eval c)] := by
  cases ins with
  | store r e => exact Or.inr (Or.inr ⟨r, e, rfl, rfl, rfl⟩)
  | fetchAdd => exact Or.inr (Or.inl rfl)
  | cas => exact Or.inr (Or.inl rfl)
  | xchg => exact Or.inr (Or.inl rfl)
  | fence => exact Or.inr (Or.inl rfl)
  | _ => left; simp [execT, execInstr]

/-! ## The joined invariant -/

/-- The TSO state `t` and the ghost machine's state `s`: the driver
sees `s.m` (`view`), `s` keeps `Inv`, the index's store is last
(`Sh`), and the buffer has its shape. -/
def J (N : Nat) (t : T) (s : G) : Prop :=
  s.m = view t ∧ Inv N s ∧ Sh t ∧ TB N t.buf t.m.g s.m.g s.gh s.ta s.tl s.m.dl

theorem J.start {N b : Nat} {t0 : T} (h0 : Start N b t0.m) (hb : t0.buf = []) :
    J N t0 (ghost0 b t0.m) := by
  refine ⟨?_, h0.inv, Or.inl (by simp [hb]), by rw [hb]; exact tb_nil _ _ _ _ _ _ _⟩
  simp [ghost0, view, hb]

/-- The buffer's shape after the driver's instruction. -/
theorem tb_drv {N : Nat} (hdv : N ∣ 65536) {t : T} {s : G} (hj : J N t s) (val : Nat) :
    TB N (tdrv N t val).buf (tdrv N t val).m.g (gdrv N s val).m.g (gdrv N s val).gh
      (gdrv N s val).ta (gdrv N s val).tl (gdrv N s val).m.dl := by
  obtain ⟨hv, ⟨⟨-, hl⟩, hcg, hcl⟩, hsh, htb⟩ := hj
  have hc : s.m.c = t.m.c := by rw [hv]; rfl
  have hg : s.m.g = bufDrain t.m.g t.buf := by rw [hv]; rfl
  have hdl : (gdrv N s val).m.dl = s.m.dl := by rw [gdrv_m]; unfold drv; split <;> rfl
  rw [hdl]
  unfold tdrv
  cases hins : (prog N)[t.m.c.pc]? with
  | none =>
    have h30 : s.m.c.pc ≠ 30 := by intro e; rw [hc] at e; rw [e, at30] at hins; cases hins
    have h48 : s.m.c.pc ≠ 48 := by intro e; rw [hc] at e; rw [e, at48] at hins; cases hins
    have hd : drv N s.m val = s.m := by unfold drv; rw [hc, hins]
    simp only [gdrv, h30, h48, ite_false, hd]
    exact htb
  | some ins =>
    have hd : (drv N s.m val).g = (execInstr s.m.g s.m.c val ins).1 := by
      unfold drv; rw [hc, hins]
    rcases execT_cases t.m.g t.buf t.m.c val ins with ⟨e1, e2, e3, e4⟩ | e | ⟨r, x, rfl, e1, e2⟩
    · have h30 : s.m.c.pc ≠ 30 := by
        intro e; rw [hc] at e; rw [e, at30] at hins; exact e4 _ _ (Option.some.inj hins).symm
      have h48 : s.m.c.pc ≠ 48 := by
        intro e; rw [hc] at e; rw [e, at48] at hins; exact e4 _ _ (Option.some.inj hins).symm
      simp only [gdrv, h30, h48, ite_false]
      rw [hd, hc, e3, e1, e2]; exact htb
    · simp only [e]; exact tb_nil _ _ _ _ _ _ _
    · simp only [e1, e2]
      obtain ⟨x3, l22, l23, l24, l27, l28, l29, r41, r42, r45, r45l, r46, r48, r49, r55⟩ := hcl
      obtain ⟨a4, a7, a8, a9, o19, o20, o21, r50, r51, r52, f62, f63, f64, f65, f66, t75, t76,
        t77, t78⟩ := hl
      have hgv : (drv N s.m val).g = s.m.g.set r.name (r.eval t.m.c) (x.eval t.m.c) := by
        rw [hd, hc]; rfl
      have hpc31 : pnd t.buf = true → s.m.c.pc = 31 := fun hq => by rw [hc]; exact hsh.pc31 hq
      rcases store_cases N hins with ⟨hp, hw⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
          ⟨hp, rfl, rfl⟩ | ⟨hp, rfl⟩
      · -- one of the driver's own words
        have hp' : s.m.c.pc ≠ 30 := by rw [hc]; exact hp
        have hw1 : r.name ≠ "a_idx" ∧ (r.name ≠ "u_id" ∧ r.name ≠ "u_len" ∧ r.name ≠ "u_idx" ∧
            r.name ≠ "u_flags") ∧ r.name ≠ "baddr" ∧ r.name ≠ "a_ring" ∧ r.name ≠ "d_addr" ∧
            r.name ≠ "d_len" ∧ r.name ≠ "d_flags" ∧ r.name ≠ "mem" := by
          rcases hw with h | h | h | h | h | h <;> rw [h] <;> decide
        obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hw1
        by_cases h48 : s.m.c.pc = 48
        · simp only [gdrv, hp', h48, ite_false, ite_true, Nat.reduceEqDiff]
          rw [hgv]
          refine htb.snoc n1 n2 n3 ?_ (by omega) (fun h => absurd h n4)
            (fun h => by rcases h with h | h | h <;> exact absurd h ‹_›) (fun h => absurd h n8)
          intro y hy
          by_cases hyd : y = s.m.c.l "d"
          · left; simp [Store.set_def, hyd]
          · rcases hy with h0 | ⟨hq, h1, h2⟩
            · left; simp [Store.set_def, hyd, h0]
            · exact absurd (hpc31 hq) (by omega)
        · simp only [gdrv, hp', h48, ite_false]
          rw [hgv]
          exact htb.snoc n1 n2 n3 (fun _ h => h) (Nat.le_refl _) (fun h => absurd h n4)
            (fun h => by rcases h with h | h | h <;> exact absurd h ‹_›) (fun h => absurd h n8)
      all_goals try (
        -- a descriptor's field, pcs 23 to 25
        first
          | (have hpc : 22 ≤ s.m.c.pc ∧ s.m.c.pc ≤ 30 := by rw [hc]; omega
             have h30 : s.m.c.pc ≠ 30 := by rw [hc]; omega
             have h48 : s.m.c.pc ≠ 48 := by rw [hc]; omega
             simp only [gdrv, h30, h48, ite_false]
             rw [hgv]
             refine htb.snoc (by decide) (by decide) (by decide) (fun _ h => h) (Nat.le_refl _)
               (fun h => by simp at h) (fun _ => ?_) (fun h => by simp at h)
             left
             have := (l22 hpc).2
             simpa [Ref.eval_at, Expr.eval, hc] using this
             done)
          | fail)
      · -- the ring's slot, pc 27
        have hpc : s.m.c.pc = 27 := by rw [hc]; exact hp
        have h30 : s.m.c.pc ≠ 30 := by omega
        have h48 : s.m.c.pc ≠ 48 := by omega
        simp only [gdrv, h30, h48, ite_false]
        rw [hgv]
        have hq : pnd t.buf = false := by
          cases hq : pnd t.buf
          · rfl
          · exact absurd (hpc31 hq) (by omega)
        have hd0 := (l22 (by omega)).2
        have hdn := o19 (by omega)
        have hout := hcg.out_lt hdn hd0
        have ha := l27 (by omega)
        refine htb.snoc (by simp) (by simp) (by simp) (fun _ h => h) (Nat.le_refl _)
          (fun _ => ?_) (fun h => by simp at h) (fun h => by simp at h)
        simp only [taM, hq, Bool.false_eq_true, ite_false]
        refine ⟨?_, hout⟩
        simp only [Ref.eval_at, Expr.eval, ← hc, ha]
        exact slot_wrap hdv _
      · -- the index, pc 30
        have hpc : s.m.c.pc = 30 := by rw [hc]; exact hp
        have hgv' : (drv N s.m val).g = s.m.g.set "a_idx" 0 (t.m.c.l "a") := by
          rw [hgv]; rfl
        simp only [gdrv, hpc, ite_true]
        rw [hgv']
        have hq : pnd t.buf = false := by
          cases hq : pnd t.buf
          · rfl
          · exact absurd (hpc31 hq) (by omega)
        have hm : t.m.g "a_idx" 0 = s.ta % 65536 := by
          rw [← hcg.x2, hg, bufDrain_at _ _ _ _ (pnd_none hq)]
        exact htb.ix hq hm (by have := hcg.k2; omega) _ _
      · -- the caller's write to a buffer it holds, pc 79
        have hpc : s.m.c.pc = 79 := by rw [hc]; exact hp
        have h30 : s.m.c.pc ≠ 30 := by omega
        have h48 : s.m.c.pc ≠ 48 := by omega
        simp only [gdrv, h30, h48, ite_false]
        rw [hgv]
        have hx := t75 (by omega)
        have hst := t77 (by omega)
        have had := t78 (by omega)
        refine htb.snoc (by decide) (by decide) (by decide) (fun _ h => h) (Nat.le_refl _)
          (fun h => by simp at h) (fun h => by simp at h) (fun _ => ?_)
        refine ⟨s.m.c.l "x", hx, ?_, Or.inl (hcg.mine hx (by omega))⟩
        simp [Ref.eval_at, Expr.eval, ← hc, had]

/-! ## The joined step -/

theorem j_drv {N : Nat} (hdv : N ∣ 65536) {t : T} {s : G} (hj : J N t s) (val : Nat) :
    J N (tdrv N t val) (gdrv N s val) := by
  refine ⟨?_, inv_gdrv hdv hj.2.1 val, sh_tdrv hj.2.2.1 val, tb_drv hdv hj val⟩
  rw [gdrv_m, hj.1, view_tdrv]

theorem j_flush {N : Nat} {t : T} {s : G} (hj : J N t s) : J N (tflush t) s := by
  obtain ⟨hv, hi, hsh, htb⟩ := hj
  refine ⟨by rw [view_tflush]; exact hv, hi, sh_tflush hsh, ?_⟩
  unfold tflush
  cases hb : t.buf with
  | nil => rw [hb] at htb; simpa [hb] using htb
  | cons e rest =>
    simp only
    rw [hb] at htb
    exact htb.flush (fun he => hsh.head hb he)

/-- What memory's index says: `taM` offers, the device behind it. -/
theorem TB.cover {N : Nat} {b : Buf} {gm gh : Store} {ta tl dl : Nat} {infl : List Ent}
    {dw du : Nat} (htb : TB N b gm (bufDrain gm b) gh ta tl dl)
    (hcg : CG N (bufDrain gm b) gh ta tl dl infl dw du) :
    gm "a_idx" 0 = taM b ta % 65536 ∧ dl ≤ taM b ta ∧ taM b ta ≤ ta ∧
      (pnd b = true → taM b ta + 1 = ta) := by
  cases hq : pnd b
  · have hx := hcg.x2
    rw [bufDrain_at _ _ _ _ (pnd_none hq)] at hx
    have := hcg.k2
    simp only [taM, hq, Bool.false_eq_true, ite_false]
    exact ⟨hx, by omega, Nat.le_refl _, fun h => by cases h⟩
  · obtain ⟨a, b'⟩ := htb.idx hq
    simp only [taM, hq, ite_true]
    exact ⟨a, by omega, by omega, fun _ => by omega⟩

/-- An entry memory's index covers past the device's count: its
slot and its descriptor's three fields have no store waiting. -/
theorem TB.noread {N : Nat} {b : Buf} {gm gh : Store} {ta tl dl : Nat} {infl : List Ent}
    {dw du : Nat} (htb : TB N b gm (bufDrain gm b) gh ta tl dl)
    (hcg : CG N (bufDrain gm b) gh ta tl dl infl dw du) {k : Nat} (hk1 : dl ≤ k)
    (hk2 : k < taM b ta) :
    (∀ e ∈ b, ¬(e.1 = "a_ring" ∧ e.2.1 = k % N)) ∧
      (∀ e ∈ b, ¬((e.1 = "d_addr" ∨ e.1 = "d_len" ∨ e.1 = "d_flags") ∧
        e.2.1 = bufDrain gm b "a_ring" (k % N))) := by
  obtain ⟨-, -, hle, -⟩ := htb.cover hcg
  have := hcg.k1; have := hcg.k2
  refine ⟨fun e he ⟨h1, h2⟩ => ?_, fun e he ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨h3, h4⟩ := htb.ring e he h1
    exact slot_ne hk2 (by omega) (h2.symm.trans h3)
  · obtain ⟨-, ho, ha, -⟩ := hcg.av k hk1 (by omega)
    exact (htb.desc e he h1).ne hk2 ho ha h2

/-- The device's move keeps the buffer's shape when it keeps the
waiting stores' descriptors where they were. -/
theorem TB.keep {N : Nat} {b : Buf} {gm gm' gv gv' gh gh' : Store} {ta tl dl dl' : Nat}
    (h : TB N b gm gv gh ta tl dl) (hoc : ∀ y, Oc b gh ta y → Oc b gh' ta y)
    (hm : gm' "a_idx" 0 = gm "a_idx" 0) (hba : ∀ y, gv' "baddr" y = gv "baddr" y)
    (hdl : pnd b = true → dl' + 1 ≤ ta) : TB N b gm' gv' gh' ta tl dl' := by
  obtain ⟨d1, i1, r1, s1, b1⟩ := h
  refine ⟨d1, fun hq => ⟨by rw [hm]; exact (i1 hq).1, hdl hq⟩, r1,
    fun e he hn => hoc _ (s1 e he hn), fun e he hn => ?_⟩
  obtain ⟨y, a, b', c⟩ := b1 e he hn
  exact ⟨y, a, by rw [hba]; exact b', hoc y c⟩

theorem Oc.keep {b : Buf} {gh gh' : Store} {ta y : Nat} (h : Oc b gh ta y)
    (h1 : gh' "own" y = gh "own" y) (h2 : gh' "at" y = gh "at" y) : Oc b gh' ta y := by
  rcases h with h | ⟨a, b', c⟩
  · left; rw [h1]; exact h
  · right; rw [h1, h2]; exact ⟨a, b', c⟩

/-- A waiting store's descriptor is not in the device's hands. -/
theorem Oc.ne2 {b : Buf} {gh : Store} {ta y h : Nat} (ho : Oc b gh ta y) (h2 : gh "own" h = 2) :
    y ≠ h := by
  rintro rfl; rcases ho with h0 | ⟨-, h1, -⟩ <;> omega

/-- **The joined step for the device**: a move of a device within
its contract on memory is the same move of the sequentially
consistent machine on the view. -/
theorem j_dev {N : Nat} (hN : N < 65536) {t : T} {s : G} {m' : M} (hj : J N t s)
    (hd : Dev N t.m m') : ∃ s', GDev N s s' ∧ J N { t with m := m' } s' := by
  obtain ⟨hv, hi, hsh, htb⟩ := hj
  have hg : s.m.g = bufDrain t.m.g t.buf := by rw [hv]; rfl
  have hdl : s.m.dl = t.m.dl := by rw [hv]; rfl
  have hinf : s.m.infl = t.m.infl := by rw [hv]; rfl
  have hcg := hi.2.1
  rw [hg] at htb hcg
  have hsh' : Sh { t with m := m' } := by
    rcases hsh with h | ⟨hp, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨by show m'.c.pc = 31; rw [hd.hav.1]; exact hp, hx⟩
  obtain ⟨hidx, hdlm, hle, hpm⟩ := htb.cover hcg
  rw [hdl] at htb hcg hdlm
  cases hd with
  | take hne =>
    have hlt : t.m.dl < taM t.buf s.ta :=
      Nat.lt_of_le_of_ne hdlm fun e => hne (by rw [hidx, ← e])
    have hne' : s.m.dl % 65536 ≠ s.m.g "a_idx" 0 := by
      rw [hg, hcg.x2, hdl]
      have := hcg.out_le; have := hcg.k1; have := hcg.k2
      omega
    obtain ⟨n1, n2⟩ := htb.noread hcg (Nat.le_refl _) hlt
    have e1 : bufDrain t.m.g t.buf "a_ring" (t.m.dl % N) = t.m.g "a_ring" (t.m.dl % N) :=
      bufDrain_at _ _ _ _ n1
    have ed : ∀ w, w = "d_addr" ∨ w = "d_len" ∨ w = "d_flags" →
        bufDrain t.m.g t.buf w (t.m.g "a_ring" (t.m.dl % N)) =
          t.m.g w (t.m.g "a_ring" (t.m.dl % N)) := by
      intro w hw
      refine bufDrain_at _ _ _ _ fun e he ⟨h1, h2⟩ => n2 e he ⟨h1 ▸ hw, ?_⟩
      rw [h2, e1]
    obtain ⟨-, ho, ha, -⟩ := hcg.av _ (Nat.le_refl _) (by omega)
    rw [e1] at ho ha
    refine ⟨_, GDev.take s hne', ?_, inv_gdev hi (GDev.take s hne'), hsh', ?_⟩
    · rw [hv]
      simp only [view, e1, ed "d_addr" (Or.inl rfl), ed "d_len" (Or.inr (Or.inl rfl)),
        ed "d_flags" (Or.inr (Or.inr rfl))]
    · show TB N t.buf t.m.g s.m.g (s.gh.set "own" (s.m.g "a_ring" (s.m.dl % N)) 2) s.ta s.tl
        (s.m.dl + 1)
      rw [hg, hdl, e1]
      refine htb.keep (fun y hy => hy.keep ?_ (by simp [Store.set_def]))
        rfl (fun _ => rfl) (fun hq => ?_)
      · have := hy.ne hlt ho ha
        simp [Store.set_def, this]
      · have := hpm hq; omega
  | write pre post e x hi' hw =>
    have hi2 : s.m.infl = pre ++ e :: post := by rw [hinf]; exact hi'
    have hmem : e ∈ s.m.infl := by rw [hi2]; exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
    obtain ⟨eh, eo, ea⟩ := hcg.inf e hmem
    have hn : ∀ e' ∈ t.buf, ¬(e'.1 = "mem" ∧ e'.2.1 = e.a) := by
      intro e' he ⟨h1, h2⟩
      obtain ⟨y, hy, hb', hoc⟩ := htb.buf e' he h1
      rw [h2, ea] at hb'
      have := hcg.ba _ _ hy eh hb'
      exact hoc.ne2 eo this
    refine ⟨_, GDev.write s pre post e x hi2 hw, ?_, inv_gdev hi (GDev.write s pre post e x hi2 hw),
      hsh', ?_⟩
    · rw [hv]; simp only [view, bufDrain_set _ _ _ _ _ hn]
    · show TB N t.buf (t.m.g.set "mem" e.a x) (s.m.g.set "mem" e.a x) s.gh s.ta s.tl s.m.dl
      rw [hg]
      exact htb.keep (fun _ h => h) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun hq => by rw [hdl]; exact (htb.idx hq).2)
  | fill pre post e w hi' hw =>
    have hi2 : s.m.infl = pre ++ e :: post := by rw [hinf]; exact hi'
    have hmem : e ∈ s.m.infl := by rw [hi2]; exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
    obtain ⟨-, eo, -⟩ := hcg.inf e hmem
    have hn1 : ∀ e' ∈ t.buf, ¬(e'.1 = "u_id" ∧ e'.2.1 = t.m.dw % N) :=
      fun e' he ⟨h1, _⟩ => (htb.dev e' he).1 h1
    have hn2 : ∀ e' ∈ t.buf, ¬(e'.1 = "u_len" ∧ e'.2.1 = t.m.dw % N) :=
      fun e' he ⟨h1, _⟩ => (htb.dev e' he).2.1 h1
    have hdw : s.m.dw = t.m.dw := by rw [hv]; rfl
    refine ⟨_, GDev.fill s pre post e w hi2 hw, ?_, inv_gdev hi (GDev.fill s pre post e w hi2 hw),
      hsh', ?_⟩
    · rw [hv]; simp only [view, bufDrain_set _ _ _ _ _ hn1, bufDrain_set _ _ _ _ _ hn2]
    · show TB N t.buf ((t.m.g.set "u_id" (t.m.dw % N) e.h).set "u_len" (t.m.dw % N) w)
        ((s.m.g.set "u_id" (s.m.dw % N) e.h).set "u_len" (s.m.dw % N) w)
        ((s.gh.set "own" e.h 3).set "at" e.h s.m.dw) s.ta s.tl s.m.dl
      rw [hg]
      refine htb.keep (fun y hy => ?_) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun hq => by rw [hdl]; exact (htb.idx hq).2)
      have := hy.ne2 eo
      exact hy.keep (by simp [Store.set_def, this]) (by simp [Store.set_def, this])
  | publish k hlo hhi =>
    have hn : ∀ e' ∈ t.buf, ¬(e'.1 = "u_idx" ∧ e'.2.1 = 0) :=
      fun e' he ⟨h1, _⟩ => (htb.dev e' he).2.2.1 h1
    have hdu : s.m.du = t.m.du := by rw [hv]; rfl
    have hdw : s.m.dw = t.m.dw := by rw [hv]; rfl
    have hlo' : s.m.du < k := by rw [hdu]; exact hlo
    have hhi' : k ≤ s.m.dw := by rw [hdw]; exact hhi
    refine ⟨_, GDev.publish s k hlo' hhi', ?_, inv_gdev hi (GDev.publish s k hlo' hhi'), hsh', ?_⟩
    · rw [hv]; simp only [view, bufDrain_set _ _ _ _ _ hn]
    · show TB N t.buf (t.m.g.set "u_idx" 0 (k % 65536)) (s.m.g.set "u_idx" 0 (k % 65536)) s.gh
        s.ta s.tl s.m.dl
      rw [hg]
      exact htb.keep (fun _ h => h) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun hq => by rw [hdl]; exact (htb.idx hq).2)
  | flags f =>
    have hn : ∀ e' ∈ t.buf, ¬(e'.1 = "u_flags" ∧ e'.2.1 = 0) :=
      fun e' he ⟨h1, _⟩ => (htb.dev e' he).2.2.2 h1
    refine ⟨_, GDev.flags s f, ?_, inv_gdev hi (GDev.flags s f), hsh', ?_⟩
    · rw [hv]; simp only [view, bufDrain_set _ _ _ _ _ hn]
    · show TB N t.buf (t.m.g.set "u_flags" 0 f) (s.m.g.set "u_flags" 0 f) s.gh s.ta s.tl s.m.dl
      rw [hg]
      exact htb.keep (fun _ h => h) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun hq => by rw [hdl]; exact (htb.idx hq).2)

/-! ## The theorems -/

section
variable {N b : Nat} {t0 t : T}

/-- **The join**: under x86-TSO, with the device within its contract
moving on memory, every state reached from a queue as virtq_init
leaves it, with an empty buffer, is related to a state of the
sequentially consistent machine with ghosts reached from the start's
ghosts: the driver sees that state (`view`), which keeps `Inv`
(virtq_thm.lean), and the buffer has the shape `TB`. -/
theorem join_reach (hN : N < 65536) (hdv : N ∣ 65536) (h0 : Start N b t0.m) (hb : t0.buf = [])
    (h : ReachTC N t0 t) : ∃ s, GReach N (ghost0 b t0.m) s ∧ J N t s := by
  induction h with
  | refl => exact ⟨_, .refl, J.start h0 hb⟩
  | next _ hs ih =>
    obtain ⟨s, hr, hj⟩ := ih
    cases hs with
    | drv val => exact ⟨_, .next hr (.drv s val), j_drv hdv hj val⟩
    | flush => exact ⟨s, hr, j_flush hj⟩
    | dev hd =>
      obtain ⟨s', hd', hj'⟩ := j_dev hN hj hd
      exact ⟨s', .next hr (.dev hd'), hj'⟩

/-- **Seen through the driver's buffer, the run is a run of the
sequentially consistent machine with the same device**, so every
theorem of virtq_thm.lean (`reach_inv`, `reap_never_bad`,
`in_hand_offered`, `not_offered_stable`, `touch_exclusive`,
`desc_write_mine`) holds of the view. -/
theorem tsoc_reach (hN : N < 65536) (hdv : N ∣ 65536) (h0 : Start N b t0.m) (hb : t0.buf = [])
    (h : ReachTC N t0 t) : Reach N t0.m (view t) := by
  obtain ⟨s, hr, hj⟩ := join_reach hN hdv h0 hb h
  have := hr.toReach
  rw [hj.1] at this; exact this

/-- **The device never sees an available index that covers a
descriptor whose stores are still buffered.** Memory's index is
`taM` (the offers whose index's store has reached memory, one fewer
than the driver's while that store waits) modulo 65536, the device
has taken at most that many, and for every entry it covers past the
device's count no store to the ring's slot or to that descriptor's
three fields waits in the buffer: memory holds the driver's values,
the descriptor is below `N`, marked offered, its address field its
buffer's. -/
theorem covered_flushed (hN : N < 65536) (hdv : N ∣ 65536) (h0 : Start N b t0.m)
    (hb : t0.buf = []) (h : ReachTC N t0 t) :
    ∃ s : G, s.m = view t ∧ Inv N s ∧
      t.m.g "a_idx" 0 = taM t.buf s.ta % 65536 ∧ t.m.dl ≤ taM t.buf s.ta ∧
      taM t.buf s.ta ≤ s.ta ∧
      ∀ k, t.m.dl ≤ k → k < taM t.buf s.ta →
        (∀ e ∈ t.buf, ¬(e.1 = "a_ring" ∧ e.2.1 = k % N)) ∧
        (∀ e ∈ t.buf, ¬((e.1 = "d_addr" ∨ e.1 = "d_len" ∨ e.1 = "d_flags") ∧
          e.2.1 = t.m.g "a_ring" (k % N))) ∧
        t.m.g "a_ring" (k % N) < N ∧ s.m.g "st" (t.m.g "a_ring" (k % N)) = 2 ∧
        t.m.g "d_addr" (t.m.g "a_ring" (k % N)) = s.m.g "baddr" (t.m.g "a_ring" (k % N)) := by
  obtain ⟨s, -, hv, hi, hsh, htb⟩ := join_reach hN hdv h0 hb h
  have hg : s.m.g = bufDrain t.m.g t.buf := by rw [hv]; rfl
  have hdl : s.m.dl = t.m.dl := by rw [hv]; rfl
  have hcg := hi.2.1
  rw [hg] at htb hcg
  obtain ⟨hidx, hdlm, hle, -⟩ := htb.cover hcg
  refine ⟨s, hv, hi, hidx, by rw [← hdl]; exact hdlm, hle, fun k hk1 hk2 => ?_⟩
  obtain ⟨n1, n2⟩ := htb.noread hcg (by rw [hdl]; exact hk1) hk2
  have e1 : bufDrain t.m.g t.buf "a_ring" (k % N) = t.m.g "a_ring" (k % N) :=
    bufDrain_at _ _ _ _ n1
  have e2 : bufDrain t.m.g t.buf "d_addr" (t.m.g "a_ring" (k % N)) =
      t.m.g "d_addr" (t.m.g "a_ring" (k % N)) :=
    bufDrain_at _ _ _ _ fun e he ⟨h1, h2⟩ => n2 e he ⟨Or.inl h1, by rw [h2, e1]⟩
  obtain ⟨c1, c2, -, c4⟩ := hcg.av k (by rw [hdl]; exact hk1) (by omega)
  rw [e1] at c1 c2 c4 n2
  rw [e2] at c4
  refine ⟨n1, n2, c1, ?_, ?_⟩
  · rw [hg]; exact hcg.ow _ c1 (by omega)
  · rw [hg]; exact c4

/-- **A used entry the driver reads is one the device finished
writing**: at virtq_reap's loads of the entry (pcs 45, 46) the slot
is that of the reaped total, which is below the published count,
the entry names a descriptor of the used ring at that total, and the
loads read memory (no store of the driver's is to the used ring). -/
theorem reap_reads_filled (hN : N < 65536) (hdv : N ∣ 65536) (h0 : Start N b t0.m)
    (hb : t0.buf = []) (h : ReachTC N t0 t) (hp : t.m.c.pc = 45 ∨ t.m.c.pc = 46) :
    ∃ s : G, s.m = view t ∧ Inv N s ∧
      t.m.c.l "l" % N = s.tl % N ∧ s.tl < s.m.du ∧ s.m.du ≤ s.m.dw ∧
      (∀ i, bufRead t.buf t.m.g "u_id" i = t.m.g "u_id" i) ∧
      (∀ i, bufRead t.buf t.m.g "u_len" i = t.m.g "u_len" i) ∧
      t.m.g "u_id" (s.tl % N) < N ∧ s.gh "own" (t.m.g "u_id" (s.tl % N)) = 3 ∧
      s.gh "at" (t.m.g "u_id" (s.tl % N)) = s.tl := by
  obtain ⟨s, -, hv, hi, -, htb⟩ := join_reach hN hdv h0 hb h
  have hc : s.m.c = t.m.c := by rw [hv]; rfl
  have hg : s.m.g = bufDrain t.m.g t.buf := by rw [hv]; rfl
  have hcg := hi.2.1
  have hcl := hi.2.2
  have hp' : 45 ≤ s.m.c.pc ∧ s.m.c.pc ≤ 47 := by rw [hc]; omega
  have hr := hcl.r45 ⟨hp'.1, by omega⟩
  have hl := hcl.r45l hp'
  have := hcg.k2
  have hu : ∀ w i, (w = "u_id" ∨ w = "u_len") → bufRead t.buf t.m.g w i = t.m.g w i := by
    intro w i hw
    rw [bufRead_eq_bufDrain]
    refine bufDrain_at _ _ _ _ fun e he ⟨h1, _⟩ => ?_
    rcases hw with rfl | rfl
    · exact (htb.dev e he).1 h1
    · exact (htb.dev e he).2.1 h1
  obtain ⟨c1, c2, c3⟩ := hcg.us s.tl (Nat.le_refl _) (by omega)
  have e1 : s.m.g "u_id" (s.tl % N) = t.m.g "u_id" (s.tl % N) := by
    rw [hg, bufDrain_at _ _ _ _ fun e he ⟨h1, _⟩ => (htb.dev e he).1 h1]
  rw [e1] at c1 c2 c3
  refine ⟨s, hv, hi, ?_, hr, by omega, fun i => hu _ i (Or.inl rfl), fun i => hu _ i (Or.inr rfl),
    c1, c2, c3⟩
  rw [← hc, hl]; exact slot_wrap hdv _

end

/-- info: 'Devices.Virtq.join_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_reach

/-- info: 'Devices.Virtq.covered_flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covered_flushed

/-- info: 'Devices.Virtq.reap_reads_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reap_reads_filled

end Devices.Virtq
