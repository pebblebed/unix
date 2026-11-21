-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# files/pipe2_recs.lean

The pipe's second program (files/pipe2.lean): a pipe's words as a ring
and records, and what the stores of a take and a write do to them. The
pure part of the third layer of the invariant (files/pipe2_ring.lean),
of no program step (PLAN.md, p3, step 2b).

A pipe's words are read through `ps`, a record of them (`PS`): head, len,
the counts `rtot` and `wtot`, the oldest record's slot `rhead` and the
count `rcnt`, and as functions the ring (by offset), the history (by
byte number) and the records' lengths and fills (by slot). `PSOK`: head
and len in range, `wtot = rtot + len`, the ring's bytes from head the
history's from `rtot`, at most 16 records from a slot in range, their
lengths summing to len, each length at most its fill and each fill at
most a page (PIPE_BUF). A CPU's own buffers are `bf`.

* `ps_set_*`, `bf_set_*`: a store, as `ps` and `bf` see it; `ps_congr`,
  `bf_congr`: stores that agree on a pipe's cells agree on its words.
* `take_ok`: a take of at most the oldest record's length, the record
  gone when it empties, keeps a pipe clean; `tk_start`, the same of a
  taker's stores still to come at its store of head (`tkP1` ...).
* `wr_start`: at a writer's store of len, its bytes past the old len in
  the ring and past wtot in the history, the pipe with the stores to
  come (`wrP1` ...) is clean: a merge into the newest record whose fill
  leaves room, or a new record in a free slot. `ring_beyond`,
  `hist_beyond`: those bytes leave a clean pipe clean.
* `slot_out_rlen`, `slot_out_rfill`, `empty_rec`: an empty record in a
  free slot (pipe_write_fault); `mk_ok`: the maker's pipe.
-/

set_option warningAsError true
namespace Files.Pipe2
open Model

/-! ## A pipe's words -/

/-- A pipe's words. -/
structure PS where
  head : Nat
  len : Nat
  rtot : Nat
  wtot : Nat
  rhead : Nat
  rcnt : Nat
  ring : Nat → Nat
  hist : Nat → Nat
  rlen : Nat → Nat
  rfill : Nat → Nat

/-- Pipe `p`'s words in the store. -/
def ps (g : Store) (p : Nat) : PS where
  head := g "head" p
  len := g "len" p
  rtot := g "rtot" p
  wtot := g "wtot" p
  rhead := g "rhead" p
  rcnt := g "rcnt" p
  ring := fun x => g "ring" (p * 4096 + x % 4096)
  hist := fun k => g "hist" (k * 3 + p)
  rlen := fun x => g "rlen" (p * 16 + x % 16)
  rfill := fun x => g "rfill" (p * 16 + x % 16)

/-- A CPU's own buffers. -/
structure BF where
  rbuf : Nat → Nat
  ubuf : Nat → Nat
  wbuf : Nat → Nat

def bf (g : Store) (id : Nat) : BF where
  rbuf := fun j => g "rbuf" (id * 8192 + j % 8192)
  ubuf := fun j => g "ubuf" (id * 8192 + j % 8192)
  wbuf := fun j => g "wbuf" (id * 8192 + j % 8192)

/-- The pipe a CPU's `p` names, the one its `np` names, its buffers. -/
def Q (g : Store) (c : Cpu) : PS := ps g (c.l "p")
def QN (g : Store) (c : Cpu) : PS := ps g (c.l "np")
def B (g : Store) (c : Cpu) : BF := bf g c.id

/-- A slot of the records set. -/
def fupd16 (f : Nat → Nat) (s v : Nat) : Nat → Nat := fun x => if x % 16 = s % 16 then v else f x

/-- The lengths of `k` records from slot `rh`. -/
def recSum (f : Nat → Nat) (rh : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f (rh % 16) + recSum f (rh + 1) k

/-- A pipe's words as a ring and records. -/
def PSOK (q : PS) : Prop :=
  q.head < 4096 ∧ q.len ≤ 4096 ∧ q.wtot = q.rtot + q.len ∧
  (∀ j, j < q.len → q.ring ((q.head + j) % 4096) = q.hist (q.rtot + j)) ∧
  q.rhead < 16 ∧ q.rcnt ≤ 16 ∧ recSum q.rlen q.rhead q.rcnt = q.len ∧
  (∀ j, j < q.rcnt → q.rlen ((q.rhead + j) % 16) ≤ q.rfill ((q.rhead + j) % 16) ∧
    q.rfill ((q.rhead + j) % 16) ≤ 4096)

/-! ## The records' sum -/

theorem recSum_congr (f f' : Nat → Nat) (k : Nat) :
    ∀ a b, a % 16 = b % 16 → (∀ j, j < k → f ((a + j) % 16) = f' ((b + j) % 16)) →
      recSum f a k = recSum f' b k := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro a b hab hj
    simp only [recSum]
    have h0 := hj 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, ih (a + 1) (b + 1) (by omega) (fun j hj' => by
      have := hj (j + 1) (by omega)
      rwa [show a + (j + 1) = a + 1 + j by omega, show b + (j + 1) = b + 1 + j by omega] at this)]

/-- Slots the sum does not reach are not read. -/
theorem recSum_out (f f' : Nat → Nat) (a k : Nat)
    (hf : ∀ j, j < k → f' ((a + j) % 16) = f ((a + j) % 16)) : recSum f' a k = recSum f a k :=
  recSum_congr _ _ k a a rfl (fun j hj => hf j hj)

theorem recSum_last (f : Nat → Nat) (a k : Nat) :
    recSum f a (k + 1) = recSum f a k + f ((a + k) % 16) := by
  induction k generalizing a with
  | zero => simp [recSum]
  | succ k ih =>
    rw [recSum, ih (a + 1), recSum, show a + 1 + k = a + (k + 1) by omega]
    omega

theorem recSum_first_le (f : Nat → Nat) (a k : Nat) (hk : k ≠ 0) : f (a % 16) ≤ recSum f a k := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => simp only [recSum]; omega

/-! ## What a clean pipe gives -/

theorem PSOK.first_le {q : PS} (h : PSOK q) (hrc : q.rcnt ≠ 0) : q.rlen q.rhead ≤ q.len := by
  obtain ⟨-, -, -, -, hrh, -, hsum, -⟩ := h
  have := recSum_first_le q.rlen q.rhead q.rcnt hrc
  rw [Nat.mod_eq_of_lt hrh, hsum] at this
  exact this

/-- A byte of the ring within len is the history's. -/
theorem PSOK.byte {q : PS} (h : PSOK q) {j : Nat} (hj : j < q.len) :
    q.ring ((q.head + j) % 4096) = q.hist (q.rtot + j) :=
  h.2.2.2.1 j hj

/-! ## A taker's stores: the piece of `m` bytes from the oldest record -/

/-- The pipe after a take of `m` bytes of its oldest record, the record
gone when it empties. -/
def takeAll (q : PS) (m : Nat) : PS :=
  if q.rlen q.rhead = m then
    { q with head := (q.head + m) % 4096, len := q.len - m,
             rlen := fupd16 q.rlen q.rhead (q.rlen q.rhead - m), rtot := q.rtot + m,
             rhead := (q.rhead + 1) % 16, rcnt := q.rcnt - 1 }
  else
    { q with head := (q.head + m) % 4096, len := q.len - m,
             rlen := fupd16 q.rlen q.rhead (q.rlen q.rhead - m), rtot := q.rtot + m }

theorem fupd16_ne {f : Nat → Nat} {s v x : Nat} (h : x % 16 ≠ s % 16) : fupd16 f s v x = f x := by
  unfold fupd16; split
  · exact absurd ‹_› h
  · rfl

theorem fupd16_eq {f : Nat → Nat} {s v x : Nat} (h : x % 16 = s % 16) : fupd16 f s v x = v := by
  unfold fupd16; split
  · rfl
  · exact absurd h ‹_›

/-- The ring from a new head `m` bytes on. -/
theorem ring_shift {q : PS} {m : Nat}
    (hring : ∀ j, j < q.len → q.ring ((q.head + j) % 4096) = q.hist (q.rtot + j)) (hm : m ≤ q.len) :
    ∀ j, j < q.len - m → q.ring (((q.head + m) % 4096 + j) % 4096) = q.hist (q.rtot + m + j) := by
  intro j hj
  rw [show ((q.head + m) % 4096 + j) % 4096 = (q.head + (m + j)) % 4096 by omega,
    hring (m + j) (by omega), show q.rtot + (m + j) = q.rtot + m + j by omega]

/-- **A take keeps a pipe clean.** -/
theorem take_ok {q : PS} (h : PSOK q) (hrc : q.rcnt ≠ 0) {m : Nat} (hm : m ≤ q.rlen q.rhead) :
    PSOK (takeAll q m) := by
  have hfl := h.first_le hrc
  obtain ⟨hhd, hln, hwt, hring, hrh, hrc16, hsum, hfill⟩ := h
  obtain ⟨rc, hrcE⟩ : ∃ rc, q.rcnt = rc + 1 := ⟨q.rcnt - 1, by omega⟩
  rw [hrcE] at hsum hfill hrc16
  have hsum' : q.rlen q.rhead + recSum q.rlen (q.rhead + 1) rc = q.len := by
    rw [← hsum, recSum, Nat.mod_eq_of_lt hrh]
  have hrest : recSum (fupd16 q.rlen q.rhead (q.rlen q.rhead - m)) (q.rhead + 1) rc =
      recSum q.rlen (q.rhead + 1) rc :=
    recSum_out _ _ _ _ (fun j hj => fupd16_ne (by omega))
  have hsh := ring_shift (m := m) hring (by omega)
  unfold takeAll
  split
  · rename_i heq
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_, ?_, Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩ <;>
      dsimp only
    · omega
    · omega
    · exact hsh
    · omega
    · rw [hrcE, Nat.add_sub_cancel,
        recSum_congr _ (fupd16 q.rlen q.rhead (q.rlen q.rhead - m)) rc
          ((q.rhead + 1) % 16) (q.rhead + 1) (by omega) (fun j _ => by
            rw [show ((q.rhead + 1) % 16 + j) % 16 = (q.rhead + 1 + j) % 16 by omega]),
        hrest]
      omega
    · intro j hj
      rw [hrcE, Nat.add_sub_cancel] at hj
      rw [fupd16_ne (by omega), show ((q.rhead + 1) % 16 + j) % 16 = (q.rhead + (j + 1)) % 16 by omega]
      exact hfill (j + 1) (by omega)
  · refine ⟨Nat.mod_lt _ (by omega), ?_, ?_, ?_, hrh, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · omega
    · exact hsh
    · omega
    · rw [hrcE, recSum, hrest, fupd16_eq (by omega)]
      omega
    · intro j hj
      rw [hrcE] at hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.add_zero, fupd16_eq (by omega)]
        have := hfill 0 (by omega)
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hrh] at this ⊢
        omega
      · rw [fupd16_ne (by omega)]
        exact hfill j hj

/-! ## A store, as the pipe's words see it -/

/-- A cell of pipe `P`: one of its six words, a byte of its ring, an
entry of its history, a record's length or fill. -/
def pcell (P : Nat) (w : String) (i : Nat) : Prop :=
  ((w = "head" ∨ w = "len" ∨ w = "rtot" ∨ w = "wtot" ∨ w = "rhead" ∨ w = "rcnt") ∧ i = P) ∨
  (w = "ring" ∧ i / 4096 = P) ∨ (w = "hist" ∧ i % 3 = P) ∨
  ((w = "rlen" ∨ w = "rfill") ∧ i / 16 = P)

/-- The words the pipe's record reads. -/
def pipeW (w : String) : Bool :=
  ["head", "len", "rtot", "wtot", "rhead", "rcnt", "ring", "hist", "rlen", "rfill"].contains w

def bufW (w : String) : Bool := ["rbuf", "ubuf", "wbuf"].contains w

theorem ps_congr {g g' : Store} {P : Nat} (hP : P < 3) (h : ∀ w i, pcell P w i → g' w i = g w i) :
    ps g' P = ps g P := by
  unfold ps
  have e6 : ∀ w, (w = "head" ∨ w = "len" ∨ w = "rtot" ∨ w = "wtot" ∨ w = "rhead" ∨ w = "rcnt") →
      g' w P = g w P := fun w hw => h w P (Or.inl ⟨hw, rfl⟩)
  rw [e6 "head" (by simp), e6 "len" (by simp), e6 "rtot" (by simp), e6 "wtot" (by simp),
    e6 "rhead" (by simp), e6 "rcnt" (by simp)]
  congr 1
  · funext x; exact h _ _ (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · funext x; exact h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  · funext x; exact h _ _ (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by omega⟩)))
  · funext x; exact h _ _ (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by omega⟩)))

theorem bf_congr {g g' : Store} {id : Nat}
    (h : ∀ w i, ((w = "rbuf" ∨ w = "ubuf" ∨ w = "wbuf") ∧ i / 8192 = id) → g' w i = g w i) :
    bf g' id = bf g id := by
  unfold bf
  congr 1
  · funext x; exact h _ _ ⟨Or.inl rfl, by omega⟩
  · funext x; exact h _ _ ⟨Or.inr (Or.inl rfl), by omega⟩
  · funext x; exact h _ _ ⟨Or.inr (Or.inr rfl), by omega⟩

theorem ps_set_other (g : Store) {w : String} (i v P : Nat) (hw : pipeW w = false) :
    ps (g.set w i v) P = ps g P := by
  simp only [pipeW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hw
  unfold ps
  simp only [Store.set_def, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
    Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, false_and, ↓reduceIte]

theorem bf_set_other (g : Store) {w : String} (i v id : Nat) (hw : bufW w = false) :
    bf (g.set w i v) id = bf g id := by
  simp only [bufW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  unfold bf
  simp only [Store.set_def, Ne.symm h1, Ne.symm h2, Ne.symm h3, false_and, ↓reduceIte]

theorem ps_set_head (g : Store) (v P : Nat) :
    ps (g.set "head" P v) P = { ps g P with head := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_head_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "head" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_len (g : Store) (v P : Nat) :
    ps (g.set "len" P v) P = { ps g P with len := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_len_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "len" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_rtot (g : Store) (v P : Nat) :
    ps (g.set "rtot" P v) P = { ps g P with rtot := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_rtot_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "rtot" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_wtot (g : Store) (v P : Nat) :
    ps (g.set "wtot" P v) P = { ps g P with wtot := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_wtot_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "wtot" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_rhead (g : Store) (v P : Nat) :
    ps (g.set "rhead" P v) P = { ps g P with rhead := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_rhead_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "rhead" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_rcnt (g : Store) (v P : Nat) :
    ps (g.set "rcnt" P v) P = { ps g P with rcnt := v } := by
  unfold ps; simp [Store.set_def]

theorem ps_set_rcnt_ne (g : Store) {i P : Nat} (v : Nat) (h : P ≠ i) :
    ps (g.set "rcnt" i v) P = ps g P := by
  unfold ps; simp [Store.set_def, h]

theorem ps_set_ring (g : Store) (y v P : Nat) :
    ps (g.set "ring" (P * 4096 + y % 4096) v) P =
      { ps g P with ring := fun x => if x % 4096 = y % 4096 then v else (ps g P).ring x } := by
  unfold ps
  congr 1; funext x
  by_cases hx : x % 4096 = y % 4096
  · simp only [Store.set_def, hx, and_self, ↓reduceIte]
  · have : ¬ (P * 4096 + x % 4096 = P * 4096 + y % 4096) := by omega
    simp only [Store.set_def, this, hx, and_false, ↓reduceIte]

theorem ps_set_ring_ne (g : Store) {P' P : Nat} (y v : Nat) (h : P ≠ P') :
    ps (g.set "ring" (P' * 4096 + y % 4096) v) P = ps g P := by
  unfold ps
  congr 1; funext x
  have : ¬ (P * 4096 + x % 4096 = P' * 4096 + y % 4096) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem ps_set_hist (g : Store) (y v P : Nat) :
    ps (g.set "hist" (y * 3 + P) v) P =
      { ps g P with hist := fun x => if x = y then v else (ps g P).hist x } := by
  unfold ps
  congr 1; funext x
  by_cases hx : x = y
  · subst hx; simp only [Store.set_def, and_self, ↓reduceIte]
  · have : ¬ (x * 3 + P = y * 3 + P) := by omega
    simp only [Store.set_def, this, hx, and_false, ↓reduceIte]

theorem ps_set_hist_ne (g : Store) {P' P : Nat} (y v : Nat) (hP : P < 3) (hP' : P' < 3)
    (h : P ≠ P') : ps (g.set "hist" (y * 3 + P') v) P = ps g P := by
  unfold ps
  congr 1; funext x
  have : ¬ (x * 3 + P = y * 3 + P') := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem ps_set_rlen (g : Store) (s v P : Nat) (hs : s < 16) :
    ps (g.set "rlen" (P * 16 + s) v) P = { ps g P with rlen := fupd16 (ps g P).rlen s v } := by
  unfold ps
  congr 1; funext x
  by_cases hx : x % 16 = s % 16
  · rw [fupd16_eq hx]
    have : P * 16 + x % 16 = P * 16 + s := by omega
    simp only [Store.set_def, this, and_self, ↓reduceIte]
  · rw [fupd16_ne hx]
    have : ¬ (P * 16 + x % 16 = P * 16 + s) := by omega
    simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem ps_set_rlen_ne (g : Store) {P' P : Nat} (s v : Nat) (hs : s < 16) (h : P ≠ P') :
    ps (g.set "rlen" (P' * 16 + s) v) P = ps g P := by
  unfold ps
  congr 1; funext x
  have : ¬ (P * 16 + x % 16 = P' * 16 + s) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem ps_set_rfill (g : Store) (s v P : Nat) (hs : s < 16) :
    ps (g.set "rfill" (P * 16 + s) v) P = { ps g P with rfill := fupd16 (ps g P).rfill s v } := by
  unfold ps
  congr 1; funext x
  by_cases hx : x % 16 = s % 16
  · rw [fupd16_eq hx]
    have : P * 16 + x % 16 = P * 16 + s := by omega
    simp only [Store.set_def, this, and_self, ↓reduceIte]
  · rw [fupd16_ne hx]
    have : ¬ (P * 16 + x % 16 = P * 16 + s) := by omega
    simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem ps_set_rfill_ne (g : Store) {P' P : Nat} (s v : Nat) (hs : s < 16) (h : P ≠ P') :
    ps (g.set "rfill" (P' * 16 + s) v) P = ps g P := by
  unfold ps
  congr 1; funext x
  have : ¬ (P * 16 + x % 16 = P' * 16 + s) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem bf_set_rbuf (g : Store) (j v id : Nat) :
    bf (g.set "rbuf" (id * 8192 + j) v) id =
      { bf g id with rbuf := fun x => if x % 8192 = j then v else (bf g id).rbuf x } := by
  unfold bf
  congr 1; funext x
  by_cases hx : x % 8192 = j
  · simp only [Store.set_def, hx, and_self, ↓reduceIte]
  · have : ¬ (id * 8192 + x % 8192 = id * 8192 + j) := by omega
    simp only [Store.set_def, this, hx, and_false, ↓reduceIte]

theorem bf_set_ubuf (g : Store) (j v id : Nat) :
    bf (g.set "ubuf" (id * 8192 + j) v) id =
      { bf g id with ubuf := fun x => if x % 8192 = j then v else (bf g id).ubuf x } := by
  unfold bf
  congr 1; funext x
  by_cases hx : x % 8192 = j
  · simp only [Store.set_def, hx, and_self, ↓reduceIte]
  · have : ¬ (id * 8192 + x % 8192 = id * 8192 + j) := by omega
    simp only [Store.set_def, this, hx, and_false, ↓reduceIte]

theorem bf_set_wbuf (g : Store) (j v id : Nat) :
    bf (g.set "wbuf" (id * 8192 + j) v) id =
      { bf g id with wbuf := fun x => if x % 8192 = j then v else (bf g id).wbuf x } := by
  unfold bf
  congr 1; funext x
  by_cases hx : x % 8192 = j
  · simp only [Store.set_def, hx, and_self, ↓reduceIte]
  · have : ¬ (id * 8192 + x % 8192 = id * 8192 + j) := by omega
    simp only [Store.set_def, this, hx, and_false, ↓reduceIte]

theorem bf_set_rbuf_ne (g : Store) {id' id : Nat} (j v : Nat) (hj : j < 8192) (h : id ≠ id') :
    bf (g.set "rbuf" (id' * 8192 + j) v) id = bf g id := by
  unfold bf
  congr 1; funext x
  have : ¬ (id * 8192 + x % 8192 = id' * 8192 + j) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem bf_set_ubuf_ne (g : Store) {id' id : Nat} (j v : Nat) (hj : j < 8192) (h : id ≠ id') :
    bf (g.set "ubuf" (id' * 8192 + j) v) id = bf g id := by
  unfold bf
  congr 1; funext x
  have : ¬ (id * 8192 + x % 8192 = id' * 8192 + j) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem bf_set_wbuf_ne (g : Store) {id' id : Nat} (j v : Nat) (hj : j < 8192) (h : id ≠ id') :
    bf (g.set "wbuf" (id' * 8192 + j) v) id = bf g id := by
  unfold bf
  congr 1; funext x
  have : ¬ (id * 8192 + x % 8192 = id' * 8192 + j) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

/-! ## The stores still to come, in a window -/

/-- A taker's stores still to come (pipe_commit's, of `m` bytes;
pipe_read's, of `t`), from its store of len (1), of the record's length
(2), of rtot (3), of the record's slot and the count once the record
empties (4), of the count alone (5), with its loads `rh`, `rl`, `ln`,
`gt` and `rc`. -/
def tkP5 (q : PS) (rc : Nat) : PS := { q with rcnt := rc - 1 }
def tkP4 (q : PS) (rh rl m : Nat) : PS :=
  if rl = m then { q with rhead := (rh + 1) % 16, rcnt := q.rcnt - 1 } else q
def tkP3 (q : PS) (rh rl gt m : Nat) : PS := tkP4 { q with rtot := gt + m } rh rl m
def tkP2 (q : PS) (rh rl gt m : Nat) : PS :=
  tkP3 { q with rlen := fupd16 q.rlen rh (rl - m) } rh rl gt m
def tkP1 (q : PS) (rh rl ln gt m : Nat) : PS := tkP2 { q with len := ln - m } rh rl gt m

/-- A writer's, from its store of wtot (1), of the record's length (2),
of its fill (3), of the count, a new record's (4): a merge (`mg` not 0)
adds `k` to the newest record, slot `lt`, whose fill was `lf`; a new
record is at the slot after the newest, `rc` records held. -/
def wrP4 (q : PS) (rc : Nat) : PS := { q with rcnt := rc + 1 }
def wrP3 (q : PS) (mg rc k lt lf : Nat) : PS :=
  if mg = 0 then wrP4 { q with rfill := fupd16 q.rfill ((q.rhead + rc) % 16) k } rc
  else { q with rfill := fupd16 q.rfill lt (lf + k) }
def wrP2 (q : PS) (mg rc k lt lf : Nat) : PS :=
  if mg = 0 then wrP3 { q with rlen := fupd16 q.rlen ((q.rhead + rc) % 16) k } mg rc k lt lf
  else wrP3 { q with rlen := fupd16 q.rlen lt (q.rlen lt + k) } mg rc k lt lf
def wrP1 (q : PS) (mg rc k lt lf gt : Nat) : PS := wrP2 { q with wtot := gt + k } mg rc k lt lf

/-- **A taker's window opens on a clean pipe and closes on one.** At its
store of head, of a pipe clean before it, with the CPU's loads the
pipe's words and its count at most the oldest record's length. -/
theorem tk_start (q : PS) (h : PSOK q) (hrc : q.rcnt ≠ 0) {rh rl hd ln gt m : Nat}
    (hrh : rh = q.rhead) (hrl : rl = q.rlen rh) (hm : m ≤ rl)
    (hhd : hd = q.head) (hln : ln = q.len) (hgt : gt = q.rtot) :
    PSOK (tkP1 { q with head := (hd + m) % 4096 } rh rl ln gt m) := by
  subst hrh hhd hln hgt
  have e : tkP1 { q with head := (q.head + m) % 4096 } q.rhead rl q.len q.rtot m = takeAll q m := by
    simp only [tkP1, tkP2, tkP3, tkP4, takeAll, hrl]
  rw [e]; exact take_ok h hrc (by omega)

/-- The bytes a write puts past len, and the history past wtot, leave a
clean pipe clean. -/
theorem ring_beyond {q : PS} (h : PSOK q) (y v : Nat)
    (hy : ∀ j, j < q.len → (q.head + j) % 4096 ≠ y % 4096) :
    PSOK { q with ring := fun x => if x % 4096 = y % 4096 then v else q.ring x } := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, fun j hj => ?_, a5⟩
  dsimp only at hj ⊢
  have hne : ¬ ((q.head + j) % 4096 % 4096 = y % 4096) := by rw [Nat.mod_mod]; exact hy j hj
  simp only [hne, ↓reduceIte]
  exact a4 j hj

theorem hist_beyond {q : PS} (h : PSOK q) (y v : Nat) (hy : q.wtot ≤ y) :
    PSOK { q with hist := fun x => if x = y then v else q.hist x } := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, fun j hj => ?_, a5⟩
  dsimp only at hj ⊢
  have hne : ¬ (q.rtot + j = y) := by omega
  simp only [hne, ↓reduceIte]
  exact a4 j hj

/-- **A writer's window.** At its store of len (the bytes already in the
ring past the old len and in the history past wtot), the pipe with the
stores to come is clean: a merge into the newest record whose fill
leaves room, or a new record in a free slot. -/
theorem wr_start (q : PS) (h : PSOK q) {mg rc k lt lf gt ln hd : Nat}
    (hln : ln = q.len) (hgt : gt = q.wtot) (hhd : hd = q.head) (hk : ln + k ≤ 4096)
    (hbytes : ∀ x, x < k → q.ring ((hd + ln + x) % 4096) = q.hist (gt + x))
    (hrc : rc = q.rcnt)
    (hmg : mg ≠ 0 → rc ≠ 0 ∧ lt = (q.rhead + (rc - 1)) % 16 ∧ lf = q.rfill lt ∧ lf + k ≤ 4096)
    (hnew : mg = 0 → rc < 16) :
    PSOK (wrP1 { q with len := ln + k } mg rc k lt lf gt) := by
  obtain ⟨hhd0, hln0, hwt, hring, hrh, hrc16, hsum, hfill⟩ := h
  have hringK : ∀ j, j < ln + k →
      q.ring ((q.head + j) % 4096) = q.hist (q.rtot + j) := by
    intro j hj
    by_cases hjl : j < ln
    · exact hring j (by omega)
    · have := hbytes (j - ln) (by omega)
      rw [show hd + ln + (j - ln) = q.head + j by omega,
        show gt + (j - ln) = q.rtot + j by omega] at this
      exact this
  unfold wrP1 wrP2 wrP3
  by_cases hm : mg = 0
  · -- a new record, at the slot after the newest
    have hlt := hnew hm
    simp only [hm, ↓reduceIte, wrP4]
    refine ⟨hhd0, ?_, ?_, hringK, hrh, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · omega
    · omega
    · rw [recSum_last, recSum_out q.rlen _ _ _ (fun j hj => fupd16_ne (by omega)),
        fupd16_eq (by omega), hrc, hsum]
      omega
    · intro j hj
      by_cases hjr : j = rc
      · subst hjr
        rw [fupd16_eq (by omega), fupd16_eq (by omega)]
        omega
      · rw [fupd16_ne (by omega), fupd16_ne (by omega)]
        exact hfill j (by omega)
  · -- a merge into the newest record
    obtain ⟨hrc0, hlt, hlf, hlfk⟩ := hmg hm
    simp only [hm, ↓reduceIte]
    obtain ⟨r', hr'⟩ : ∃ r', rc = r' + 1 := ⟨rc - 1, by omega⟩
    have hlast : (q.rhead + r') % 16 = lt := by rw [hlt, hr']; rfl
    refine ⟨hhd0, ?_, ?_, hringK, hrh, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · omega
    · omega
    · rw [← hrc, hr', recSum_last, recSum_out q.rlen _ _ _ (fun j hj => fupd16_ne (by omega)),
        fupd16_eq (by omega)]
      have hs := hsum
      rw [← hrc, hr', recSum_last, hlast] at hs
      omega
    · intro j hj
      by_cases hjr : (q.rhead + j) % 16 = lt
      · rw [fupd16_eq (by omega), fupd16_eq (by omega)]
        have hf := hfill j (by omega)
        rw [hjr] at hf
        omega
      · rw [fupd16_ne (by omega), fupd16_ne (by omega)]
        exact hfill j (by omega)

/-- A record's length or fill at a slot the records do not reach. -/
theorem slot_out_rlen {q : PS} (h : PSOK q) (s v : Nat)
    (hs : ∀ j, j < q.rcnt → (q.rhead + j) % 16 % 16 ≠ s % 16) :
    PSOK { q with rlen := fupd16 q.rlen s v } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, ?_, fun j hj => ?_⟩ <;> dsimp only
  · rw [recSum_out q.rlen _ _ _ (fun j hj => fupd16_ne (hs j hj))]; exact a7
  · rw [fupd16_ne (hs j hj)]; exact a8 j hj

theorem slot_out_rfill {q : PS} (h : PSOK q) (s v : Nat)
    (hs : ∀ j, j < q.rcnt → (q.rhead + j) % 16 % 16 ≠ s % 16) :
    PSOK { q with rfill := fupd16 q.rfill s v } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, fun j hj => ?_⟩
  dsimp only
  rw [fupd16_ne (hs j hj)]; exact a8 j hj

/-- An empty record in the slot after the newest. -/
theorem empty_rec {q : PS} (h : PSOK q) (hrc : q.rcnt < 16)
    (h0 : q.rlen ((q.rhead + q.rcnt) % 16) = 0) (h1 : q.rfill ((q.rhead + q.rcnt) % 16) = 0) :
    PSOK { q with rcnt := q.rcnt + 1 } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, by dsimp only; omega, ?_, fun j hj => ?_⟩ <;> dsimp only
  · rw [recSum_last, a7, h0]; rfl
  · dsimp only at hj
    by_cases hjr : j = q.rcnt
    · subst hjr; rw [h0, h1]; omega
    · exact a8 j (by omega)

/-- The maker's pipe: no byte, no record, rtot at wtot. -/
theorem mk_ok {q : PS} (h0 : q.head = 0) (h1 : q.len = 0) (h2 : q.rhead = 0) (h3 : q.rcnt = 0)
    {v : Nat} (h4 : v = q.wtot) : PSOK { q with rtot := v } := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun j hj => ?_,
    by dsimp only; omega, by dsimp only; omega, ?_, fun j hj => ?_⟩ <;> dsimp only at *
  · omega
  · rw [h3, h1]; rfl
  · omega

end Files.Pipe2
