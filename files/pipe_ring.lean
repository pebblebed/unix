-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_safe

/-!
# files/pipe_ring.lean

The pipe's program (files/pipe.lean): its ring and the history of its
bytes. The third layer of the invariant, over files/pipe_lock.lean's
and files/pipe_safe.lean's: its statement and the instructions a
table covers. files/pipe_ring_step.lean has the others and
files/pipe_bytes.lean the theorems of the reachable states.

`hist[k * 3 + p]` is a ghost: the `k`th byte ever written to pipe `p`;
`wtot` and `rtot` count the bytes written and read. `RingOK`: head and
len in range, `wtot = rtot + len`, and the ring's bytes from head are
the history's from `rtot`. The invariant `RI`:

* a pipe is `Clean` (its words are such a ring) unless a CPU is in one
  of three windows on it (`dirtyOn`): the maker between its stores of
  head and of rtot, a reader between its stores of head and of rtot, a
  writer between its stores of len and of wtot;
* each CPU's facts at its pc (`SecOK`): the names of pipes are at most
  NP; what a reader, a writer or the maker has loaded is still the
  word; a reader has copied `i` bytes of the history from `gt` to its
  buffer, a writer `i` bytes of its buffer to the ring and to the
  history from `gt`; in a window, the ring that the stores to come
  will leave; a write of at most PIPE_BUF bytes is the whole of its
  call (`w2`, `w8`, `w13`).

What is here: `RI_init`; `RI.quiet`, 301 of the 366 instructions by
`quiet3_table` (an instruction that writes none of the words, assigns
no name of a pipe, and keeps every fact's locals); `act_excl`, two
CPUs are not both at one pipe's cells (a maker is alone, two sections
are one CPU's), whence another CPU's facts survive a step
(`SecOK.frame`, `foot_excl`); `RI.pure` and `RI.write`, the lemmas the
other 65 instructions (`special3`) go through.
files/pipe_sim.py's `check_ring_pc` checks the same clauses on
executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The ring -/

/-- A ring of pipe `p` with head `hd`, `ln` bytes, `rt` read and `wt`
written: in range, counted, and its bytes the history's from `rt`. -/
def RingOK (g : Store) (p hd ln rt wt : Nat) : Prop :=
  hd < 4096 ∧ ln ≤ 4096 ∧ wt = rt + ln ∧
  ∀ j, j < ln → g "ring" (p * 4096 + (hd + j) % 4096) = g "hist" ((rt + j) * 3 + p)

/-- The ring as the pipe's words have it. -/
def Clean (g : Store) (p : Nat) : Prop :=
  RingOK g p (g "head" p) (g "len" p) (g "rtot" p) (g "wtot" p)

/-- The three windows in which a pipe's words are not its ring's: the
maker's between its stores of head and of rtot, a reader's between its
stores of head and of rtot, a writer's between its stores of len and of
wtot. -/
def dirtyOn (c : Cpu) (p : Nat) : Prop :=
  (c.l "np" = p ∧ inR [(11, 13)] c.pc = true) ∨ (c.l "p" = p ∧ inR [(80, 81), (197, 197)] c.pc = true)

/-- Where a CPU's facts read its pipe's words: inside a section. -/
def secPc (pc : Nat) : Bool := inR [(65, 82), (149, 155), (183, 199)] pc

/-- What a CPU knows at its pc: the bound of a pipe's name; the
maker's stores; a reader's and a writer's loads, counts and copies. -/
structure SecOK (g : Store) (c : Cpu) : Prop where
  b_re : c.l "re" ≤ 2
  b_we : c.l "we" ≤ 2
  b_np : c.l "np" ≤ 2
  b_p : c.l "p" ≤ 2
  m1 : inR [(11, 13)] c.pc = true → g "head" (c.l "np") = 0
  m2 : inR [(12, 13)] c.pc = true → g "len" (c.l "np") = 0
  m3 : inR [(13, 13)] c.pc = true → c.l "gt" = g "wtot" (c.l "np")
  r0 : inR [(54, 113)] c.pc = true → c.l "n" < 4098
  r1 : inR [(66, 80)] c.pc = true → c.l "ln" = g "len" (c.l "p")
  r2 : inR [(68, 68)] c.pc = true → c.l "got" = c.l "n"
  r3 : inR [(70, 70)] c.pc = true → c.l "got" = c.l "ln"
  r4 : inR [(71, 82)] c.pc = true → c.l "got" ≤ c.l "ln" ∧ c.l "got" ≤ c.l "n"
  r5 : inR [(72, 79)] c.pc = true → c.l "hd" = g "head" (c.l "p")
  r6 : inR [(73, 81)] c.pc = true → c.l "gt" = g "rtot" (c.l "p")
  r7 : inR [(74, 78)] c.pc = true → c.l "i" ≤ c.l "got"
  r8 : inR [(75, 77)] c.pc = true → c.l "i" < c.l "got"
  r9 : inR [(79, 82)] c.pc = true → c.l "i" = c.l "got"
  r10 : inR [(74, 82)] c.pc = true → ∀ j, j < c.l "i" →
    g "rbuf" (c.id * 8192 + j) = g "hist" ((c.l "gt" + j) * 3 + c.l "p")
  r11 : inR [(76, 76)] c.pc = true → c.l "c" = g "hist" ((c.l "gt" + c.l "i") * 3 + c.l "p")
  r12 : inR [(77, 77)] c.pc = true →
    g "rbuf" (c.id * 8192 + c.l "i") = g "hist" ((c.l "gt" + c.l "i") * 3 + c.l "p")
  r13 : inR [(80, 81)] c.pc = true →
    RingOK g (c.l "p") (g "head" (c.l "p")) (c.l "ln" - c.l "got") (c.l "gt" + c.l "got")
      (g "wtot" (c.l "p"))
  r14 : inR [(81, 81)] c.pc = true → g "len" (c.l "p") = c.l "ln" - c.l "got"
  r15 : inR [(82, 82)] c.pc = true → g "rtot" (c.l "p") = c.l "gt" + c.l "got"
  w0 : inR [(120, 203)] c.pc = true → c.l "n" < 4098
  w1 : inR [(123, 124)] c.pc = true → c.l "i" < c.l "n"
  w2 : inR [(128, 201)] c.pc = true → c.l "n" ≤ 4096 → c.l "done" = 0 ∨ c.l "done" = c.l "n"
  w3 : inR [(129, 198)] c.pc = true → c.l "done" < c.l "n"
  w4 : inR [(150, 155), (183, 196)] c.pc = true →
    c.l "ln" = g "len" (c.l "p") ∧ c.l "ln" ≤ 4096
  w5 : inR [(151, 155), (183, 199)] c.pc = true → c.l "room" = 4096 - c.l "ln"
  w6 : inR [(152, 152)] c.pc = true → c.l "need" = 1
  w7 : inR [(153, 153)] c.pc = true → c.l "n" ≤ 4096
  w8 : inR [(155, 155), (183, 198)] c.pc = true → c.l "n" ≤ 4096 → c.l "need" = c.l "n"
  w9 : inR [(183, 198)] c.pc = true → c.l "need" ≤ c.l "room"
  w10 : inR [(184, 184)] c.pc = true → c.l "k" = c.l "n" - c.l "done"
  w11 : inR [(185, 185)] c.pc = true → c.l "room" < c.l "n" - c.l "done"
  w12 : inR [(186, 186)] c.pc = true →
    c.l "k" = c.l "room" ∧ c.l "room" < c.l "n" - c.l "done"
  w13 : inR [(187, 198)] c.pc = true →
    c.l "k" ≤ c.l "room" ∧ c.l "k" ≤ c.l "n" - c.l "done" ∧ (c.l "n" ≤ 4096 → c.l "k" = c.l "n")
  w14 : inR [(188, 196)] c.pc = true → c.l "hd" = g "head" (c.l "p")
  w15 : inR [(189, 197)] c.pc = true → c.l "gt" = g "wtot" (c.l "p")
  w16 : inR [(190, 195)] c.pc = true → c.l "i" ≤ c.l "k"
  w17 : inR [(191, 194)] c.pc = true → c.l "i" < c.l "k"
  w18 : inR [(196, 198)] c.pc = true → c.l "i" = c.l "k"
  w19 : inR [(190, 198)] c.pc = true → ∀ j, j < c.l "i" →
    g "ring" (c.l "p" * 4096 + (c.l "hd" + c.l "ln" + j) % 4096) =
      g "hist" ((c.l "gt" + j) * 3 + c.l "p") ∧
    g "hist" ((c.l "gt" + j) * 3 + c.l "p") = g "wbuf" (c.id * 8192 + (c.l "done" + j))
  w20 : inR [(192, 194)] c.pc = true → c.l "c" = g "wbuf" (c.id * 8192 + (c.l "done" + c.l "i"))
  w21 : inR [(193, 194)] c.pc = true →
    g "ring" (c.l "p" * 4096 + (c.l "hd" + c.l "ln" + c.l "i") % 4096) = c.l "c"
  w22 : inR [(194, 194)] c.pc = true → g "hist" ((c.l "gt" + c.l "i") * 3 + c.l "p") = c.l "c"
  w23 : inR [(197, 197)] c.pc = true →
    g "len" (c.l "p") = c.l "ln" + c.l "k" ∧
    RingOK g (c.l "p") (g "head" (c.l "p")) (c.l "ln" + c.l "k") (g "rtot" (c.l "p"))
      (c.l "gt" + c.l "k")
  w24 : inR [(198, 198)] c.pc = true → g "wtot" (c.l "p") = c.l "gt" + c.l "k"
  r16 : inR [(69, 70)] c.pc = true → c.l "ln" < c.l "n"
  w25 : inR [(154, 154)] c.pc = true → c.l "need" = c.l "n"

/-- The ring's invariant: every CPU's facts, the boxes' bound, and
every pipe outside the three windows clean. -/
structure RI (s : Sys n) : Prop where
  sec : ∀ c, SecOK s.g (s.cpu c)
  box : s.g "boxr" 0 ≤ 2 ∧ s.g "boxw" 0 ≤ 2
  clean : ∀ p, p ≠ 0 → p ≤ 2 → (∀ c, ¬ dirtyOn (s.cpu c) p) → Clean s.g p

theorem RI_init : RI (init n) where
  sec := fun c => by constructor <;> simp [init, inR]
  box := by simp [init]
  clean := fun p _ _ _ => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [init]

/-! ## Another CPU's facts -/

/-- A cell of pipe `P`: one of its four words, a byte of its ring, an
entry of its history. -/
def pcell (P : Nat) (w : String) (i : Nat) : Prop :=
  ((w = "head" ∨ w = "len" ∨ w = "rtot" ∨ w = "wtot") ∧ i = P) ∨
  (w = "ring" ∧ i / 4096 = P) ∨ (w = "hist" ∧ i % 3 = P)

/-- A CPU that reads or writes pipe `P`'s cells: its maker at its
stores, or a CPU in a section of it. -/
def act (c : Cpu) (P : Nat) : Prop :=
  (inR [(10, 13)] c.pc = true ∧ c.l "np" = P) ∨ (secPc c.pc = true ∧ c.l "p" = P)

/-- The cells a CPU's facts read and its stores write: its pipe's, and
its own two buffers. -/
def foot (c : Cpu) (w : String) (i : Nat) : Prop :=
  (∃ P, act c P ∧ pcell P w i) ∨ ((w = "rbuf" ∨ w = "wbuf") ∧ i / 8192 = c.id)

theorem RingOK.frame {g g' : Store} {p hd ln rt wt : Nat} (h : RingOK g p hd ln rt wt)
    (hr : ∀ x, g' "ring" (p * 4096 + x % 4096) = g "ring" (p * 4096 + x % 4096))
    (hh : ∀ x, g' "hist" (x * 3 + p) = g "hist" (x * 3 + p)) : RingOK g' p hd ln rt wt :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => by rw [hr, hh]; exact h.2.2.2 j hj⟩

macro "sub_sec" : tactic =>
  `(tactic| (simp only [secPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at *; omega))

theorem SecOK.frame {g g' : Store} {c : Cpu} (h : SecOK g c)
    (hg : ∀ w i, foot c w i → g' w i = g w i) : SecOK g' c := by
  have hp2 := h.b_p
  have hM : inR [(11, 13)] c.pc = true → g' "head" (c.l "np") = g "head" (c.l "np") ∧
      g' "len" (c.l "np") = g "len" (c.l "np") ∧ g' "wtot" (c.l "np") = g "wtot" (c.l "np") := by
    intro hr
    have ha : act c (c.l "np") := Or.inl ⟨by sub_sec, rfl⟩
    exact ⟨hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inl rfl, rfl⟩⟩),
      hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩⟩),
      hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩⟩)⟩
  have hS : secPc c.pc = true →
      g' "head" (c.l "p") = g "head" (c.l "p") ∧ g' "len" (c.l "p") = g "len" (c.l "p") ∧
      g' "rtot" (c.l "p") = g "rtot" (c.l "p") ∧ g' "wtot" (c.l "p") = g "wtot" (c.l "p") ∧
      (∀ x, g' "ring" (c.l "p" * 4096 + x % 4096) = g "ring" (c.l "p" * 4096 + x % 4096)) ∧
      (∀ x, g' "hist" (x * 3 + c.l "p") = g "hist" (x * 3 + c.l "p")) := by
    intro hs
    have ha : act c (c.l "p") := Or.inr ⟨hs, rfl⟩
    exact ⟨hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inl rfl, rfl⟩⟩),
      hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩⟩),
      hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩⟩),
      hg _ _ (Or.inl ⟨_, ha, Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩⟩),
      fun x => hg _ _ (Or.inl ⟨_, ha, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩),
      fun x => hg _ _ (Or.inl ⟨_, ha, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩)⟩
  have hB : ∀ j, j < 8192 → g' "rbuf" (c.id * 8192 + j) = g "rbuf" (c.id * 8192 + j) ∧
      g' "wbuf" (c.id * 8192 + j) = g "wbuf" (c.id * 8192 + j) := fun j hj =>
    ⟨hg _ _ (Or.inr ⟨Or.inl rfl, by omega⟩), hg _ _ (Or.inr ⟨Or.inr rfl, by omega⟩)⟩
  refine ⟨h.b_re, h.b_we, h.b_np, h.b_p, ?_, ?_, ?_, h.r0, ?_, h.r2, h.r3, h.r4, ?_, ?_, h.r7,
    h.r8, h.r9, ?_, ?_, ?_, ?_, ?_, ?_, h.w0, h.w1, h.w2, h.w3, ?_, h.w5, h.w6, h.w7, h.w8, h.w9,
    h.w10, h.w11, h.w12, h.w13, ?_, ?_, h.w16, h.w17, h.w18, ?_, ?_, ?_, ?_, ?_, ?_, h.r16, h.w25⟩
  · intro hr; rw [(hM hr).1]; exact h.m1 hr
  · intro hr; rw [(hM (by sub_sec)).2.1]; exact h.m2 hr
  · intro hr; rw [(hM (by sub_sec)).2.2]; exact h.m3 hr
  · intro hr; rw [(hS (by sub_sec)).2.1]; exact h.r1 hr
  · intro hr; rw [(hS (by sub_sec)).1]; exact h.r5 hr
  · intro hr; rw [(hS (by sub_sec)).2.2.1]; exact h.r6 hr
  · intro hr j hj
    have hs := hS (by sub_sec)
    have h4 := h.r4 (by sub_sec); have h0 := h.r0 (by sub_sec)
    have hi : c.l "i" ≤ c.l "got" := by
      by_cases e : inR [(74, 78)] c.pc = true
      · exact h.r7 e
      · exact Nat.le_of_eq (h.r9 (by sub_sec))
    rw [(hB j (by omega)).1, hs.2.2.2.2.2]; exact h.r10 hr j hj
  · intro hr; rw [(hS (by sub_sec)).2.2.2.2.2]; exact h.r11 hr
  · intro hr
    have hs := hS (by sub_sec)
    have h4 := h.r4 (by sub_sec); have h0 := h.r0 (by sub_sec); have h8 := h.r8 (by sub_sec)
    rw [(hB _ (by omega)).1, hs.2.2.2.2.2]; exact h.r12 hr
  · intro hr
    have hs := hS (by sub_sec)
    rw [hs.1, hs.2.2.2.1]; exact (h.r13 hr).frame hs.2.2.2.2.1 hs.2.2.2.2.2
  · intro hr; rw [(hS (by sub_sec)).2.1]; exact h.r14 hr
  · intro hr; rw [(hS (by sub_sec)).2.2.1]; exact h.r15 hr
  · intro hr; rw [(hS (by sub_sec)).2.1]; exact h.w4 hr
  · intro hr; rw [(hS (by sub_sec)).1]; exact h.w14 hr
  · intro hr; rw [(hS (by sub_sec)).2.2.2.1]; exact h.w15 hr
  · intro hr j hj
    have hs := hS (by sub_sec)
    have h13 := h.w13 (by sub_sec); have h0 := h.w0 (by sub_sec); have h3 := h.w3 (by sub_sec)
    have hi : c.l "i" ≤ c.l "k" := by
      by_cases e : inR [(190, 195)] c.pc = true
      · exact h.w16 e
      · exact Nat.le_of_eq (h.w18 (by sub_sec))
    rw [(hB _ (by omega)).2, hs.2.2.2.2.1, hs.2.2.2.2.2]; exact h.w19 hr j hj
  · intro hr
    have h13 := h.w13 (by sub_sec); have h0 := h.w0 (by sub_sec); have h3 := h.w3 (by sub_sec)
    have h17 := h.w17 (by sub_sec)
    rw [(hB _ (by omega)).2]; exact h.w20 hr
  · intro hr; rw [(hS (by sub_sec)).2.2.2.2.1]; exact h.w21 hr
  · intro hr; rw [(hS (by sub_sec)).2.2.2.2.2]; exact h.w22 hr
  · intro hr
    have hs := hS (by sub_sec)
    rw [hs.1, hs.2.1, hs.2.2.1]
    exact ⟨(h.w23 hr).1, (h.w23 hr).2.frame hs.2.2.2.2.1 hs.2.2.2.2.2⟩
  · intro hr; rw [(hS (by sub_sec)).2.2.2.1]; exact h.w24 hr

/-! ## A step that writes none of the ring's words -/

/-- The words the facts read. -/
def ringW (w : String) : Bool :=
  ["head", "len", "rtot", "wtot", "ring", "hist", "rbuf", "wbuf"].contains w

theorem pcell_ringW {P : Nat} {w : String} {i : Nat} (h : pcell P w i) : ringW w = true := by
  rcases h with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · rcases hw with e | e | e | e <;> rw [e] <;> decide
  · rw [hw]; decide
  · rw [hw]; decide

theorem foot_ringW {c : Cpu} {w : String} {i : Nat} (h : foot c w i) : ringW w = true := by
  rcases h with ⟨P, -, hc⟩ | ⟨hw, -⟩
  · exact pcell_ringW hc
  · rcases hw with e | e <;> rw [e] <;> decide

theorem Clean.frame {g g' : Store} {q : Nat} (h : Clean g q) (hq : q ≤ 2)
    (hg : ∀ w i, pcell q w i → g' w i = g w i) : Clean g' q := by
  show RingOK g' q (g' "head" q) (g' "len" q) (g' "rtot" q) (g' "wtot" q)
  rw [hg _ _ (Or.inl ⟨Or.inl rfl, rfl⟩), hg _ _ (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩),
    hg _ _ (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩),
    hg _ _ (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩)]
  exact RingOK.frame h (fun x => hg _ _ (Or.inr (Or.inl ⟨rfl, by omega⟩)))
    (fun x => hg _ _ (Or.inr (Or.inr ⟨rfl, by omega⟩)))

theorem RI.pure (h : RI s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ w i, ringW w = true → g' w i = s.g w i)
    (hbox : g' "boxr" 0 ≤ 2 ∧ g' "boxw" 0 ≤ 2)
    (hd : ∀ q, dirtyOn (s.cpu k) q → dirtyOn c' q)
    (hown : SecOK g' c') : RI { s with g := g', cpu := upd s.cpu k c' } where
  sec := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.sec c).frame (fun w i hf => hw w i (foot_ringW hf))
  box := hbox
  clean := fun p hp hp2 hnd => by
    have hpre : ∀ c, ¬ dirtyOn (s.cpu c) p := fun c hdc => by
      by_cases hck : c = k
      · rw [hck] at hdc
        refine hnd k ?_
        show dirtyOn (upd s.cpu k c' k) p
        rw [upd_same]; exact hd p hdc
      · exact hnd c (by simpa [upd_ne _ _ _ _ hck] using hdc)
    exact (h.clean p hp hp2 hpre).frame hp2 (fun w i hc => hw w i (pcell_ringW hc))

/-- Each fact's range and the locals it reads; the last two are the
windows'. -/
def checks3 : List (List (Nat × Nat) × List String) :=
  [([(11, 13)], ["np"]),
   ([(12, 13)], ["np"]),
   ([(13, 13)], ["gt", "np"]),
   ([(54, 113)], ["n"]),
   ([(66, 80)], ["ln", "p"]),
   ([(68, 68)], ["got", "n"]),
   ([(70, 70)], ["got", "ln"]),
   ([(71, 82)], ["got", "ln", "n"]),
   ([(72, 79)], ["hd", "p"]),
   ([(73, 81)], ["gt", "p"]),
   ([(74, 78)], ["i", "got"]),
   ([(75, 77)], ["i", "got"]),
   ([(79, 82)], ["i", "got"]),
   ([(74, 82)], ["i", "gt", "p"]),
   ([(76, 76)], ["c", "gt", "i", "p"]),
   ([(77, 77)], ["i", "gt", "p"]),
   ([(80, 81)], ["p", "ln", "got", "gt"]),
   ([(81, 81)], ["p", "ln", "got"]),
   ([(82, 82)], ["p", "gt", "got"]),
   ([(120, 203)], ["n"]),
   ([(123, 124)], ["i", "n"]),
   ([(128, 201)], ["n", "done"]),
   ([(129, 198)], ["done", "n"]),
   ([(150, 155), (183, 196)], ["ln", "p"]),
   ([(151, 155), (183, 199)], ["room", "ln"]),
   ([(152, 152)], ["need"]),
   ([(153, 153)], ["n"]),
   ([(155, 155), (183, 198)], ["n", "need"]),
   ([(183, 198)], ["need", "room"]),
   ([(184, 184)], ["k", "n", "done"]),
   ([(185, 185)], ["room", "n", "done"]),
   ([(186, 186)], ["k", "room", "n", "done"]),
   ([(187, 198)], ["k", "room", "n", "done"]),
   ([(188, 196)], ["hd", "p"]),
   ([(189, 197)], ["gt", "p"]),
   ([(190, 195)], ["i", "k"]),
   ([(191, 194)], ["i", "k"]),
   ([(196, 198)], ["i", "k"]),
   ([(190, 198)], ["i", "p", "hd", "ln", "gt", "done"]),
   ([(192, 194)], ["c", "done", "i"]),
   ([(193, 194)], ["p", "hd", "ln", "i", "c"]),
   ([(194, 194)], ["gt", "i", "p", "c"]),
   ([(197, 197)], ["p", "ln", "k", "gt"]),
   ([(198, 198)], ["p", "gt", "k"]),
   ([(69, 70)], ["ln", "n"]), ([(154, 154)], ["need", "n"])]

/-- An instruction does not leave the range `R` and keeps `xs`. -/
def stayL (ins : Instr) (R : Nat → Bool) (xs : List String) (pc q : Nat) : Bool :=
  !R pc || (R q && xs.all fun x => ins.def? != some x)

theorem stayL_use {ins : Instr} {R : Nat → Bool} {xs : List String} {pc q : Nat}
    (h : stayL ins R xs pc q = true) (hp : R pc = true) (g : Store) (c : Cpu) (v : Nat) :
    R q = true ∧ ∀ x ∈ xs, (execInstr g c v ins).2.l x = c.l x := by
  simp only [stayL, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h] at hp; cases hp
  · exact ⟨h1, fun x hx => exec_keeps g c v (h2 x hx)⟩

/-- An instruction the ring's invariant does not see: it writes none
of its words, assigns no name of a pipe, and every fact that holds
after it held before it, of locals it does not assign. -/
def edge3 (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => !ringW r.name && r.name != "boxr" && r.name != "boxw"
    | none => true) &&
  (["re", "we", "np", "p"].all fun x => ins.def? != some x) &&
  (succs pc ins).all fun q =>
    (checks3.all fun t => keepL ins (inR t.1) t.2 pc q) &&
    stayL ins (inR [(11, 13)]) ["np"] pc q && stayL ins (inR [(80, 81), (197, 197)]) ["p"] pc q

/-- The instructions with a case of their own. -/
def special3 (pc : Nat) : Bool :=
  [6, 10, 11, 12, 13, 18, 20, 21, 26, 28, 34, 39, 41, 47, 52, 53, 65, 67, 68, 69, 70, 71, 72, 73,
   74, 75, 76, 77, 79, 80, 81, 118, 119, 122, 124, 127, 128, 149, 150, 151, 152, 153, 154, 155, 183,
   184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 207, 208, 264, 265, 321,
   344].contains pc

set_option maxRecDepth 100000 in
theorem quiet3_table :
    allPcs prog (fun pc ins => special3 pc || deadPc pc || dead2Pc pc || edge3 pc ins) = true := by
  decide +kernel

theorem RI.quiet (h : RI s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edge3 (s.cpu k).pc ins = true) :
    RI (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edge3] at he
    · rintro t p rfl; simp [edge3] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  simp only [edge3, Bool.and_eq_true] at he
  obtain ⟨⟨⟨-, hwr⟩, hb⟩, hall⟩ := he
  have hall' := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨hall', hs1⟩, hs2⟩ := hall'
  have hch : ∀ t ∈ checks3, keepL ins (inR t.1) t.2 (s.cpu k).pc
      (execInstr s.g (s.cpu k) v ins).2.pc = true := fun t ht => List.all_eq_true.1 hall' t ht
  have hb' : ∀ x ∈ ["re", "we", "np", "p"],
      (execInstr s.g (s.cpu k) v ins).2.l x = (s.cpu k).l x := fun x hx =>
    exec_keeps _ _ v (by simpa using List.all_eq_true.1 hb x hx)
  have hwx : ∀ w i, (ringW w = true ∨ w = "boxr" ∨ w = "boxw") →
      (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hwr
    rcases hlw with hlw | hlw | hlw
    · rw [← e.1, hlw] at hwr; cases hwr.1.1
    · exact hwr.1.2 (by rw [← e.1, hlw])
    · exact hwr.2 (by rw [← e.1, hlw])
  have hw : ∀ w i, ringW w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i :=
    fun w i hlw => hwx w i (Or.inl hlw)
  have hhead := fun i => hw "head" i (by decide)
  have hlen := fun i => hw "len" i (by decide)
  have hrtot := fun i => hw "rtot" i (by decide)
  have hwtot := fun i => hw "wtot" i (by decide)
  have hring := fun i => hw "ring" i (by decide)
  have hhist := fun i => hw "hist" i (by decide)
  have hrbuf := fun i => hw "rbuf" i (by decide)
  have hwbuf := fun i => hw "wbuf" i (by decide)
  have eid := Wait.exec_id s.g (s.cpu k) v ins
  have hk := h.sec k
  have hbx : (execInstr s.g (s.cpu k) v ins).1 "boxr" 0 ≤ 2 ∧
      (execInstr s.g (s.cpu k) v ins).1 "boxw" 0 ≤ 2 := by
    rw [hwx _ _ (Or.inr (Or.inl rfl)), hwx _ _ (Or.inr (Or.inr rfl))]; exact h.box
  refine h.pure k _ _ hw hbx (fun q hdq => ?_) ?_
  · rcases hdq with ⟨e, hr⟩ | ⟨e, hr⟩
    · obtain ⟨hp, hx⟩ := stayL_use hs1 hr s.g (s.cpu k) v
      exact Or.inl ⟨by rw [hx "np" (by simp)]; exact e, hp⟩
    · obtain ⟨hp, hx⟩ := stayL_use hs2 hr s.g (s.cpu k) v
      exact Or.inr ⟨by rw [hx "p" (by simp)]; exact e, hp⟩
  refine ⟨by rw [hb' "re" (by simp)]; exact hk.b_re, by rw [hb' "we" (by simp)]; exact hk.b_we,
    by rw [hb' "np" (by simp)]; exact hk.b_np, by rw [hb' "p" (by simp)]; exact hk.b_p,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(11, 13)], ["np"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.m1 hp
    simpa only [hx "np" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(12, 13)], ["np"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.m2 hp
    simpa only [hx "np" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(13, 13)], ["gt", "np"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.m3 hp
    simpa only [hx "gt" (by simp), hx "np" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(54, 113)], ["n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r0 hp
    simpa only [hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(66, 80)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r1 hp
    simpa only [hx "ln" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(68, 68)], ["got", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r2 hp
    simpa only [hx "got" (by simp), hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(70, 70)], ["got", "ln"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r3 hp
    simpa only [hx "got" (by simp), hx "ln" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(71, 82)], ["got", "ln", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r4 hp
    simpa only [hx "got" (by simp), hx "ln" (by simp), hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(72, 79)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r5 hp
    simpa only [hx "hd" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(73, 81)], ["gt", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r6 hp
    simpa only [hx "gt" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(74, 78)], ["i", "got"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r7 hp
    simpa only [hx "i" (by simp), hx "got" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(75, 77)], ["i", "got"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r8 hp
    simpa only [hx "i" (by simp), hx "got" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(79, 82)], ["i", "got"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r9 hp
    simpa only [hx "i" (by simp), hx "got" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(74, 82)], ["i", "gt", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r10 hp
    simpa only [hx "i" (by simp), hx "gt" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(76, 76)], ["c", "gt", "i", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r11 hp
    simpa only [hx "c" (by simp), hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(77, 77)], ["i", "gt", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r12 hp
    simpa only [hx "i" (by simp), hx "gt" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(80, 81)], ["p", "ln", "got", "gt"]) (by decide)) hr s.g (s.cpu k) v
    have := (hk.r13 hp).frame (g' := (execInstr s.g (s.cpu k) v ins).1) (fun _ => hring _)
      (fun _ => hhist _)
    simpa only [hx "p" (by simp), hx "ln" (by simp), hx "got" (by simp), hx "gt" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(81, 81)], ["p", "ln", "got"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r14 hp
    simpa only [hx "p" (by simp), hx "ln" (by simp), hx "got" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(82, 82)], ["p", "gt", "got"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r15 hp
    simpa only [hx "p" (by simp), hx "gt" (by simp), hx "got" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(120, 203)], ["n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w0 hp
    simpa only [hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(123, 124)], ["i", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w1 hp
    simpa only [hx "i" (by simp), hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(128, 201)], ["n", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w2 hp
    simpa only [hx "n" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(129, 198)], ["done", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w3 hp
    simpa only [hx "done" (by simp), hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(150, 155), (183, 196)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w4 hp
    simpa only [hx "ln" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(151, 155), (183, 199)], ["room", "ln"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w5 hp
    simpa only [hx "room" (by simp), hx "ln" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(152, 152)], ["need"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w6 hp
    simpa only [hx "need" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(153, 153)], ["n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w7 hp
    simpa only [hx "n" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(155, 155), (183, 198)], ["n", "need"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w8 hp
    simpa only [hx "n" (by simp), hx "need" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(183, 198)], ["need", "room"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w9 hp
    simpa only [hx "need" (by simp), hx "room" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(184, 184)], ["k", "n", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w10 hp
    simpa only [hx "k" (by simp), hx "n" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(185, 185)], ["room", "n", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w11 hp
    simpa only [hx "room" (by simp), hx "n" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(186, 186)], ["k", "room", "n", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w12 hp
    simpa only [hx "k" (by simp), hx "room" (by simp), hx "n" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(187, 198)], ["k", "room", "n", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w13 hp
    simpa only [hx "k" (by simp), hx "room" (by simp), hx "n" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(188, 196)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w14 hp
    simpa only [hx "hd" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(189, 197)], ["gt", "p"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w15 hp
    simpa only [hx "gt" (by simp), hx "p" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(190, 195)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w16 hp
    simpa only [hx "i" (by simp), hx "k" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(191, 194)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w17 hp
    simpa only [hx "i" (by simp), hx "k" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(196, 198)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w18 hp
    simpa only [hx "i" (by simp), hx "k" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(190, 198)], ["i", "p", "hd", "ln", "gt", "done"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w19 hp
    simpa only [hx "i" (by simp), hx "p" (by simp), hx "hd" (by simp), hx "ln" (by simp), hx "gt" (by simp), hx "done" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(192, 194)], ["c", "done", "i"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w20 hp
    simpa only [hx "c" (by simp), hx "done" (by simp), hx "i" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(193, 194)], ["p", "hd", "ln", "i", "c"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w21 hp
    simpa only [hx "p" (by simp), hx "hd" (by simp), hx "ln" (by simp), hx "i" (by simp), hx "c" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(194, 194)], ["gt", "i", "p", "c"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w22 hp
    simpa only [hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), hx "c" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(197, 197)], ["p", "ln", "k", "gt"]) (by decide)) hr s.g (s.cpu k) v
    have := And.intro (hk.w23 hp).1 ((hk.w23 hp).2.frame
      (g' := (execInstr s.g (s.cpu k) v ins).1) (fun _ => hring _) (fun _ => hhist _))
    simpa only [hx "p" (by simp), hx "ln" (by simp), hx "k" (by simp), hx "gt" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(198, 198)], ["p", "gt", "k"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w24 hp
    simpa only [hx "p" (by simp), hx "gt" (by simp), hx "k" (by simp), eid, hhead, hlen, hrtot, hwtot, hring, hhist,
      hrbuf, hwbuf] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(69, 70)], ["ln", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.r16 hp
    simpa only [hx "ln" (by simp), hx "n" (by simp)] using this
  · intro hr
    obtain ⟨hp, hx⟩ := keepL_use (hch ([(154, 154)], ["need", "n"]) (by decide)) hr s.g (s.cpu k) v
    have := hk.w25 hp
    simpa only [hx "need" (by simp), hx "n" (by simp)] using this

/-! ## Two CPUs on one pipe's cells -/

set_option maxRecDepth 100000 in
theorem sec_tab : ∀ pc, pc < 200 → secPc pc = true → (heldPc pc && stkP pc) = true := by
  decide +kernel

theorem sec_held {pc : Nat} (h : secPc pc = true) : heldPc pc = true ∧ stkP pc = true := by
  have hlt : pc < 200 := by sub_sec
  simpa using sec_tab pc hlt h

theorem mk_view {c : Cpu} (h : inR [(10, 13)] c.pc = true) :
    (view c).mkr = c.l "np" ∧ npnzPc c.pc = true := by
  have hb : 10 ≤ c.pc ∧ c.pc ≤ 13 := by sub_sec
  have h9 : c.pc ≠ 9 := by omega
  have h16 : inR [(10, 16)] c.pc = true := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨by simp [view, mKd, h9, h16, Src.eval], ?_⟩
  simp only [npnzPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

theorem act_stake {c : Cpu} {P : Nat} (hl : LocOK c) (h : act c P) :
    (view c).stake P ∧ ((view c).mkr = P ∨ (heldPc c.pc = true ∧ c.l "p" = P)) := by
  rcases h with ⟨hr, e⟩ | ⟨hs, e⟩
  · obtain ⟨hm, hz⟩ := mk_view hr
    rw [← e]
    exact ⟨⟨hl.npnz hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))⟩, Or.inl hm⟩
  · obtain ⟨hh, hst⟩ := sec_held hs
    rw [← e]
    exact ⟨stkP_stake hl hst, Or.inr ⟨hh, rfl⟩⟩

/-- Two CPUs are not both at the cells of one pipe: a maker is alone
with its pipe, and two sections of one pipe are one CPU's. -/
theorem act_excl (hI : Inv s) (hJ : J s) {c k : Fin n} (hck : c ≠ k) {P : Nat}
    (hc : act (s.cpu c) P) (hk : act (s.cpu k) P) : False := by
  obtain ⟨sc, kc⟩ := act_stake (hJ.loc c) hc
  obtain ⟨sk, kk⟩ := act_stake (hJ.loc k) hk
  rcases kc with e | ⟨hhc, ec⟩
  · exact (hJ.alone c P sc.1 (Or.inr e)).1 k (Ne.symm hck) sk
  · rcases kk with e | ⟨hhk, ek⟩
    · exact (hJ.alone k P sk.1 (Or.inr e)).1 c hck sc
    · exact hck (mutex_l hI c k (Or.inl hhc) (Or.inl hhk)
        (by rw [(hI.cpu c).lp (Or.inr hhc), (hI.cpu k).lp (Or.inr hhk), ec, ek]))

theorem pcell_inj {P Q : Nat} {w : String} {i : Nat} (h1 : pcell P w i) (h2 : pcell Q w i) :
    P = Q := by
  rcases h1 with ⟨hw1, e1⟩ | ⟨hw1, e1⟩ | ⟨hw1, e1⟩ <;>
    rcases h2 with ⟨hw2, e2⟩ | ⟨hw2, e2⟩ | ⟨hw2, e2⟩ <;>
    first
      | exact e1.symm.trans e2
      | (exfalso; rw [hw2] at hw1; simp at hw1)
      | (exfalso; rw [hw1] at hw2; simp at hw2)

theorem pcell_not_buf {P : Nat} {w : String} {i : Nat} (h : pcell P w i)
    (hb : w = "rbuf" ∨ w = "wbuf") : False := by
  have := pcell_ringW h
  rcases h with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ <;> rcases hb with e | e <;> rw [e] at hw <;>
    simp at hw

theorem foot_excl (hI : Inv s) (hJ : J s) {c k : Fin n} (hck : c ≠ k) {w : String} {i : Nat}
    (hk : foot (s.cpu k) w i) : ¬ foot (s.cpu c) w i := by
  intro hc
  rcases hk with ⟨P, ak, ck⟩ | ⟨bk, ik⟩
  · rcases hc with ⟨Q, ac, cc⟩ | ⟨bc, -⟩
    · rw [pcell_inj cc ck] at ac
      exact act_excl hI hJ hck ac ak
    · exact pcell_not_buf ck bc
  · rcases hc with ⟨Q, -, cc⟩ | ⟨-, ic⟩
    · exact pcell_not_buf cc bk
    · exact hck (Fin.ext (by have := hI.ids c; have := hI.ids k; omega))

/-- A CPU in a section, outside its window, has its pipe's ring clean. -/
theorem RI.clean_held (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n)
    (hs : secPc (s.cpu k).pc = true) (hnd : ¬ dirtyOn (s.cpu k) ((s.cpu k).l "p")) :
    (s.cpu k).l "p" ≠ 0 ∧ Clean s.g ((s.cpu k).l "p") := by
  have ha : act (s.cpu k) ((s.cpu k).l "p") := Or.inr ⟨hs, rfl⟩
  have hz := (act_stake (hJ.loc k) ha).1.1
  refine ⟨hz, h.clean _ hz (h.sec k).b_p (fun c hd => ?_)⟩
  by_cases hck : c = k
  · rw [hck] at hd; exact hnd hd
  · refine act_excl hI hJ hck ?_ ha
    rcases hd with ⟨e, hr⟩ | ⟨e, hr⟩
    · exact Or.inl ⟨by sub_sec, e⟩
    · exact Or.inr ⟨by sub_sec, e⟩

/-- **A step that writes cells of pipe `P`.** It keeps the invariant if
it writes only what its CPU's footprint has, leaves every other pipe's
cells and window as they were, keeps its CPU's facts, and leaves `P`
clean if it leaves it outside every window. -/
theorem RI.write (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (c' : Cpu) (g' : Store) (P : Nat)
    (hw : ∀ w i, ringW w = true → ¬ foot (s.cpu k) w i → g' w i = s.g w i)
    (hbox : g' "boxr" 0 ≤ 2 ∧ g' "boxw" 0 ≤ 2)
    (hq : ∀ q, q ≠ P → (∀ w i, pcell q w i → g' w i = s.g w i) ∧
      (dirtyOn (s.cpu k) q → dirtyOn c' q))
    (hown : SecOK g' c')
    (hP : P ≠ 0 → P ≤ 2 → (∀ c, c ≠ k → ¬ dirtyOn (s.cpu c) P) → ¬ dirtyOn c' P → Clean g' P) :
    RI { s with g := g', cpu := upd s.cpu k c' } where
  sec := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.sec c).frame (fun w i hf => hw w i (foot_ringW hf)
        (foot_excl hI hJ (Ne.symm hck) hf))
  box := hbox
  clean := fun p hp hp2 hnd => by
    have hoth : ∀ c, c ≠ k → ¬ dirtyOn (s.cpu c) p := fun c hck hdc =>
      hnd c (by simpa [upd_ne _ _ _ _ hck] using hdc)
    have hk' : ¬ dirtyOn c' p := fun hdc => by
      refine hnd k ?_
      show dirtyOn (upd s.cpu k c' k) p
      rw [upd_same]; exact hdc
    by_cases hpP : p = P
    · subst hpP; exact hP hp hp2 hoth hk'
    · obtain ⟨hcells, hdk⟩ := hq p hpP
      have hpre : ∀ c, ¬ dirtyOn (s.cpu c) p := fun c hdc => by
        by_cases hck : c = k
        · rw [hck] at hdc; exact hk' (hdk hdc)
        · exact hoth c hck hdc
      exact (h.clean p hp hp2 hpre).frame hp2 hcells

end Files.Pipe
