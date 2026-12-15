-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Count
import model.TSO
import model.Tactics

/-!
# memory_management/page_alloc/share.lean

The share count of a page frame (PLAN.md, item 9, copy-on-write;
"Frame ownership": a mapping is a counted reference, and the frame is
freed at count zero). A frame that copy-on-write maps in more than one
address space is held by each mapping; `share.c`, printed from here,
is the count.

A frame carries two words, `shared` and `dropped` (`struct frame`,
frame.h). Both only grow, each by one atomic fetch-and-add, so the
spaces that share a frame move its counts with no lock between them;
the references to a live frame number `1 + shared - dropped`. (One
counter would need an atomic subtract, which the model's language
lacks, or a compare-and-swap loop, which has no bound on its retries:
concurrency/lend.lean's reason, and its construction.)

    frame_share(f)   one more reference to `f`, taken by a holder of
                     one: `shared` grows.
    frame_drop(f)    a holder gives its reference up: `dropped` grows,
                     and the old value `d` is the dropper's. Then
                     `shared` is read: equal to `d`, the dropper was
                     the last holder (nobody is left to share), and it
                     makes the counts equal again, for the frame's
                     next owner, and frees the frame (`frame_free`,
                     frame.c).
    frame_sole(f)    is the caller's reference the only one? `dropped`
                     is read, then `shared`, and the answer is that
                     they are equal. In that order a stale pair cannot
                     read equal: `shared` is never below `dropped`,
                     and once a sole holder's counts are equal only it
                     could move them.

## What is proved

Of every state the test program reaches (`inv_reach`), and of every
state x86-TSO reaches, the program being free of plain stores
(`prog_storeFree`, model/TSO.lean's `ReachT_storeFree`), for any
number of CPUs:

    count_refs    shared[x] + live[x] = dropped[x] + the references
                  held: by each CPU (`H`: its `a`, and its `f` where
                  `f` holds one) and by the box (`B`)
    held_live     a frame some CPU holds a reference to is live: no
                  frame is freed while it is referenced
    freed_alone   the CPU at `frame_free(f)` holds the only reference:
                  no other CPU holds `f` and the box does not
    sole_sound    a `frame_sole(f)` that reads the counts equal holds
                  the only reference, at the read and after it
    free_equal    a free frame's counts are equal, which is what makes
                  its next owner's one reference count as one

The invariant's own clause, beyond the count: at most one CPU is the
latest dropper of a frame (`recent`), which is why the last dropper's
second add disturbs no other dropper's reading.

## The test program

Every CPU holds at most one reference in `a` and passes others through
a one-place box, so several CPUs come to hold one frame and share and
drop it at once: at random it allocates (the allocator is the
compare-and-swap of the ghost word `live`, which hands out a frame
that is free), shares its frame into the box and drops what was there,
takes the box's reference, drops its own, or asks whether it is the
sole holder. memory_management/page_alloc/share_sim.py runs the same
program on random interleavings with stalls and checks the same
clauses, counting the frees, the shares, the takes and the sole
answers.

## Assumptions

`live` is the model's word for "allocated", frame.lean's owner tag
being nonzero: `frame_alloc` is modelled by the compare-and-swap that
takes a free frame, `frame_free` by the exchange that clears it; that
the two are frame.c's is the call text's claim, and frame.lean's
theorems (one owner, freed once) are about that side. A reference is
taken only by a holder (`frame_share`'s precondition, which the test
keeps: it shares its own `a`). `frame_sole`'s answer stays true only
while the sole holder does not itself share: the caller's lock (the
group's mm lock in proc/, under which a space's mappers run). No wrap:
a count grows by one for each share and each drop of one frame. The C
compiler.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MM.Share
open Model

/-- No frame. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- Frames the test names, 1..NF; the proof needs no bound. -/
def NF : Nat := 3

def sharedOf (f : Expr) : Ref := Ref.at "shared" f
def droppedOf (f : Expr) : Ref := Ref.at "dropped" f
def liveOf (f : Expr) : Ref := Ref.at "live" f
def box : Ref := Ref.scalar "box"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `frame_share(f)`: one more reference to `f`, taken by a holder of
one. -/
def share : Stmt := .call "frame_count_inc(&f->shared)" (.fetchAdd "_" (sharedOf (.var "f")) (.lit 1))

/-- `frame_drop(f)`: a holder gives its reference up; the last one
frees the frame. -/
def drop : Stmt := seqs [
  .call "d = frame_count_inc(&f->dropped)" (.fetchAdd "d" (droppedOf (.var "f")) (.lit 1)),
  .load "s" (sharedOf (.var "f")),
  .ite (.eq (.var "s") (.var "d"))
    (.seq (.call "frame_count_inc(&f->shared)" (.fetchAdd "_" (sharedOf (.var "f")) (.lit 1)))
          (.call "frame_free(f)" (.xchg "_" (liveOf (.var "f")) (.lit 0))))
    .skip]

/-- `frame_sole(f)`: is the caller's reference the only one? -/
def sole : Stmt := seqs [
  .load "d" (droppedOf (.var "f")),
  .load "s" (sharedOf (.var "f"))]

def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 5),
    .ite (.eq (.var "op") (.lit 0))
      (.ite (.eq (.var "a") fNONE)
        (seqs [.choose "f" (.lit (NF + 1)),
               .ite (.ne (.var "f") fNONE)
                 (.seq (.call "f = frame_alloc()" (.cas "old" (liveOf (.var "f")) (.lit 0) (.lit 1)))
                       (.ite (.eq (.var "old") (.lit 0)) (.assign "a" (.var "f")) .skip))
                 .skip])
        .skip)
    (.ite (.eq (.var "op") (.lit 1))
      (.ite (.ne (.var "a") fNONE)
        (seqs [.assign "f" (.var "a"),
               .call "frame_share(f)" share,
               .xchg "f" box (.var "f"),
               .ite (.ne (.var "f") fNONE) (.call "frame_drop(f)" drop) .skip])
        .skip)
    (.ite (.eq (.var "op") (.lit 2))
      (.ite (.eq (.var "a") fNONE) (.xchg "a" box fNONE) .skip)
    (.ite (.eq (.var "op") (.lit 3))
      (.ite (.ne (.var "a") fNONE)
        (seqs [.assign "f" (.var "a"), .assign "a" fNONE, .call "frame_drop(f)" drop])
        .skip)
      (.ite (.ne (.var "a") fNONE)
        (seqs [.assign "f" (.var "a"), .call "r = frame_sole(f)" sole])
        .skip))))])

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 51,   -- 0
      .choose "op" (.lit 5),   -- 1
      .br (.eq (.var "op") (.lit 0)) 13,   -- 2
      .br (.eq (.var "a") (.sym "FRAME_NONE" 0)) 12,   -- 3
      .choose "f" (.lit 4),   -- 4
      .br (.ne (.var "f") (.sym "FRAME_NONE" 0)) 11,   -- 5
      .cas "old" (Ref.at "live" (.var "f")) (.lit 0) (.lit 1),   -- 6
      .br (.eq (.var "old") (.lit 0)) 10,   -- 7
      .assign "a" (.var "f"),   -- 8
      .jmp 10,   -- 9
      .jmp 11,   -- 10
      .jmp 12,   -- 11
      .jmp 50,   -- 12
      .br (.eq (.var "op") (.lit 1)) 28,   -- 13
      .br (.ne (.var "a") (.sym "FRAME_NONE" 0)) 27,   -- 14
      .assign "f" (.var "a"),   -- 15
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 16
      .xchg "f" (Ref.scalar "box") (.var "f"),   -- 17
      .br (.ne (.var "f") (.sym "FRAME_NONE" 0)) 26,   -- 18
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 19
      .load "s" (Ref.at "shared" (.var "f")),   -- 20
      .br (.eq (.var "s") (.var "d")) 25,   -- 21
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 22
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 23
      .jmp 25,   -- 24
      .jmp 26,   -- 25
      .jmp 27,   -- 26
      .jmp 50,   -- 27
      .br (.eq (.var "op") (.lit 2)) 33,   -- 28
      .br (.eq (.var "a") (.sym "FRAME_NONE" 0)) 32,   -- 29
      .xchg "a" (Ref.scalar "box") (.sym "FRAME_NONE" 0),   -- 30
      .jmp 32,   -- 31
      .jmp 50,   -- 32
      .br (.eq (.var "op") (.lit 3)) 45,   -- 33
      .br (.ne (.var "a") (.sym "FRAME_NONE" 0)) 44,   -- 34
      .assign "f" (.var "a"),   -- 35
      .assign "a" (.sym "FRAME_NONE" 0),   -- 36
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 37
      .load "s" (Ref.at "shared" (.var "f")),   -- 38
      .br (.eq (.var "s") (.var "d")) 43,   -- 39
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 40
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 41
      .jmp 43,   -- 42
      .jmp 44,   -- 43
      .jmp 50,   -- 44
      .br (.ne (.var "a") (.sym "FRAME_NONE" 0)) 50,   -- 45
      .assign "f" (.var "a"),   -- 46
      .load "d" (Ref.at "dropped" (.var "f")),   -- 47
      .load "s" (Ref.at "shared" (.var "f")),   -- 48
      .jmp 50,   -- 49
      .jmp 0   -- 50
    ] := by
  decide
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## The invariant -/

/-- The references CPU `c` holds on frame `x`: its `a`, and its `f`
where `f` holds one of its own: a frame just allocated (7 with the
compare-and-swap won, 8), the reference just taken for the box (17),
the one that came out of the box (18, 19), the one being dropped
before its count moves (37), and the frame its last holder is about
to free (23, 41). -/
def H (x : Nat) (c : Cpu) : Nat :=
  (if c.l "a" = x then 1 else 0) +
  (if c.l "f" = x ∧ ((c.pc = 7 ∧ c.l "old" = 0) ∨ c.pc = 8 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨
                     c.pc = 23 ∨ c.pc = 37 ∨ c.pc = 41) then 1 else 0)

/-- The box's reference. -/
def B (g : Store) (x : Nat) : Nat := if g "box" 0 = x then 1 else 0

/-- CPU `c` is the latest to have counted a drop of its `f` and has
not finished: no drop of that frame has been counted since. -/
def T (g : Store) (c : Cpu) : Prop :=
  (c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 40) ∧
  c.l "d" + 1 = g "dropped" (c.l "f")

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 50
  fNe : (c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 16 ∨ c.pc = 17 ∨ (19 ≤ c.pc ∧ c.pc ≤ 23) ∨
         (36 ≤ c.pc ∧ c.pc ≤ 41) ∨ (47 ≤ c.pc ∧ c.pc ≤ 49)) → c.l "f" ≠ 0
  aF : (c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 36 ∨ (47 ≤ c.pc ∧ c.pc ≤ 49)) → c.l "a" = c.l "f"
  a0 : ((4 ≤ c.pc ∧ c.pc ≤ 8) ∨ c.pc = 30 ∨ c.pc = 37) → c.l "a" = 0
  aNe : (c.pc = 15 ∨ c.pc = 35 ∨ c.pc = 46) → c.l "a" ≠ 0
  /-- A drop counted and not concluded: the count has moved past `d`. -/
  win : (c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 38 ∨ c.pc = 39) → c.l "d" + 1 ≤ g "dropped" (c.l "f")
  /-- The dropper that reads `shared` equal to its `d` is the last. -/
  last : (c.pc = 21 ∨ c.pc = 39) → c.l "s" = c.l "d" →
    g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d" + 1
  rest : (c.pc = 22 ∨ c.pc = 40) → g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d" + 1
  fr : (c.pc = 23 ∨ c.pc = 41) → g "shared" (c.l "f") = g "dropped" (c.l "f")
  so1 : c.pc = 48 → c.l "d" ≤ g "dropped" (c.l "f")
  /-- `frame_sole`'s answer: the two counts read equal are equal. -/
  so2 : c.pc = 49 → c.l "s" = c.l "d" → g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d"

structure Inv {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- The count: `shared`, and one for a live frame, is `dropped` and
  the references held. -/
  cnt : ∀ x, x ≠ 0 → s.g "shared" x + s.g "live" x = s.g "dropped" x + cpuSum s.cpu (H x) + B s.g x
  /-- A free frame's two counts are equal: the next owner's reference
  is the one. -/
  free : ∀ x, x ≠ 0 → s.g "live" x = 0 → s.g "shared" x = s.g "dropped" x
  liveB : ∀ x, s.g "live" x ≤ 1
  /-- At most one CPU is the latest dropper of a frame. -/
  recent : ∀ c c', c ≠ c' → T s.g (s.cpu c) → T s.g (s.cpu c') → (s.cpu c).l "f" ≠ (s.cpu c').l "f"

variable {n : Nat} {s : Sys n}

theorem inv_init : Inv (init n) where
  cpu := fun c => by constructor <;> simp [init]
  cnt := fun x hx => by
    have : cpuSum (init n).cpu (H x) = 0 := cpuSum_eq_zero (fun c => by simp [H, init, Ne.symm hx])
    rw [this]; simp [init, B, Ne.symm hx]
  free := fun _ _ _ => rfl
  liveB := fun _ => Nat.zero_le _
  recent := fun c c' _ h => by simp [T, init] at h

/-! ## Who may write a frame's counts -/

/-- A held frame is live: no frame is freed while a reference to it is
held. -/
theorem Inv.hold_live (h : Inv s) (k : Fin n) (x : Nat) (hx : x ≠ 0) (hH : 1 ≤ H x (s.cpu k)) :
    s.g "live" x = 1 := by
  have h1 := h.cnt x hx
  have h2 := cpuSum_ge s.cpu (H x) k
  have h3 := h.liveB x
  have h4 := h.free x hx
  by_cases e : s.g "live" x = 0
  · have := h4 e; omega
  · omega

/-- CPU `c`'s clauses pin the counts of frame `x`. -/
def Sens (c : Cpu) (x : Nat) : Prop :=
  c.l "f" = x ∧ (((c.pc = 21 ∨ c.pc = 39) ∧ c.l "s" = c.l "d") ∨ c.pc = 22 ∨ c.pc = 40 ∨ c.pc = 23 ∨ c.pc = 41 ∨
                 (c.pc = 49 ∧ c.l "s" = c.l "d"))

/-- While one CPU holds a reference, no other CPU's clauses pin the
frame's counts: none is its last dropper, none is about to free it,
none has found itself its sole holder. -/
theorem Inv.noSens_hold (h : Inv s) {c k : Fin n} (hck : c ≠ k) (x : Nat) (hx : x ≠ 0)
    (hH : 1 ≤ H x (s.cpu k)) : ¬ Sens (s.cpu c) x := by
  rintro ⟨hf, hs⟩
  have hc := h.cpu c
  have h1 := h.cnt x hx
  have h2 := cpuSum_ge s.cpu (H x) k
  have h3 := h.liveB x
  have h5 := cpuSum_ge2 s.cpu (H x) hck
  rcases hs with ⟨hp, hsd⟩ | hp | hp | hp | hp | ⟨hp, hsd⟩
  · have := hc.last hp hsd; rw [hf] at this; omega
  · have := hc.rest (Or.inl hp); rw [hf] at this; omega
  · have := hc.rest (Or.inr hp); rw [hf] at this; omega
  · have := hc.fr (Or.inl hp); rw [hf] at this
    have hHc : H x (s.cpu c) = 1 + (if (s.cpu c).l "a" = x then 1 else 0) := by simp [H, hp, hf]; omega
    omega
  · have := hc.fr (Or.inr hp); rw [hf] at this
    have hHc : H x (s.cpu c) = 1 + (if (s.cpu c).l "a" = x then 1 else 0) := by simp [H, hp, hf]; omega
    omega
  · have := hc.so2 hp hsd; rw [hf] at this
    have ha := hc.aF (Or.inr (Or.inr (Or.inr (by omega))))
    have hHc : 1 ≤ H x (s.cpu c) := by simp [H, ha, hf]
    omega

/-- Nor while one CPU is the frame's last dropper, about to make the
counts equal again. -/
theorem Inv.noSens_rest (h : Inv s) {c k : Fin n} (hck : c ≠ k) (x : Nat) (hx : x ≠ 0)
    (hp : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 40) (hfk : (s.cpu k).l "f" = x) : ¬ Sens (s.cpu c) x := by
  rintro ⟨hf, hs⟩
  have hc := h.cpu c
  have hk := h.cpu k
  have hr := hk.rest hp; rw [hfk] at hr
  have h1 := h.cnt x hx
  have h2 := cpuSum_ge s.cpu (H x) c
  have h3 := h.liveB x
  have hTk : T s.g (s.cpu k) := ⟨by omega, by rw [hfk]; omega⟩
  have hrec := h.recent c k hck
  rcases hs with ⟨hp', hsd⟩ | hp' | hp' | hp' | hp' | ⟨hp', hsd⟩
  · have := hc.last hp' hsd; rw [hf] at this
    exact hrec ⟨by omega, by rw [hf]; omega⟩ hTk (hf.trans hfk.symm)
  · have := hc.rest (Or.inl hp'); rw [hf] at this
    exact hrec ⟨by omega, by rw [hf]; omega⟩ hTk (hf.trans hfk.symm)
  · have := hc.rest (Or.inr hp'); rw [hf] at this
    exact hrec ⟨by omega, by rw [hf]; omega⟩ hTk (hf.trans hfk.symm)
  · have hHc : 1 ≤ H x (s.cpu c) := by simp [H, hp', hf]
    omega
  · have hHc : 1 ≤ H x (s.cpu c) := by simp [H, hp', hf]
    omega
  · have ha := hc.aF (Or.inr (Or.inr (Or.inr (by omega))))
    have hHc : 1 ≤ H x (s.cpu c) := by simp [H, ha, hf]
    omega

/-- A CPU whose clauses do not pin frame `x`'s counts keeps them when
those counts grow. -/
theorem CpuOK.write {g g' : Store} {c : Cpu} (h : CpuOK g c) (x : Nat) (hns : ¬ Sens c x)
    (hs : ∀ i, i ≠ x → g' "shared" i = g "shared" i) (hd : ∀ i, i ≠ x → g' "dropped" i = g "dropped" i)
    (hmono : g "dropped" x ≤ g' "dropped" x) : CpuOK g' c := by
  by_cases hf : c.l "f" = x
  · have hns' : ¬ (((c.pc = 21 ∨ c.pc = 39) ∧ c.l "s" = c.l "d") ∨ c.pc = 22 ∨ c.pc = 40 ∨ c.pc = 23 ∨ c.pc = 41 ∨
                 (c.pc = 49 ∧ c.l "s" = c.l "d")) := fun hh => hns ⟨hf, hh⟩
    exact { pcMax := h.pcMax, fNe := h.fNe, aF := h.aF, a0 := h.a0, aNe := h.aNe,
            win := fun hp => by have := h.win hp; rw [hf] at this ⊢; omega,
            last := fun hp hsd => absurd (Or.inl ⟨hp, hsd⟩) hns',
            rest := fun hp => absurd (by omega) hns',
            fr := fun hp => absurd (by omega) hns',
            so1 := fun hp => by have := h.so1 hp; rw [hf] at this ⊢; omega,
            so2 := fun hp hsd => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hsd⟩))))) hns' }
  · exact { pcMax := h.pcMax, fNe := h.fNe, aF := h.aF, a0 := h.a0, aNe := h.aNe,
            win := fun hp => by rw [hd _ hf]; exact h.win hp,
            last := fun hp hsd => by rw [hs _ hf, hd _ hf]; exact h.last hp hsd,
            rest := fun hp => by rw [hs _ hf, hd _ hf]; exact h.rest hp,
            fr := fun hp => by rw [hs _ hf, hd _ hf]; exact h.fr hp,
            so1 := fun hp => by rw [hd _ hf]; exact h.so1 hp,
            so2 := fun hp hsd => by rw [hs _ hf, hd _ hf]; exact h.so2 hp hsd }

theorem CpuOK.congr {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hs : ∀ i, g' "shared" i = g "shared" i) (hd : ∀ i, g' "dropped" i = g "dropped" i) : CpuOK g' c :=
  { pcMax := h.pcMax, fNe := h.fNe, aF := h.aF, a0 := h.a0, aNe := h.aNe,
    win := fun hp => by rw [hd]; exact h.win hp,
    last := fun hp hsd => by rw [hs, hd]; exact h.last hp hsd,
    rest := fun hp => by rw [hs, hd]; exact h.rest hp,
    fr := fun hp => by rw [hs, hd]; exact h.fr hp,
    so1 := fun hp => by rw [hd]; exact h.so1 hp,
    so2 := fun hp hsd => by rw [hs, hd]; exact h.so2 hp hsd }

/-! ## One CPU's step -/

theorem sum_map_agree {n : Nat} (F G : Fin n → Nat) (k : Fin n) (h : ∀ c, c ≠ k → F c = G c) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map F).sum + (if k ∈ L then G k else 0) = (L.map G).sum + (if k ∈ L then F k else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_agree F G k h L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true]
      omega
    · have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, h a hak]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU changing: the sum moves by what it holds. -/
theorem cpuSum_step {n : Nat} (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) (f : Cpu → Nat) :
    cpuSum (upd cpu k c') f + f (cpu k) = cpuSum cpu f + f c' := by
  have := sum_map_agree (fun c => f (upd cpu k c' c)) (fun c => f (cpu c)) k
    (fun c hc => by simp only [upd_ne _ _ _ _ hc]) (List.finRange n)
    (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true, upd_same] at this
  exact this

/-- A step of CPU `k`. -/
theorem Inv.step' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hcpu : CpuOK g' c')
    (hcnt : ∀ x, x ≠ 0 →
      g' "shared" x + g' "live" x + s.g "dropped" x + H x (s.cpu k) + B s.g x =
      s.g "shared" x + s.g "live" x + g' "dropped" x + H x c' + B g' x)
    (hfree : ∀ x, x ≠ 0 → g' "live" x = 0 → g' "shared" x = g' "dropped" x)
    (hlive : ∀ x, g' "live" x ≤ 1)
    (hTo : ∀ c, c ≠ k → T g' (s.cpu c) → T s.g (s.cpu c))
    (hTk : T g' c' → (T s.g (s.cpu k) ∧ c'.l "f" = (s.cpu k).l "f") ∨
                     (∀ c, c ≠ k → T g' (s.cpu c) → (s.cpu c).l "f" ≠ c'.l "f")) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine { cpu := ?_, cnt := ?_, free := hfree, liveB := hlive, recent := ?_ }
  · intro c
    show CpuOK g' (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ hck]; exact hoth c hck
  · intro x hx
    show g' "shared" x + g' "live" x = g' "dropped" x + cpuSum (upd s.cpu k c') (H x) + B g' x
    have h1 := h.cnt x hx
    have h2 := cpuSum_step s.cpu k c' (H x)
    have h3 := hcnt x hx
    omega
  · intro c c2 hne
    show T g' (upd s.cpu k c' c) → T g' (upd s.cpu k c' c2) → (upd s.cpu k c' c).l "f" ≠ (upd s.cpu k c' c2).l "f"
    by_cases hck : c = k
    · subst hck
      have hc2 : c2 ≠ c := fun e => hne e.symm
      rw [upd_same, upd_ne _ _ _ _ hc2]
      intro t1 t2
      rcases hTk t1 with ⟨t0, hf⟩ | hall
      · rw [hf]; exact h.recent c c2 hne t0 (hTo c2 hc2 t2)
      · exact fun e => hall c2 hc2 t2 e.symm
    · rw [upd_ne _ _ _ _ hck]
      by_cases hc2 : c2 = k
      · subst hc2
        rw [upd_same]
        intro t1 t2
        rcases hTk t2 with ⟨t0, hf⟩ | hall
        · rw [hf]; exact h.recent c c2 hne (hTo c hck t1) t0
        · exact hall c hck t1
      · rw [upd_ne _ _ _ _ hc2]
        exact fun t1 t2 => h.recent c c2 hne (hTo c hck t1) (hTo c2 hc2 t2)

set_option hygiene false in
/-- `k`'s clauses after its step: each from the instruction, or from
the clause it had. -/
macro "cpu_close " hp:ident : tactic => `(tactic| (
  have ⟨kpcMax, kfNe, kaF, ka0, kaNe, kwin, klast, krest, kfr, kso1, kso2⟩ := hk
  constructor <;> (try intro hq) <;> (try intro hq2) <;>
    simp only [$hp:ident, upd_apply, Store.set_def, String.reduceEq, ↓reduceIte, ite_true, ite_false,
               true_and, and_true, false_and, and_false, false_or, or_false, true_or, or_true,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, ne_eq, true_implies, false_implies,
               imp_self, forall_const, not_true_eq_false, not_false_eq_true, Nat.add_one_ne_zero,
               Nat.succ_ne_zero, reduceCtorEq] at * <;>
    first | omega | assumption | (simp_all; done) | (constructor <;> omega)))

set_option hygiene false in
/-- A step that writes no memory: `k`'s clauses, and that it is the
latest dropper only if it was; the count's equation is closed where
`simp` sees it, and left to the caller otherwise. -/
macro "sh_fin " hp:ident : tactic => `(tactic| (
  refine h.step' k _ _ (fun c _ => h.cpu c) ?_ (fun x hx => ?_) h.free h.liveB (fun c _ t => t) (fun t => ?_)
  · cpu_close $hp
  rotate_left
  · (first | (simp [T, $hp:ident, upd_apply] at t; done)
           | (left; simpa [T, $hp:ident, upd_apply] using t))
  try (simp [H, B, $hp:ident, upd_apply, Ne.symm hx]; done)))

set_option hygiene false in
macro "sh_local " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  sh_fin $hp))

set_option hygiene false in
macro "sh_split " : tactic => `(tactic| (
  split <;> rename_i hc <;>
    (try simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt, not_and, Decidable.not_not] at hc)))

set_option hygiene false in
macro "sh_branch " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  sh_split <;> sh_fin $hp))

set_option hygiene false in
/-- The drop's count, pcs 19 and 37: a holder's `fetchAdd` of
`dropped[f]`. It becomes the latest dropper of `f`. -/
macro "sh_drop " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.fNe (by omega)
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, $hp:ident]
  have hlv := h.hold_live k _ hfn hH
  have key : ∀ c, c ≠ k → T (s.g.set "dropped" ((s.cpu k).l "f") (s.g "dropped" ((s.cpu k).l "f") + 1)) (s.cpu c) →
      (s.cpu c).l "f" ≠ (s.cpu k).l "f" := by
    rintro c hck ⟨hpc, hd⟩ ef
    have hw := (h.cpu c).win
    have hr := (h.cpu c).rest
    simp only [Store.set_def, ef, and_self, ite_true] at hd
    rw [ef] at hw hr
    rcases hpc with e | e | e | e | e | e
    · have := hw (by omega); omega
    · have := hw (by omega); omega
    · have := hr (by omega); omega
    · have := hw (by omega); omega
    · have := hw (by omega); omega
    · have := hr (by omega); omega
  step_simp $hp prog_eq
  refine h.step' k _ _ (fun c hck => (h.cpu c).write ((s.cpu k).l "f") (h.noSens_hold hck _ hfn hH)
      (fun i hi => by simp [Store.set_def]) (fun i hi => by simp [Store.set_def, hi]) (by simp [Store.set_def]))
    ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => by simpa [Store.set_def] using h.liveB x)
    (fun c hck t => ?_) (fun t => Or.inr (fun c hck t' => ?_))
  · cpu_close $hp
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [H, B, $hp:ident, upd_apply, Store.set_def]; omega
    · simp [H, B, $hp:ident, upd_apply, Store.set_def, ex, Ne.symm ex]
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [Store.set_def] at hl; omega
    · simp only [Store.set_def, ex, and_false, ite_false] at hl ⊢; exact h.free x hx hl
  · have hne := key c hck t
    exact ⟨t.1, by have := t.2; simpa [Store.set_def, hne] using this⟩
  · simpa [upd_apply] using key c hck t'))

set_option hygiene false in
/-- The last dropper makes the counts equal again, pcs 22 and 40. -/
macro "sh_rest " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.fNe (by omega)
  have hr := hk.rest (by omega)
  have hE := h.cnt _ hfn
  have hB := h.liveB ((s.cpu k).l "f")
  step_simp $hp prog_eq
  refine h.step' k _ _ (fun c hck => (h.cpu c).write ((s.cpu k).l "f") (h.noSens_rest hck _ hfn (by omega) rfl)
      (fun i hi => by simp [Store.set_def, hi]) (fun i hi => by simp [Store.set_def]) (by simp [Store.set_def]))
    ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => by simpa [Store.set_def] using h.liveB x)
    (fun c hck t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, $hp:ident, upd_apply] at t)
  · cpu_close $hp
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [H, B, $hp:ident, upd_apply, Store.set_def]; omega
    · simp [H, B, $hp:ident, upd_apply, Store.set_def, ex, Ne.symm ex]
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [Store.set_def] at hl; omega
    · simp only [Store.set_def, ex, and_false, ite_false] at hl ⊢; exact h.free x hx hl))

set_option hygiene false in
/-- The free, pcs 23 and 41: the frame's last holder. -/
macro "sh_free " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.fNe (by omega)
  have hfr := hk.fr (by omega)
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, $hp:ident]
  have hlv := h.hold_live k _ hfn hH
  step_simp $hp prog_eq
  refine h.step' k _ _ (fun c hck => (h.cpu c).congr (fun i => by simp [Store.set_def]) (fun i => by simp [Store.set_def]))
    ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => ?_)
    (fun c hck t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, $hp:ident, upd_apply] at t)
  · cpu_close $hp
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simp [H, B, $hp:ident, upd_apply, Store.set_def]; omega
    · simp [H, B, $hp:ident, upd_apply, Store.set_def, ex, Ne.symm ex]
  · by_cases ex : x = (s.cpu k).l "f"
    · subst ex; simpa [Store.set_def] using hfr
    · simp only [Store.set_def, ex, and_false, ite_false, String.reduceEq, false_and] at hl ⊢; exact h.free x hx hl
  · have := h.liveB x
    simp only [Store.set_def]; split <;> omega))

set_option hygiene false in
/-- The drop's read of `shared`, pcs 20 and 38: equal to `d`, the
dropper is the last. -/
macro "sh_read " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  have hfn := hk.fNe (by omega)
  have hw := hk.win (by omega)
  have hE := h.cnt _ hfn
  have hB := h.liveB ((s.cpu k).l "f")
  step_simp $hp prog_eq
  sh_fin $hp))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  have hpm := (h.cpu k).pcMax
  pc_cases (s.cpu k).pc : 51 with hp
  · sh_branch hp   -- 0
  · sh_local hp   -- 1
  · sh_branch hp   -- 2
  · sh_branch hp   -- 3
  · sh_local hp   -- 4
  · sh_branch hp   -- 5
  · have hk := h.cpu k   -- 6: the allocator hands out a free frame
    have hfn := hk.fNe (by omega)
    step_simp hp prog_eq
    by_cases e : s.g "live" ((s.cpu k).l "f") = 0
    · simp only [e, ite_true]
      refine h.step' k _ _ (fun c hck => (h.cpu c).congr (fun i => by simp [Store.set_def]) (fun i => by simp [Store.set_def]))
        ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => ?_)
        (fun c hck t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, hp, upd_apply] at t)
      · cpu_close hp
      · by_cases ex : x = (s.cpu k).l "f"
        · subst ex; simp [H, B, hp, upd_apply, Store.set_def, e]; omega
        · simp [H, B, hp, upd_apply, Store.set_def, ex, Ne.symm ex]
      · by_cases ex : x = (s.cpu k).l "f"
        · subst ex; simp [Store.set_def] at hl
        · simp only [Store.set_def, ex, and_false, ite_false, String.reduceEq, false_and] at hl ⊢; exact h.free x hx hl
      · have := h.liveB x
        simp only [Store.set_def]; split <;> omega
    · simp only [e, ite_false]
      refine h.step' k _ _ (fun c _ => h.cpu c) ?_ (fun x hx => ?_) h.free h.liveB (fun c _ t => t)
        (fun t => by simp [T, hp, upd_apply] at t)
      · cpu_close hp
      · simp [H, B, hp, upd_apply, e]
  · have hk := h.cpu k   -- 7
    step_simp hp prog_eq
    sh_split <;> sh_fin hp <;> simp [H, B, hp, upd_apply, hc, Ne.symm hx]
  · sh_local hp   -- 8
    simp [H, B, hp, upd_apply, hk.a0 (by omega), Ne.symm hx]
  · sh_local hp   -- 9
  · sh_local hp   -- 10
  · sh_local hp   -- 11
  · sh_local hp   -- 12
  · sh_branch hp   -- 13
  · sh_branch hp   -- 14
  · sh_local hp   -- 15
  · have hk := h.cpu k   -- 16: frame_share
    have haF := hk.aF (by omega)
    have hfn := hk.fNe (by omega)
    have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, haF]
    have hlv := h.hold_live k _ hfn hH
    step_simp hp prog_eq
    refine h.step' k _ _ (fun c hck => (h.cpu c).write ((s.cpu k).l "f") (h.noSens_hold hck _ hfn hH)
        (fun i hi => by simp [Store.set_def, hi]) (fun i hi => by simp [Store.set_def]) (by simp [Store.set_def]))
      ?_ (fun x hx => ?_) (fun x hx hl => ?_) (fun x => by simpa [Store.set_def] using h.liveB x)
      (fun c _ t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, hp, upd_apply] at t)
    · cpu_close hp
    · by_cases ex : x = (s.cpu k).l "f"
      · subst ex; simp [H, B, hp, upd_apply, Store.set_def]; omega
      · simp [H, B, hp, upd_apply, Store.set_def, ex, Ne.symm ex]
    · by_cases ex : x = (s.cpu k).l "f"
      · subst ex; simp [Store.set_def] at hl; omega
      · simp only [Store.set_def, ex, and_false, ite_false] at hl ⊢; exact h.free x hx hl
  · have hk := h.cpu k   -- 17: the new reference into the box, the box's out
    have haF := hk.aF (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ (fun c hck => (h.cpu c).congr (fun i => by simp [Store.set_def]) (fun i => by simp [Store.set_def]))
      ?_ (fun x hx => ?_) (fun x hx hl => by simpa [Store.set_def] using h.free x hx (by simpa [Store.set_def] using hl))
      (fun x => by simpa [Store.set_def] using h.liveB x)
      (fun c _ t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, hp, upd_apply] at t)
    · cpu_close hp
    · simp only [H, B, hp, upd_apply, Store.set_def, haF]
      by_cases e1 : (s.cpu k).l "f" = x <;> by_cases e2 : s.g "box" 0 = x <;> simp [e1, e2]
  · have hk := h.cpu k   -- 18
    step_simp hp prog_eq
    sh_split <;> sh_fin hp
    simp [H, B, hp, upd_apply, hc, Ne.symm hx]
  · sh_drop hp   -- 19
  · sh_read hp   -- 20
  · sh_branch hp   -- 21
  · sh_rest hp   -- 22
  · sh_free hp   -- 23
  · sh_local hp   -- 24
  · sh_local hp   -- 25
  · sh_local hp   -- 26
  · sh_local hp   -- 27
  · sh_branch hp   -- 28
  · sh_branch hp   -- 29
  · have hk := h.cpu k   -- 30: a reference out of the box
    have ha0 := hk.a0 (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ (fun c hck => (h.cpu c).congr (fun i => by simp [Store.set_def]) (fun i => by simp [Store.set_def]))
      ?_ (fun x hx => ?_) (fun x hx hl => by simpa [Store.set_def] using h.free x hx (by simpa [Store.set_def] using hl))
      (fun x => by simpa [Store.set_def] using h.liveB x)
      (fun c _ t => by simpa [T, Store.set_def] using t) (fun t => by simp [T, hp, upd_apply] at t)
    · cpu_close hp
    · simp only [H, B, hp, upd_apply, Store.set_def, ha0]
      by_cases e2 : s.g "box" 0 = x <;> simp [e2, Ne.symm hx, hx]
  · sh_local hp   -- 31
  · sh_local hp   -- 32
  · sh_branch hp   -- 33
  · sh_branch hp   -- 34
  · sh_local hp   -- 35
  · sh_local hp   -- 36
    simp [H, B, hp, upd_apply, hk.aF (by omega), Ne.symm hx]
  · sh_drop hp   -- 37
  · sh_read hp   -- 38
  · sh_branch hp   -- 39
  · sh_rest hp   -- 40
  · sh_free hp   -- 41
  · sh_local hp   -- 42
  · sh_local hp   -- 43
  · sh_local hp   -- 44
  · sh_branch hp   -- 45
  · sh_local hp   -- 46
  · sh_local hp   -- 47
  · have hk := h.cpu k   -- 48: frame_sole's second read
    have hfn := hk.fNe (by omega)
    have haF := hk.aF (by omega)
    have hs1 := hk.so1 hp
    have hE := h.cnt _ hfn
    have hB := h.liveB ((s.cpu k).l "f")
    have hS := cpuSum_ge s.cpu (H ((s.cpu k).l "f")) k
    have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, haF]
    step_simp hp prog_eq
    sh_fin hp
  · sh_local hp   -- 49
  · sh_local hp   -- 50
  · omega

theorem inv_reach (h : Reach prog (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun _ k v hs => inv_step hs k v) h

/-! ## The theorems -/

/-- The count: a frame's `shared`, and one if it is live, is its
`dropped` and the references held, by the CPUs and by the box. -/
theorem count_refs (h : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x = s.g "dropped" x + cpuSum s.cpu (H x) + B s.g x :=
  (inv_reach h).cnt x hx

/-- No frame is freed while a reference to it is held. -/
theorem held_live (h : Reach prog (init n) s) (k : Fin n) (x : Nat) (hx : x ≠ 0)
    (hH : 1 ≤ H x (s.cpu k)) : s.g "live" x = 1 :=
  (inv_reach h).hold_live k x hx hH

/-- The CPU at `frame_free(f)` holds the only reference to `f`. -/
theorem freed_alone (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 41) :
    (∀ c, c ≠ k → H ((s.cpu k).l "f") (s.cpu c) = 0) ∧ H ((s.cpu k).l "f") (s.cpu k) = 1 ∧
      s.g "box" 0 ≠ (s.cpu k).l "f" := by
  have hi := inv_reach h
  have hk := hi.cpu k
  have hfn := hk.fNe (by omega)
  have hfr := hk.fr hp
  have hE := hi.cnt _ hfn
  have hB := hi.liveB ((s.cpu k).l "f")
  have hS := cpuSum_ge s.cpu (H ((s.cpu k).l "f")) k
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by rcases hp with hp | hp <;> simp [H, hp]
  refine ⟨fun c hck => cpuSum_only hck (by omega), by omega, fun e => ?_⟩
  have : B s.g ((s.cpu k).l "f") = 1 := by simp [B, e]
  omega

/-- `frame_sole(f)` that reads the two counts equal holds the only
reference to `f`. -/
theorem sole_sound (h : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 49)
    (hsd : (s.cpu k).l "s" = (s.cpu k).l "d") :
    (∀ c, c ≠ k → H ((s.cpu k).l "f") (s.cpu c) = 0) ∧ H ((s.cpu k).l "f") (s.cpu k) = 1 ∧
      s.g "box" 0 ≠ (s.cpu k).l "f" := by
  have hi := inv_reach h
  have hk := hi.cpu k
  have hfn := hk.fNe (by omega)
  have haF := hk.aF (by omega)
  have hso := hk.so2 hp hsd
  have hE := hi.cnt _ hfn
  have hB := hi.liveB ((s.cpu k).l "f")
  have hS := cpuSum_ge s.cpu (H ((s.cpu k).l "f")) k
  have hH : 1 ≤ H ((s.cpu k).l "f") (s.cpu k) := by simp [H, haF]
  refine ⟨fun c hck => cpuSum_only hck (by omega), by omega, fun e => ?_⟩
  have : B s.g ((s.cpu k).l "f") = 1 := by simp [B, e]
  omega

/-- A free frame's counts are equal. -/
theorem free_equal (h : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0) (hl : s.g "live" x = 0) :
    s.g "shared" x = s.g "dropped" x :=
  (inv_reach h).free x hx hl

/-! ### Under x86 total store order

The program has no plain store (`prog_storeFree`): every write is a
fetch-and-add, a compare-and-swap or an exchange, each of which drains
its CPU's buffer, so a state x86-TSO reaches is a state the
interleaving semantics reaches, with every buffer empty. -/

theorem count_refs_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : x ≠ 0) :
    T.toSC.g "shared" x + T.toSC.g "live" x =
      T.toSC.g "dropped" x + cpuSum T.toSC.cpu (H x) + B T.toSC.g x :=
  count_refs (ReachT_storeFree prog_storeFree h).1 x hx

theorem held_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (x : Nat) (hx : x ≠ 0)
    (hH : 1 ≤ H x (T.toSC.cpu k)) : T.toSC.g "live" x = 1 :=
  held_live (ReachT_storeFree prog_storeFree h).1 k x hx hH

theorem freed_alone_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : (T.toSC.cpu k).pc = 23 ∨ (T.toSC.cpu k).pc = 41) :
    (∀ c, c ≠ k → H ((T.toSC.cpu k).l "f") (T.toSC.cpu c) = 0) ∧
      H ((T.toSC.cpu k).l "f") (T.toSC.cpu k) = 1 ∧ T.toSC.g "box" 0 ≠ (T.toSC.cpu k).l "f" :=
  freed_alone (ReachT_storeFree prog_storeFree h).1 k hp

theorem sole_sound_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : (T.toSC.cpu k).pc = 49) (hsd : (T.toSC.cpu k).l "s" = (T.toSC.cpu k).l "d") :
    (∀ c, c ≠ k → H ((T.toSC.cpu k).l "f") (T.toSC.cpu c) = 0) ∧
      H ((T.toSC.cpu k).l "f") (T.toSC.cpu k) = 1 ∧ T.toSC.g "box" 0 ≠ (T.toSC.cpu k).l "f" :=
  sole_sound (ReachT_storeFree prog_storeFree h).1 k hp hsd

/-- info: 'MM.Share.count_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_refs

/-- info: 'MM.Share.held_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms held_live

/-- info: 'MM.Share.freed_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_alone

/-- info: 'MM.Share.sole_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sole_sound

/-- info: 'MM.Share.sole_sound_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sole_sound_tso

end MM.Share
