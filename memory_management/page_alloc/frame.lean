-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import model.Chain
import concurrency.adaptive_spec

/-!
# memory_management/page_alloc/frame.lean

The page frame allocator (PLAN.md, item 8): a free list of frames
under the adaptive lock, emitted as memory_management/page_alloc/frame.c.

A frame is a page of physical memory, named by its page frame number;
`struct frame` is the frame table's entry for it, and the C holds
frames as `struct frame *`. A frame is free, on the list with owner 0,
or owned, off the list with a nonzero owner tag (a thread id in the
test; the memory object when vm arrives), or unmanaged (never handed
to the allocator: the kernel image, holes, memory above the boot
mapping), off the list with owner 0. `frame_alloc(owner)` pops the
head and marks it; `frame_free(f)` requires an owned frame and pushes
it. The boot allocator (memory_management/boot_alloc.c) populates the
list once, before the other CPUs run, by marking each usable frame
owned by boot and freeing it.

The lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean): the invariant and the step theorem
are over the program with the abstract bodies, and `Reach_refines`
reads the theorems off the program with the real bodies, which is the
one the C has. The test program gives every CPU's thread one frame at
birth, as boot does, and has it allocate and free at random; `held`
is the ghost record of the frame it holds.

Theorems (`one_owner`, `freed_once`): a frame with a nonzero owner is
on no free list and is held by exactly the CPU whose thread the owner
names, in `held` or in the middle of its alloc or free; the free list
has no repeats, its members have owner 0, and its count is its length
when no CPU is between the head store and the count store.
-/

set_option linter.unusedSimpArgs false

namespace MemoryManagement.Frame
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- Frames are 1..NFRAMES in the test: one born with each CPU's thread. -/
def NFRAMES : Nat := 4

/-- No frame: the null pointer (frame.h). -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- The allocator's lock, lock 1 of the model. -/
def lockSym : Expr := .sym "&frame_lock" 1

def headRef : Ref := Ref.scalar "fhead"
def nfreeRef : Ref := Ref.scalar "nfree"
def fnextOf (f : Expr) : Ref := Ref.at "fnext" f
def fownerOf (f : Expr) : Ref := Ref.at "fowner" f

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel

/-- `frame_alloc(owner)`: pop the free list's head and mark it. -/
def alloc (acq rel : Stmt) : Stmt :=
  .block (
  .seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.load "f" headRef)
  (.seq (.ite (.eq (.var "f") fNONE) (.seq (releaseCall rel) .ret) .skip)
  (.seq (.load "n" (fnextOf (.var "f")))
  (.seq (.store headRef (.var "n"))
  (.seq (.load "c" nfreeRef)
  (.seq (.store nfreeRef (.sub (.var "c") (.lit 1)))
  (.seq (.store (fownerOf (.var "f")) (.var "owner"))
        (releaseCall rel))))))))))

/-- `frame_free(f)`: an owned frame goes back on the list; an unowned
one is a bug (frame_bad_free panics). -/
def free (acq rel : Stmt) : Stmt :=
  .seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.load "o" (fownerOf (.var "f")))
  (.seq (.ite (.eq (.var "o") (.lit 0))
          (.prim "frame_bad_free")
          (.seq (.store (fownerOf (.var "f")) (.lit 0))
          (.seq (.load "h" headRef)
          (.seq (.store (fnextOf (.var "f")) (.var "h"))
          (.seq (.store headRef (.var "f"))
          (.seq (.load "c" nfreeRef)
                (.store nfreeRef (.add (.var "c") (.lit 1)))))))))
        (releaseCall rel))))

/-- What every CPU in the proof runs, forever: its thread's birth frame
is its own; then it frees the frame it holds or allocates one. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.xchg "_" (fownerOf (.add .cpu (.lit 1))) (.add .cpu (.lit 1)))
  (.seq (.ghost (.assign "held" (.add .cpu (.lit 1))))
  (.«while» .tt
    (.seq (.choose "op" (.lit 2))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.ne (.var "held") (.lit 0))
        (.seq (.assign "f" (.var "held"))
        (.seq (.call "frame_free(f)" (free acq rel))
              (.ghost (.assign "held" (.lit 0)))))
        .skip)
      (.ite (.eq (.var "held") (.lit 0))
        (.seq (.assign "owner" (.add .cpu (.lit 1)))
        (.seq (.call "f = frame_alloc(owner)" (alloc acq rel))
              (.ghost (.assign "held" (.var "f")))))
        .skip))))))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0


theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "fowner" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .assign "held" (.add .cpu (.lit 1)),   -- 3
      .br .tt 57,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 32,   -- 6
      .br (.ne (.var "held") (.lit 0)) 31,   -- 7
      .assign "f" (.var "held"),   -- 8
      .assign "l" (.sym "&frame_lock" 1),   -- 9
      .assign "me" .cpu,   -- 10
      .load "self" (Ref.at "current" (.var "me")),   -- 11
      .br .tt 18,   -- 12
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 13
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 17,   -- 14
      .jmp 18,   -- 15
      .jmp 17,   -- 16
      .jmp 12,   -- 17
      .load "o" (Ref.at "fowner" (.var "f")),   -- 18
      .br (.eq (.var "o") (.lit 0)) 22,   -- 19
      .prim "frame_bad_free",   -- 20
      .jmp 28,   -- 21
      .store (Ref.at "fowner" (.var "f")) (.lit 0),   -- 22
      .load "h" (Ref.scalar "fhead"),   -- 23
      .store (Ref.at "fnext" (.var "f")) (.var "h"),   -- 24
      .store (Ref.scalar "fhead") (.var "f"),   -- 25
      .load "c" (Ref.scalar "nfree"),   -- 26
      .store (Ref.scalar "nfree") (.add (.var "c") (.lit 1)),   -- 27
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 28
      .assign "held" (.lit 0),   -- 29
      .jmp 31,   -- 30
      .jmp 56,   -- 31
      .br (.eq (.var "held") (.lit 0)) 56,   -- 32
      .assign "owner" (.add .cpu (.lit 1)),   -- 33
      .assign "l" (.sym "&frame_lock" 1),   -- 34
      .assign "me" .cpu,   -- 35
      .load "self" (Ref.at "current" (.var "me")),   -- 36
      .br .tt 43,   -- 37
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 38
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 42,   -- 39
      .jmp 43,   -- 40
      .jmp 42,   -- 41
      .jmp 37,   -- 42
      .load "f" (Ref.scalar "fhead"),   -- 43
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 48,   -- 44
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 45
      .jmp 54,   -- 46
      .jmp 48,   -- 47
      .load "n" (Ref.at "fnext" (.var "f")),   -- 48
      .store (Ref.scalar "fhead") (.var "n"),   -- 49
      .load "c" (Ref.scalar "nfree"),   -- 50
      .store (Ref.scalar "nfree") (.sub (.var "c") (.lit 1)),   -- 51
      .store (Ref.at "fowner" (.var "f")) (.var "owner"),   -- 52
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 53
      .assign "held" (.var "f"),   -- 54
      .jmp 56,   -- 55
      .jmp 4   -- 56
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns the allocator's lock: from a successful
CAS to the release, in the free path and in the alloc path. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 14 ∧ c.l "old" = 0) ∨ c.pc = 15 ∨ (18 ≤ c.pc ∧ c.pc ≤ 28) ∨
  (c.pc = 39 ∧ c.l "old" = 0) ∨ c.pc = 40 ∨ (43 ≤ c.pc ∧ c.pc ≤ 45) ∨ (48 ≤ c.pc ∧ c.pc ≤ 53)
/-- `held` is on the list already: from the head store to the clearing of `held`. -/
def pushing (c : Cpu) : Prop := 26 ≤ c.pc ∧ c.pc ≤ 29
/-- `f` is off the list, not yet in `held`. -/
def popping (c : Cpu) : Prop := 50 ≤ c.pc ∧ c.pc ≤ 54 ∧ c.l "f" ≠ 0
/-- The count lags the list by one, either way. -/
def cntLow (c : Cpu) : Prop := 26 ≤ c.pc ∧ c.pc ≤ 27
def cntHigh (c : Cpu) : Prop := 50 ≤ c.pc ∧ c.pc ≤ 51
/-- The CPU holds frame `f`: in `held`, just marked in its allocation,
or just born with it. -/
def ownsF (c : Cpu) (f : Nat) : Prop :=
  c.l "held" = f ∨ ((53 ≤ c.pc ∧ c.pc ≤ 54) ∧ c.l "f" = f) ∨ (c.pc = 3 ∧ f = c.id + 1)

def Nxt (g : Store) (a b : Nat) : Prop := g "fnext" a = b

/-- The CPU names frame `x`: in `held`, or in `f` while freeing or
allocating it. -/
def touches (c : Cpu) (x : Nat) : Prop :=
  c.l "held" = x ∨ ((9 ≤ c.pc ∧ c.pc ≤ 29) ∧ c.l "f" = x) ∨
  ((44 ≤ c.pc ∧ c.pc ≤ 54) ∧ c.l "f" = x ∧ c.l "f" ≠ 0)

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 57
  dead : c.pc ≠ 16 ∧ c.pc ≠ 20 ∧ c.pc ≠ 21 ∧ c.pc ≠ 41 ∧ c.pc ≠ 47
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((11 ≤ c.pc ∧ c.pc ≤ 30) ∨ (36 ≤ c.pc ∧ c.pc ≤ 55)) → c.l "me" = c.id
  self : ((12 ≤ c.pc ∧ c.pc ≤ 30) ∨ (37 ≤ c.pc ∧ c.pc ≤ 55)) → c.l "self" = c.id + 1
  lOne : ((10 ≤ c.pc ∧ c.pc ≤ 30) ∨ (35 ≤ c.pc ∧ c.pc ≤ 55)) → c.l "l" = 1
  holds : holdsL c → g "owner" 1 = c.id + 1
  ownerArg : (34 ≤ c.pc ∧ c.pc ≤ 55) → c.l "owner" = c.id + 1
  heldEarly : c.pc ≤ 3 → c.l "held" = 0
  born : c.pc = 3 → g "fowner" (c.id + 1) = c.id + 1
  heldOK : c.l "held" ≠ 0 → ¬ (23 ≤ c.pc ∧ c.pc ≤ 29) → g "fowner" (c.l "held") = c.id + 1
  heldNZ : (8 ≤ c.pc ∧ c.pc ≤ 29) → c.l "held" ≠ 0
  fHeld : (9 ≤ c.pc ∧ c.pc ≤ 29) → c.l "f" = c.l "held"
  oLoaded : c.pc = 19 → c.l "o" = g "fowner" (c.l "f")
  cleared : (23 ≤ c.pc ∧ c.pc ≤ 28) → g "fowner" (c.l "f") = 0
  /-- At 29 the freed frame may already be someone else's; not this thread's. -/
  notMine29 : c.pc = 29 → g "fowner" (c.l "f") ≠ c.id + 1
  hLoaded : (24 ≤ c.pc ∧ c.pc ≤ 25) → c.l "h" = g "fhead" 0
  linked : c.pc = 25 → g "fnext" (c.l "f") = c.l "h"
  cLoaded27 : c.pc = 27 → c.l "c" = g "nfree" 0
  cLoaded51 : c.pc = 51 → c.l "c" = g "nfree" 0
  heldZero : (33 ≤ c.pc ∧ c.pc ≤ 54) → c.l "held" = 0
  fLoaded44 : c.pc = 44 → c.l "f" = g "fhead" 0
  fNone : (45 ≤ c.pc ∧ c.pc ≤ 46) → c.l "f" = 0
  fHead48 : (48 ≤ c.pc ∧ c.pc ≤ 49) → g "fhead" 0 = c.l "f"
  fNZ : (48 ≤ c.pc ∧ c.pc ≤ 53) → c.l "f" ≠ 0
  nNext : c.pc = 49 → c.l "n" = g "fnext" (c.l "f")
  unownedF : (48 ≤ c.pc ∧ c.pc ≤ 52) → g "fowner" (c.l "f") = 0
  ownedF : c.pc = 53 → g "fowner" (c.l "f") = c.id + 1
  allocDone : c.pc = 54 → c.l "f" ≠ 0 → g "fowner" (c.l "f") = c.id + 1

/-- The free list and who holds what. -/
structure ListsOK (s : Sys n) (L : List Nat) : Prop where
  chain : Chain (Nxt s.g) (s.g "fhead" 0) L
  nodup : L.Nodup
  listed : ∀ f ∈ L, s.g "fowner" f = 0
  cnt : (∀ c, ¬ cntLow (s.cpu c)) → (∀ c, ¬ cntHigh (s.cpu c)) → s.g "nfree" 0 = L.length
  cntL : ∀ c, cntLow (s.cpu c) → s.g "nfree" 0 + 1 = L.length
  cntH : ∀ c, cntHigh (s.cpu c) → s.g "nfree" 0 = L.length + 1
  heldNL : ∀ c, (s.cpu c).l "held" ≠ 0 → ¬ pushing (s.cpu c) → (s.cpu c).l "held" ∉ L
  popped : ∀ c, popping (s.cpu c) → (s.cpu c).l "f" ∉ L
  owned : ∀ f, s.g "fowner" f ≠ 0 → f ∉ L ∧ ∃ c, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (s.cpu c) f
  /-- A frame whose CPU has not been born is nobody's yet. -/
  unborn : ∀ c, (s.cpu c).pc ≤ 2 →
    s.g "fowner" ((s.cpu c).id + 1) = 0 ∧ (s.cpu c).id + 1 ∉ L ∧ ∀ c', ¬ touches (s.cpu c') ((s.cpu c).id + 1)
  dead0 : s.g "fowner" 0 = 0

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  lists : ∃ L, ListsOK s L

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsL]
  lists := ⟨[], by
    refine ⟨.nil, List.nodup_nil, fun f h => by simp at h, fun _ _ => rfl, fun c h => by simp [init, cntLow] at h,
            fun c h => by simp [init, cntHigh] at h, fun c h => by simp [init] at h,
            fun c h => by simp [init, popping] at h, fun f h => by simp [init] at h,
            fun c _ => ⟨rfl, by simp, fun c' => by simp [init, touches]⟩, rfl⟩⟩

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

theorem Inv.thread_eq (h : Inv s) {c c' : Fin n} (e : (s.cpu c).id + 1 = (s.cpu c').id + 1) : c = c' := by
  rw [h.ids, h.ids] at e; exact Fin.ext (by omega)

/-- Two holders of the lock are one CPU. -/
theorem Inv.mutex (h : Inv s) (c c' : Fin n) (hc : holdsL (s.cpu c)) (hc' : holdsL (s.cpu c')) : c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  exact h.thread_eq (h1.symm.trans h2)

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

/-- The words the invariant reads. -/
def relevant (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "fowner" ∨ w = "fhead" ∨ w = "fnext" ∨ w = "nfree"

/-- CpuOK survives a change of globals that leaves this CPU's `current`
word, the lock word while it holds, and the frames it names alone. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" 1 = g "owner" 1)
    (hheld : c.l "held" ≠ 0 → ¬ (23 ≤ c.pc ∧ c.pc ≤ 29) → g' "fowner" (c.l "held") = g "fowner" (c.l "held"))
    (hborn : c.pc = 3 → g' "fowner" (c.id + 1) = g "fowner" (c.id + 1))
    (hf : ((19 ≤ c.pc ∧ c.pc ≤ 28) ∨ (48 ≤ c.pc ∧ c.pc ≤ 54)) →
            g' "fowner" (c.l "f") = g "fowner" (c.l "f") ∧ g' "fnext" (c.l "f") = g "fnext" (c.l "f"))
    (hf29 : c.pc = 29 → g' "fowner" (c.l "f") ≠ c.id + 1 ∨ g' "fowner" (c.l "f") = g "fowner" (c.l "f"))
    (hhead : holdsL c → g' "fhead" 0 = g "fhead" 0 ∧ g' "nfree" 0 = g "nfree" 0) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lOne := h.lOne
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  ownerArg := h.ownerArg
  heldEarly := h.heldEarly
  born := fun hp => by rw [hborn hp]; exact h.born hp
  heldOK := fun h1 h2 => by rw [hheld h1 h2]; exact h.heldOK h1 h2
  heldNZ := h.heldNZ
  fHeld := h.fHeld
  oLoaded := fun hp => by rw [(hf (Or.inl ⟨by omega, by omega⟩)).1]; exact h.oLoaded hp
  cleared := fun hp => by rw [(hf (Or.inl ⟨by omega, by omega⟩)).1]; exact h.cleared hp
  notMine29 := fun hp => by
    rcases hf29 hp with hne | heq
    · exact hne
    · rw [heq]; exact h.notMine29 hp
  hLoaded := fun hp => by rw [(hhead (by unfold holdsL; omega)).1]; exact h.hLoaded hp
  linked := fun hp => by rw [(hf (Or.inl ⟨by omega, by omega⟩)).2]; exact h.linked hp
  cLoaded27 := fun hp => by rw [(hhead (by unfold holdsL; omega)).2]; exact h.cLoaded27 hp
  cLoaded51 := fun hp => by rw [(hhead (by unfold holdsL; omega)).2]; exact h.cLoaded51 hp
  heldZero := h.heldZero
  fLoaded44 := fun hp => by rw [(hhead (by unfold holdsL; omega)).1]; exact h.fLoaded44 hp
  fNone := h.fNone
  fHead48 := fun hp => by rw [(hhead (by unfold holdsL; omega)).1]; exact h.fHead48 hp
  fNZ := h.fNZ
  nNext := fun hp => by rw [(hf (Or.inr ⟨by omega, by omega⟩)).2]; exact h.nNext hp
  unownedF := fun hp => by rw [(hf (Or.inr ⟨by omega, by omega⟩)).1]; exact h.unownedF hp
  ownedF := fun hp => by rw [(hf (Or.inr ⟨by omega, by omega⟩)).1]; exact h.ownedF hp
  allocDone := fun hp hz => by rw [(hf (Or.inr ⟨by omega, by omega⟩)).1]; exact h.allocDone hp hz

/-- CpuOK survives a change of globals off the relevant words entirely. -/
theorem CpuOK.frame_irrelevant {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hg : ∀ w i, relevant w → g' w i = g w i) : CpuOK g' c :=
  h.frame (hg _ _ (by simp [relevant])) (fun _ => hg _ _ (by simp [relevant])) (fun _ _ => hg _ _ (by simp [relevant]))
    (fun _ => hg _ _ (by simp [relevant])) (fun _ => ⟨hg _ _ (by simp [relevant]), hg _ _ (by simp [relevant])⟩)
    (fun _ => Or.inr (hg _ _ (by simp [relevant])))
    (fun _ => ⟨hg _ _ (by simp [relevant]), hg _ _ (by simp [relevant])⟩)

/-- A step that changes none of the relevant words: `k`'s new CpuOK,
and how `k`'s roles move. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, relevant w → ¬ (w = "current" ∧ i = (s.cpu k).id) → w ≠ "owner" → g' w i = s.g w i)
    (hown : ∀ c, c ≠ k → holdsL (s.cpu c) → g' "owner" 1 = s.g "owner" 1)
    (hok : CpuOK g' c')
    (hcl : cntLow c' ↔ cntLow (s.cpu k)) (hch : cntHigh c' ↔ cntHigh (s.cpu k))
    (hheld : ∀ L, ListsOK s L → c'.l "held" ≠ 0 → ¬ pushing c' → c'.l "held" ∉ L)
    (hpop : ∀ L, ListsOK s L → popping c' → c'.l "f" ∉ L)
    (howns : ∀ L, ListsOK s L → ∀ f, s.g "fowner" f = (s.cpu k).id + 1 → ownsF (s.cpu k) f → ownsF c' f)
    (hpc2 : c'.pc ≤ 2 → (s.cpu k).pc ≤ 2)
    (htouch : ∀ c, c ≠ k → (s.cpu c).pc ≤ 2 → ¬ touches c' ((s.cpu c).id + 1)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  refine ⟨ids_upd' h k c' hid, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hok
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      refine (h.cpu c).frame (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp)) (hown c hck)
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp)) (fun _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ => ⟨hg _ _ (by simp [relevant]) (by simp) (by simp), hg _ _ (by simp [relevant]) (by simp) (by simp)⟩)
        (fun _ => Or.inr (hg _ _ (by simp [relevant]) (by simp) (by simp)))
        (fun _ => ⟨hg _ _ (by simp [relevant]) (by simp) (by simp), hg _ _ (by simp [relevant]) (by simp) (by simp)⟩)
  · have hg' : ∀ w i, (w = "fowner" ∨ w = "fhead" ∨ w = "fnext" ∨ w = "nfree") → g' w i = s.g w i :=
      fun w i hw => hg w i (by rcases hw with rfl|rfl|rfl|rfl <;> simp [relevant])
        (by rcases hw with rfl|rfl|rfl|rfl <;> simp) (by rcases hw with rfl|rfl|rfl|rfl <;> simp)
    have hfn : ∀ a b, Nxt g' a b ↔ Nxt s.g a b := fun a b => by
      simp only [Nxt, hg' "fnext" a (by simp)]
    refine ⟨?_, hL.nodup, fun f hf => ?_, fun h1 h2 => ?_, fun c hc => ?_, fun c hc => ?_, fun c h1 h2 => ?_,
            fun c hc => ?_, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt g') (g' "fhead" 0) L
      rw [hg' "fhead" 0 (by simp)]; exact hL.chain.congr_on fun a _ b => (hfn a b).symm
    · show g' "fowner" f = 0; rw [hg' _ _ (by simp)]; exact hL.listed f hf
    · show g' "nfree" 0 = L.length
      rw [hg' _ _ (by simp)]
      refine hL.cnt (fun c => ?_) (fun c => ?_)
      · by_cases hck : c = k
        · subst hck; have := h1 c; simp only [upd_same] at this; exact fun hc => this (hcl.2 hc)
        · have := h1 c; simp only [upd_ne _ _ _ _ hck] at this; exact this
      · by_cases hck : c = k
        · subst hck; have := h2 c; simp only [upd_same] at this; exact fun hc => this (hch.2 hc)
        · have := h2 c; simp only [upd_ne _ _ _ _ hck] at this; exact this
    · show g' "nfree" 0 + 1 = L.length
      rw [hg' _ _ (by simp)]
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hL.cntL c (hcl.1 hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.cntL c hc
    · show g' "nfree" 0 = L.length + 1
      rw [hg' _ _ (by simp)]
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hL.cntH c (hch.1 hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.cntH c hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at h1 h2 ⊢; exact hheld L hL h1 h2
      · simp only [upd_ne _ _ _ _ hck] at h1 h2 ⊢; exact hL.heldNL c h1 h2
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact hpop L hL hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.popped c hc
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hg' _ _ (by simp)]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨hnl, c, ?_, ?_⟩
      · show g' "fowner" f = (upd s.cpu k c' c).id + 1
        rw [hg' _ _ (by simp), htag]
        by_cases hck : c = k
        · subst hck; simp only [upd_same, hid]
        · simp only [upd_ne _ _ _ _ hck]
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact howns L hL f htag how
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        have hc0 := hpc2 hc
        obtain ⟨h1, h2, h3⟩ := hL.unborn c hc0
        refine ⟨?_, ?_, fun c₂ => ?_⟩
        · show g' "fowner" (c'.id + 1) = 0; rw [hg' _ _ (by simp), hid]; exact h1
        · rw [hid]; exact h2
        · by_cases hck2 : c₂ = c
          · subst hck2; simp only [upd_same, hid]
            intro ht; rcases ht with e | ⟨hr, -⟩ | ⟨hr, -⟩
            · rw [hok.heldEarly (by omega)] at e; omega
            · omega
            · omega
          · simp only [upd_ne _ _ _ _ hck2, hid]; exact h3 c₂
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
        refine ⟨?_, h2, fun c₂ => ?_⟩
        · show g' "fowner" _ = 0; rw [hg' _ _ (by simp)]; exact h1
        · by_cases hck2 : c₂ = k
          · subst hck2; simp only [upd_same]; exact htouch c hck hc
          · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show g' "fowner" 0 = 0; rw [hg' _ _ (by simp)]; exact hL.dead0

/-! ## Closers -/

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the rest from
its old clauses and the instruction. -/
macro "fr_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klOne, kholds, kownerArg, kheldEarly, kborn, kheldOK,
                   kheldNZ, kfHeld, koLoaded, kcleared, knotMine29, khLoaded, klinked, kcLoaded27, kcLoaded51, kheldZero, kfLoaded44,
                   kfNone, kfHead48, kfNZ, knNext, kunownedF, kownedF, kallocDone⟩ := hk
             constructor <;> (try intro hh) <;> (try intro hh2) <;>
               simp only [$hp:ident, holdsL, upd_apply, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, NFRAMES] at * <;>
               (try simp_all) <;> omega))

set_option hygiene false in
/-- The obligations of `Inv.local` at a pc that writes no relevant
word, by arithmetic over `hL`; `k`'s CpuOK by `fr_ok`. -/
macro "fr_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hown ?hok ?hcl ?hch ?hheld ?hpop ?howns ?hpc2 ?htouch
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
             case hown => intro c _ _; first | rfl | simp [Store.set_def]
             case hcl => simp [cntLow, $hp:ident, upd_apply] <;> omega
             case hch => simp [cntHigh, $hp:ident, upd_apply] <;> omega
             case hheld =>
               intro L hL h1 h2
               simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
               first
               | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
               | (exfalso; exact h1 rfl)
             case hpop =>
               intro L hL hc
               simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
               first
               | exact hL.popped k (by simp only [popping, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
               | (simp only [popping, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
               | (have hfn := hk.fNone (by omega)
                  simp only [popping, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
             case howns =>
               intro L hL f hf how
               have hd0 := hL.dead0
               (try have khz := hk.heldZero (by omega))
               simp only [ownsF, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
               first | omega | (exfalso; obtain rfl : f = 0 := by omega; rw [hd0] at hf; omega)
             case hpc2 => intro h2; simp at h2 <;> omega
             case htouch =>
               intro c hck h2 ht
               obtain ⟨L, hL⟩ := h.lists
               have hu := (hL.unborn c h2).2.2 k
               simp only [touches, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
               omega
             case hok => fr_ok $hp))

set_option hygiene false in
macro "fr_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
             fr_close $hp))

set_option hygiene false in
macro "fr_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true]
             fr_close $hp))

/-- pc 3: the birth frame becomes `held`. -/
theorem Inv.born3 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 3) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hb := hk.born hp
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
  · fr_ok hp
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    exact (hL.owned _ (by rw [hb]; omega)).1
  · intro L hL hc; simp [popping] at hc
  · intro L hL f hf how
    have hhe := hk.heldEarly (by omega)
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    rcases how with e | e | e
    · exfalso; rw [hhe] at e; subst e; rw [hL.dead0] at hf; omega
    · omega
    · omega
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    rcases ht with e | e | e
    · exact hck (h.thread_eq e).symm
    · omega
    · omega


/-- pc 29: the freed frame leaves `held`. -/
theorem Inv.unhold (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hnm := hk.notMine29 hp
  have hfh := hk.fHeld (by omega)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
  · fr_ok hp
  · intro L hL h1 h2; simp at h1
  · intro L hL hc; simp [popping] at hc
  · intro L hL f hf how
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    rcases how with e | e | e
    · exfalso; rw [← e, ← hfh] at hf; exact hnm hf
    · omega
    · omega
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega

/-- pc 54: the allocated frame enters `held`. -/
theorem Inv.hold (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hdone := hk.allocDone hp
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
  · fr_ok hp
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    exact hL.popped k ⟨by omega, by omega, h1⟩
  · intro L hL hc; simp [popping] at hc
  · intro L hL f hf how
    have hhz := hk.heldZero (by omega)
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    rcases how with e | e | e
    · exfalso; rw [hhz] at e; subst e; rw [hL.dead0] at hf; omega
    · omega
    · omega
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega

/-- pc 43: the head is loaded; if it is a frame, it is on the list. -/
theorem Inv.loadHead (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 43) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
  · fr_ok hp
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    exact hL.heldNL k h1 (by simp [pushing, hp])
  · intro L hL hc; simp [popping] at hc
  · intro L hL f hf how
    have hhz := hk.heldZero (by omega)
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    rcases how with e | e | e
    · exact Or.inl e
    · omega
    · omega
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    obtain ⟨-, hnl, hu⟩ := hL.unborn c h2
    have hu := hu k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    rcases ht with e | e | ⟨-, e, hz⟩
    · exact hu (Or.inl e)
    · omega
    · exact hnl (by rw [← e]; exact hL.chain.head_mem hz)

/-! ## Helpers for the special steps -/

/-- While `k` holds the lock, no other CPU does. -/
theorem Inv.not_holding (h : Inv s) {k c : Fin n} (hck : c ≠ k) (hk : holdsL (s.cpu k)) : ¬ holdsL (s.cpu c) :=
  fun hc => hck (h.mutex c k hc hk)

/-- While `k` holds the lock, no other CPU is in a count window. -/
theorem Inv.no_window (h : Inv s) {k c : Fin n} (hck : c ≠ k) (hk : holdsL (s.cpu k)) :
    ¬ cntLow (s.cpu c) ∧ ¬ cntHigh (s.cpu c) := by
  have := h.not_holding hck hk
  exact ⟨fun hc => this (by unfold holdsL cntLow at *; omega), fun hc => this (by unfold holdsL cntHigh at *; omega)⟩

/-- The count, read by the lock's holder outside its own windows. -/
theorem ListsOK.cnt_clean {L : List Nat} (hL : ListsOK s L) (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k))
    (hkl : ¬ cntLow (s.cpu k)) (hkh : ¬ cntHigh (s.cpu k)) : s.g "nfree" 0 = L.length := by
  refine hL.cnt (fun c => ?_) (fun c => ?_)
  · by_cases hck : c = k
    · subst hck; exact hkl
    · exact (h.no_window hck hk).1
  · by_cases hck : c = k
    · subst hck; exact hkh
    · exact (h.no_window hck hk).2

/-- A frame `k` holds, or has taken off the list and not yet marked,
is named by no other CPU: `k` holds the lock, so the others are
outside their sections, where every frame they name is their own. -/
theorem Inv.frame_private (h : Inv s) {L : List Nat} (hL : ListsOK s L) (k : Fin n) {x : Nat} (hx : x ≠ 0)
    (hk : holdsL (s.cpu k)) (hown : s.g "fowner" x = (s.cpu k).id + 1 ∨ (s.g "fowner" x = 0 ∧ x ∉ L))
    (c : Fin n) (hck : c ≠ k) :
    ((s.cpu c).l "held" ≠ 0 → ¬ (23 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 29) → (s.cpu c).l "held" ≠ x) ∧
    ((s.cpu c).pc = 3 → (s.cpu c).id + 1 ≠ x) ∧
    (((19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 28) ∨ (48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 54)) → (s.cpu c).l "f" ≠ x) := by
  have hc := h.cpu c
  have hnh := h.not_holding hck hk
  have hne := h.id_ne hck
  have hnot : ∀ y, s.g "fowner" y = (s.cpu c).id + 1 → y ≠ x := by
    intro y hy e
    subst e
    rcases hown with ho | ⟨ho, -⟩
    · rw [hy] at ho; omega
    · rw [hy] at ho; omega
  refine ⟨fun h1 h2 => hnot _ (hc.heldOK h1 h2), fun h3 => hnot _ (hc.born h3), fun hr => ?_⟩
  have h54 : (s.cpu c).pc = 54 := by unfold holdsL at hnh; omega
  by_cases hz : (s.cpu c).l "f" = 0
  · rw [hz]; exact Ne.symm hx
  · exact hnot _ (hc.allocDone h54 hz)

/-- The unborn CPUs' frames are not `k`'s `f` while `k` names it. -/
theorem Inv.f_not_unborn (h : Inv s) {L : List Nat} (hL : ListsOK s L) (k : Fin n)
    (hr : (9 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 29) ∨ ((44 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 54) ∧ (s.cpu k).l "f" ≠ 0)) :
    ∀ c, (s.cpu c).pc ≤ 2 → (s.cpu k).l "f" ≠ (s.cpu c).id + 1 := by
  intro c hc e
  apply (hL.unborn c hc).2.2 k
  rcases hr with hr | ⟨hr, hz⟩
  · exact Or.inr (Or.inl ⟨hr, e⟩)
  · exact Or.inr (Or.inr ⟨hr, e, hz⟩)

/-- Others' CpuOK when `k`, holding the lock, writes one word of frame
`x` that no other CPU names, and nothing else. -/
theorem Inv.others_frame (h : Inv s) {L : List Nat} (hL : ListsOK s L) (k : Fin n) {x : Nat} (hx : x ≠ 0)
    (hk : holdsL (s.cpu k)) (hown : s.g "fowner" x = (s.cpu k).id + 1 ∨ (s.g "fowner" x = 0 ∧ x ∉ L))
    {g' : Store}
    (hg : ∀ w i, i ≠ x → g' w i = s.g w i) (hcur : ∀ i, g' "current" i = s.g "current" i)
    (hhead : g' "fhead" 0 = s.g "fhead" 0) (hnf : g' "nfree" 0 = s.g "nfree" 0)
    (hval : ∀ c, c ≠ k → g' "fowner" x ≠ (s.cpu c).id + 1) :
    ∀ c, c ≠ k → CpuOK g' (s.cpu c) := by
  intro c hck
  obtain ⟨hA, hB, hC⟩ := h.frame_private hL k hx hk hown c hck
  refine (h.cpu c).frame (hcur _) (fun hc => absurd hc (h.not_holding hck hk))
    (fun h1 h2 => hg _ _ (hA h1 h2)) (fun h3 => hg _ _ (hB h3))
    (fun hr => ⟨hg _ _ (hC hr), hg _ _ (hC hr)⟩) (fun _ => ?_) (fun hc => absurd hc (h.not_holding hck hk))
  by_cases e : (s.cpu c).l "f" = x
  · left; rw [e]; exact hval c hck
  · right; exact hg _ _ e

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl ?_ (fun _ _ _ => by simp [Store.set_def]) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
    ?_ ?_ ?_ (fun _ => by omega) ?_
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨rfl, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · fr_ok hp
  · intro L hL h1 h2; have := hk.heldEarly (by omega); simp at h1; omega
  · intro L hL hc; simp [popping] at hc
  · intro L hL f hf how
    have hhe := hk.heldEarly (by omega)
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    rcases how with e | e | e
    · exact Or.inl e
    · omega
    · omega
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega

/-- pc 2: the birth frame is marked as this thread's. -/
theorem Inv.born2 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhe := hk.heldEarly (by omega)
  obtain ⟨hfo, hnl, hto⟩ := hL.unborn k (by omega)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      have ht := hto c
      have hfne : (s.cpu c).l "f" ≠ (s.cpu k).id + 1 ∨
          ¬ ((19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 28) ∨ (48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 54)) := by
        by_cases hr : (19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 28) ∨ (48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 54)
        · left; intro e; apply ht
          rcases hr with hr | hr
          · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, e⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, e, by omega⟩)
        · right; exact hr
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) ?_ ?_ ?_ ?_
        (fun _ => by simp [Store.set_def])
      · intro h1 _
        have : (s.cpu c).l "held" ≠ (s.cpu k).id + 1 := fun e => ht (Or.inl e)
        simp [Store.set_def, this]
      · intro _
        simp [Store.set_def, hne]
      · intro hr
        rcases hfne with hfne | hfne
        · refine ⟨?_, by simp [Store.set_def]⟩
          simp only [Store.set_def]; rw [if_neg (fun e => hfne e.2)]
        · exact absurd hr hfne
      · intro _; right; simp [Store.set_def]
        intro e; exact absurd (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, e⟩)) ht
  · have hG : ∀ w i, ¬ (w = "fowner" ∧ i = (s.cpu k).id + 1) →
        (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) w i = s.g w i := fun w i hne => by
      simp only [Store.set_def]; rw [if_neg hne]
    have hk1 : (s.cpu k).id + 1 ≠ 0 := by omega
    refine ⟨?_, hL.nodup, fun f hf => ?_, fun h1 h2 => ?_, fun c hc => ?_, fun c hc => ?_, fun c h1 h2 => ?_,
            fun c hc => ?_, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "fhead" 0) L
      rw [hG "fhead" 0 (by simp)]
      exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hG "fnext" a (by simp)]
    · show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "fowner" f = 0
      rw [hG _ _ (fun e => hnl (e.2 ▸ hf))]; exact hL.listed f hf
    · show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "nfree" 0 = L.length
      rw [hG "nfree" 0 (by simp)]
      refine hL.cnt (fun c => ?_) (fun c => ?_)
      · by_cases hck : c = k
        · subst hck; simp [cntLow, hp]
        · have := h1 c; simp only [upd_ne _ _ _ _ hck] at this; exact this
      · by_cases hck : c = k
        · subst hck; simp [cntHigh, hp]
        · have := h2 c; simp only [upd_ne _ _ _ _ hck] at this; exact this
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "nfree" 0 + 1 = L.length
      rw [hG "nfree" 0 (by simp)]; exact hL.cntL c hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "nfree" 0 = L.length + 1
      rw [hG "nfree" 0 (by simp)]; exact hL.cntH c hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at h1; simp [hhe] at h1
      · simp only [upd_ne _ _ _ _ hck] at h1 h2 ⊢; exact hL.heldNL c h1 h2
    · by_cases hck : c = k
      · subst hck; simp [upd_same, popping] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.popped c hc
    · by_cases hfk : f = (s.cpu k).id + 1
      · subst hfk
        refine ⟨hnl, k, ?_, ?_⟩
        · simp [Store.set_def]
        · simp only [upd_same]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have hf' : s.g "fowner" f ≠ 0 := by rw [← hG _ _ (fun e => hfk e.2)]; exact hf
        obtain ⟨hnl', c, htag, how⟩ := hL.owned f hf'
        have hck : c ≠ k := by
          intro e; subst e
          rcases how with e | ⟨hr, -⟩ | ⟨hr, -⟩
          · rw [hhe] at e; subst e; rw [hL.dead0] at hf'; exact hf' rfl
          · omega
          · omega
        refine ⟨hnl', c, ?_, ?_⟩
        · show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "fowner" f = (upd s.cpu k _ c).id + 1
          rw [hG _ _ (fun e => hfk e.2), upd_ne _ _ _ _ hck]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by have := h.id_ne hck; omega
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "fowner" _ = 0
        rw [hG _ _ (fun e => hne e.2)]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          intro ht; simp [touches, hhe] at ht <;> omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fowner" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "fowner" 0 = 0
      rw [hG _ _ (fun e => hk1 e.2.symm)]; exact hL.dead0

/-- pc 13: the CAS on the lock word. -/
theorem Inv.casFree (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hself := hk.self (by omega)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  simp only [hl1]
  by_cases e : s.g "owner" 1 = 0
  · simp only [e, ite_true]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
      (fun c hck hc => by have := (h.cpu c).holds hc; omega) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
      ?_ ?_ ?_ (by simp) ?_
    · constructor
      range_closer [holdsL]
      case pcMax => simp
      case dead => simp
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case me => intro _; simpa [upd_apply] using hk.me (by omega)
      case self => intro _; simpa [upd_apply] using hself
      case lOne => intro _; simpa [upd_apply] using hl1
      case holds => intro _; simp [Store.set_def, hself]
      case heldOK => intro h1 h2; simp only [upd_apply, String.reduceEq, ite_false] at h1 ⊢; simpa [Store.set_def] using hk.heldOK h1 (by omega)
      case heldNZ => intro _; simpa [upd_apply] using hk.heldNZ (by omega)
      case fHeld => intro _; simpa [upd_apply] using hk.fHeld (by omega)
    · intro L hL h1 h2
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
      first
      | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
      | (exfalso; have := hk.heldZero (by omega); omega)
    · intro L hL hc
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
      first
      | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
      | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
      | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
    · intro L hL f hf how
      simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
      first
      | omega
      | (rcases how with e' | e' | e'
         · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
         · omega
         · omega)
    · intro c hck h2 ht
      obtain ⟨L, hL⟩ := h.lists
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega
  · simp only [e, ite_false]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp])
      (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
    · fr_ok hp
    · intro L hL h1 h2
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
      first
      | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
      | (exfalso; have := hk.heldZero (by omega); omega)
    · intro L hL hc
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
      first
      | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
      | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
      | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
    · intro L hL f hf how
      simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
      first
      | omega
      | (rcases how with e' | e' | e'
         · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
         · omega
         · omega)
    · intro c hck h2 ht
      obtain ⟨L, hL⟩ := h.lists
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega

/-- pc 38: the CAS on the lock word. -/
theorem Inv.casAlloc (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 38) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hself := hk.self (by omega)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  simp only [hl1]
  by_cases e : s.g "owner" 1 = 0
  · simp only [e, ite_true]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
      (fun c hck hc => by have := (h.cpu c).holds hc; omega) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
      ?_ ?_ ?_ (by simp) ?_
    · constructor
      range_closer [holdsL]
      case pcMax => simp
      case dead => simp
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case me => intro _; simpa [upd_apply] using hk.me (by omega)
      case self => intro _; simpa [upd_apply] using hself
      case lOne => intro _; simpa [upd_apply] using hl1
      case holds => intro _; simp [Store.set_def, hself]
      case ownerArg => intro _; simpa [upd_apply] using hk.ownerArg (by omega)
      case heldOK => intro h1 _; simp only [upd_apply, String.reduceEq, ite_false] at h1; exact absurd (hk.heldZero (by omega)) h1
      case heldZero => intro _; simpa [upd_apply] using hk.heldZero (by omega)
    · intro L hL h1 h2
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
      first
      | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
      | (exfalso; have := hk.heldZero (by omega); omega)
    · intro L hL hc
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
      first
      | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
      | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
      | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
    · intro L hL f hf how
      simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
      first
      | omega
      | (rcases how with e' | e' | e'
         · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
         · omega
         · omega)
    · intro c hck h2 ht
      obtain ⟨L, hL⟩ := h.lists
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega
  · simp only [e, ite_false]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp])
      (by simp [cntHigh, hp]) ?_ ?_ ?_ (by simp) ?_
    · fr_ok hp
    · intro L hL h1 h2
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
      first
      | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
      | (exfalso; have := hk.heldZero (by omega); omega)
    · intro L hL hc
      simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
      first
      | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
      | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
      | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
    · intro L hL f hf how
      simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
      first
      | omega
      | (rcases how with e' | e' | e'
         · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
         · omega
         · omega)
    · intro c hck h2 ht
      obtain ⟨L, hL⟩ := h.lists
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega

/-- pc 28: the release of the lock word. -/
theorem Inv.releaseFree (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  simp only [hl1]
  refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
    (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
    ?_ ?_ ?_ (by simp) ?_
  · constructor
    range_closer [holdsL]
    case pcMax => simp
    case dead => simp
    case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
    case me => intro _; simpa [upd_apply] using hk.me (by omega)
    case self => intro _; simpa [upd_apply] using hk.self (by omega)
    case lOne => intro _; simpa [upd_apply] using hl1
    case heldNZ => intro _; simpa [upd_apply] using hk.heldNZ (by omega)
    case fHeld => intro _; simpa [upd_apply] using hk.fHeld (by omega)
    case heldOK => intro _ h2; exfalso; apply h2; constructor <;> simp
    case notMine29 => intro _; simp only [upd_apply, String.reduceEq, ite_false, Store.set_def]; rw [hk.cleared (by omega)]; simp
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    first
    | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
    | (exfalso; have := hk.heldZero (by omega); omega)
  · intro L hL hc
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
    first
    | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
    | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
    | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
  · intro L hL f hf how
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    first
    | omega
    | (rcases how with e' | e' | e'
       · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
       · omega
       · omega)
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega
/-- pc 45: the release of the lock word. -/
theorem Inv.releaseNone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 45) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  simp only [hl1]
  refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
    (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
    ?_ ?_ ?_ (by simp) ?_
  · constructor
    range_closer [holdsL]
    case pcMax => simp
    case dead => simp
    case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
    case me => intro _; simpa [upd_apply] using hk.me (by omega)
    case self => intro _; simpa [upd_apply] using hk.self (by omega)
    case lOne => intro _; simpa [upd_apply] using hl1
    case ownerArg => intro _; simpa [upd_apply] using hk.ownerArg (by omega)
    case heldZero => intro _; simpa [upd_apply] using hk.heldZero (by omega)
    case heldOK => intro h1 _; simp only [upd_apply, String.reduceEq, ite_false] at h1; exact absurd (hk.heldZero (by omega)) h1
    case fNone => intro _; simpa [upd_apply] using hk.fNone (by omega)
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    first
    | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
    | (exfalso; have := hk.heldZero (by omega); omega)
  · intro L hL hc
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
    first
    | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
    | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
    | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
  · intro L hL f hf how
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    first
    | omega
    | (rcases how with e' | e' | e'
       · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
       · omega
       · omega)
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega
/-- pc 53: the release of the lock word. -/
theorem Inv.releaseAlloc (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  simp only [hl1]
  refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
    (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
    ?_ ?_ ?_ (by simp) ?_
  · constructor
    range_closer [holdsL]
    case pcMax => simp
    case dead => simp
    case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
    case me => intro _; simpa [upd_apply] using hk.me (by omega)
    case self => intro _; simpa [upd_apply] using hk.self (by omega)
    case lOne => intro _; simpa [upd_apply] using hl1
    case ownerArg => intro _; simpa [upd_apply] using hk.ownerArg (by omega)
    case heldZero => intro _; simpa [upd_apply] using hk.heldZero (by omega)
    case heldOK => intro h1 _; simp only [upd_apply, String.reduceEq, ite_false] at h1; exact absurd (hk.heldZero (by omega)) h1
    case allocDone => intro _ _; simp only [upd_apply, String.reduceEq, ite_false]; simpa [Store.set_def] using hk.ownedF (by omega)
  · intro L hL h1 h2
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at h1 h2 ⊢
    first
    | exact hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega))
    | (exfalso; have := hk.heldZero (by omega); omega)
  · intro L hL hc
    simp only [upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢
    first
    | exact hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega)
    | (simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc <;> omega)
    | (have := hk.fNone (by omega); simp only [popping, hp] at hc <;> omega)
  · intro L hL f hf how
    simp only [ownsF, hp, upd_apply, String.reduceEq, ite_true, ite_false] at how ⊢
    first
    | omega
    | (rcases how with e' | e' | e'
       · exfalso; have := hk.heldZero (by omega); rw [this] at e'; subst e'; rw [hL.dead0] at hf; omega
       · omega
       · omega)
  · intro c hck h2 ht
    obtain ⟨L, hL⟩ := h.lists
    have hu := (hL.unborn c h2).2.2 k
    simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
    omega

/-- pc 44: is there a frame? -/
theorem Inv.testHead (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 44) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hfl := hk.fLoaded44 hp
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hhz := hk.heldZero (by omega)
  by_cases hc : (s.cpu k).l "f" = 0
  · step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
    simp only [hc, beq_self_eq_true, ite_true]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
      (fun L hL h1 _ => by simp at h1; omega) (fun L hL hc' => by simp [popping] at hc')
      (fun L hL f hf how => by simp only [ownsF, hp, upd_apply] at how ⊢; omega) (by simp) ?_
    · constructor
      range_closer [holdsL]
      case pcMax => simp
      case cur => intro _; exact hk.cur (by omega)
      case me => intro _; exact hk.me (by omega)
      case self => intro _; exact hk.self (by omega)
      case lOne => intro _; exact hk.lOne (by omega)
      case holds => intro _; exact hk.holds (by unfold holdsL; omega)
      case ownerArg => intro _; exact hk.ownerArg (by omega)
      case dead => simp
    · intro c hck h2 ht
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega
  · have hun : s.g "fowner" ((s.cpu k).l "f") = 0 :=
      hL.listed _ (by rw [hfl]; exact hL.chain.head_mem (by rw [← hfl]; exact hc))
    step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
    simp only [beq_iff_eq, hc, ite_false]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [cntLow, hp]) (by simp [cntHigh, hp])
      (fun L hL h1 _ => by simp at h1; omega) (fun L hL hc' => by simp [popping] at hc')
      (fun L hL f hf how => by simp only [ownsF, hp, upd_apply] at how ⊢; omega) (by simp) ?_
    · constructor
      range_closer [holdsL]
      case pcMax => simp
      case cur => intro _; exact hk.cur (by omega)
      case me => intro _; exact hk.me (by omega)
      case self => intro _; exact hk.self (by omega)
      case lOne => intro _; exact hk.lOne (by omega)
      case holds => intro _; exact hk.holds (by unfold holdsL; omega)
      case ownerArg => intro _; exact hk.ownerArg (by omega)
      case dead => simp
      case fHead48 => intro _; exact hfl.symm
    · intro c hck h2 ht
      have hu := (hL.unborn c h2).2.2 k
      simp only [touches, hp, upd_apply, String.reduceEq, ite_true, ite_false] at ht hu
      omega

/-- A list word moved by the lock's holder: the clauses about the
other CPUs' roles, when `L` is kept. -/
theorem ListsOK.roles_held {L : List Nat} (hL : ListsOK s L) (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hk : holdsL (s.cpu k))
    (hfo : ∀ x, x ∈ L → g' "fowner" x = s.g "fowner" x)
    (hheadL : ∀ c, c ≠ k → (s.cpu c).l "held" ≠ 0 → ¬ pushing (s.cpu c) → (s.cpu c).l "held" ∉ L)
    (hkheld : c'.l "held" ≠ 0 → ¬ pushing c' → c'.l "held" ∉ L)
    (hkpop : popping c' → c'.l "f" ∉ L)
    (hkcl : ¬ cntLow c') (hkch : ¬ cntHigh c')
    (hnf : g' "nfree" 0 = L.length) :
    (∀ f ∈ L, g' "fowner" f = 0) ∧
    ((∀ c, ¬ cntLow (upd s.cpu k c' c)) → (∀ c, ¬ cntHigh (upd s.cpu k c' c)) → g' "nfree" 0 = L.length) ∧
    (∀ c, cntLow (upd s.cpu k c' c) → g' "nfree" 0 + 1 = L.length) ∧
    (∀ c, cntHigh (upd s.cpu k c' c) → g' "nfree" 0 = L.length + 1) ∧
    (∀ c, (upd s.cpu k c' c).l "held" ≠ 0 → ¬ pushing (upd s.cpu k c' c) → (upd s.cpu k c' c).l "held" ∉ L) ∧
    (∀ c, popping (upd s.cpu k c' c) → (upd s.cpu k c' c).l "f" ∉ L) := by
  refine ⟨fun f hf => by rw [hfo f hf]; exact hL.listed f hf, fun _ _ => hnf, fun c hc => ?_, fun c hc => ?_,
          fun c h1 h2 => ?_, fun c hc => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hkcl
    · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hk).1
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hkch
    · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hk).2
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at h1 h2 ⊢; exact hkheld h1 h2
    · simp only [upd_ne _ _ _ _ hck] at h1 h2 ⊢; exact hheadL c hck h1 h2
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢; exact hkpop hc
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.popped c hc

/-- pc 22: the freed frame's owner is cleared. -/
theorem Inv.clearOwner (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hhnz := hk.heldNZ (by omega)
  have hfh := hk.fHeld (by omega)
  have hfz : (s.cpu k).l "f" ≠ 0 := by rw [hfh]; exact hhnz
  have hfo : s.g "fowner" ((s.cpu k).l "f") = (s.cpu k).id + 1 := by rw [hfh]; exact hk.heldOK hhnz (by omega)
  have hfnl : (s.cpu k).l "f" ∉ L := by rw [hfh]; exact hL.heldNL k hhnz (by simp [pushing, hp])
  have hfnu := h.f_not_unborn hL k (Or.inl ⟨by omega, by omega⟩)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hG : ∀ w i, i ≠ (s.cpu k).l "f" → (s.g.set "fowner" ((s.cpu k).l "f") 0) w i = s.g w i :=
    fun w i hne => by simp only [Store.set_def]; rw [if_neg (fun e => hne e.2)]
  have hGc : ∀ i, (s.g.set "fowner" ((s.cpu k).l "f") 0) "current" i = s.g "current" i := fun i => by simp [Store.set_def]
  have hGh : (s.g.set "fowner" ((s.cpu k).l "f") 0) "fhead" 0 = s.g "fhead" 0 := by simp [Store.set_def]
  have hGn : (s.g.set "fowner" ((s.cpu k).l "f") 0) "nfree" 0 = s.g "nfree" 0 := by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "fowner" ((s.cpu k).l "f") 0) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact h.others_frame hL k hfz hhold (Or.inl hfo) hG hGc hGh hGn (fun c _ => by simp [Store.set_def] <;> omega) c hck
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hL.roles_held h k { pc := 22 + 1, id := (s.cpu k).id, l := (s.cpu k).l } (s.g.set "fowner" ((s.cpu k).l "f") 0) rfl hhold
      (fun x hx => hG _ _ (fun e => hfnl (e ▸ hx)))
      (fun c hck h1 h2 => hL.heldNL c h1 h2)
      (fun h1 _ => hL.heldNL k h1 (by simp [pushing, hp]))
      (fun hc => by simp [popping] at hc) (by simp [cntLow]) (by simp [cntHigh])
      (by rw [hGn]; exact hL.cnt_clean h k hhold (by simp [cntLow, hp]) (by simp [cntHigh, hp]))
    refine ⟨?_, hL.nodup, m1, m2, m3, m4, m5, m6, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fowner" ((s.cpu k).l "f") 0) "fhead" 0) L
      rw [hGh]
      exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hGx a]
    · have hne : f ≠ (s.cpu k).l "f" := fun e => by
        subst e; simp [Store.set_def] at hf
      have hf' : s.g "fowner" f ≠ 0 := by rw [← hG _ _ hne]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨hnl, c, ?_, ?_⟩
      · show (s.g.set "fowner" ((s.cpu k).l "f") 0) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hG _ _ hne]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢
          rcases how with e | ⟨hr, -⟩ | ⟨hr, -⟩
          · exfalso; rw [← e, ← hfh] at hne; exact hne rfl
          · omega
          · omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "fowner" ((s.cpu k).l "f") 0) "fowner" _ = 0
        rw [hG _ _ (hfnu c hc).symm]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fowner" ((s.cpu k).l "f") 0) "fowner" 0 = 0
      rw [hG _ _ (Ne.symm hfz)]; exact hL.dead0

/-- pc 24: the freed frame is linked to the old head. -/
theorem Inv.linkFree (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hhnz := hk.heldNZ (by omega)
  have hfh := hk.fHeld (by omega)
  have hfz : (s.cpu k).l "f" ≠ 0 := by rw [hfh]; exact hhnz
  have hcl := hk.cleared (by omega)
  have hfnl : (s.cpu k).l "f" ∉ L := by rw [hfh]; exact hL.heldNL k hhnz (by simp [pushing, hp])
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hG : ∀ w i, i ≠ (s.cpu k).l "f" → (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) w i = s.g w i :=
    fun w i hne => by simp only [Store.set_def]; rw [if_neg (fun e => hne e.2)]
  have hGc : ∀ i, (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "current" i = s.g "current" i := fun i => by simp [Store.set_def]
  have hGh : (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fhead" 0 = s.g "fhead" 0 := by simp [Store.set_def]
  have hGn : (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "nfree" 0 = s.g "nfree" 0 := by simp [Store.set_def]
  have hGo : ∀ i, (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fowner" i = s.g "fowner" i := fun i => by simp [Store.set_def]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact h.others_frame hL k hfz hhold (Or.inr ⟨hcl, hfnl⟩) hG hGc hGh hGn (fun c _ => by rw [hGo, hcl]; omega) c hck
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hL.roles_held h k { pc := 24 + 1, id := (s.cpu k).id, l := (s.cpu k).l } (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) rfl hhold
      (fun x hx => hGo x)
      (fun c hck h1 h2 => hL.heldNL c h1 h2)
      (fun h1 _ => hL.heldNL k h1 (by simp [pushing, hp]))
      (fun hc => by simp [popping] at hc) (by simp [cntLow]) (by simp [cntHigh])
      (by rw [hGn]; exact hL.cnt_clean h k hhold (by simp [cntLow, hp]) (by simp [cntHigh, hp]))
    refine ⟨?_, hL.nodup, m1, m2, m3, m4, m5, m6, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fhead" 0) L
      rw [hGh]
      exact hL.chain.congr_on fun a ha b => by
        simp only [Nxt]; rw [hG _ _ (fun e => hfnl (e ▸ ha))]
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hGo f]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨hnl, c, ?_, ?_⟩
      · show (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hGo f]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢; omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fowner" _ = 0
        rw [hGo]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fnext" ((s.cpu k).l "f") ((s.cpu k).l "h")) "fowner" 0 = 0
      rw [hGo]; exact hL.dead0

/-- pc 25: the freed frame becomes the head. -/
theorem Inv.push (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hhnz := hk.heldNZ (by omega)
  have hfh := hk.fHeld (by omega)
  have hfz : (s.cpu k).l "f" ≠ 0 := by rw [hfh]; exact hhnz
  have hcl := hk.cleared (by omega)
  have hhl := hk.hLoaded (by omega)
  have hlk := hk.linked hp
  have hfnl : (s.cpu k).l "f" ∉ L := by rw [hfh]; exact hL.heldNL k hhnz (by simp [pushing, hp])
  have hcnt := hL.cnt_clean h k hhold (by simp [cntLow, hp]) (by simp [cntHigh, hp])
  have hfnu := h.f_not_unborn hL k (Or.inl ⟨by omega, by omega⟩)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hGo : ∀ i, (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fowner" i = s.g "fowner" i := fun i => by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  have hGn : (s.g.set "fhead" 0 ((s.cpu k).l "f")) "nfree" 0 = s.g "nfree" 0 := by simp [Store.set_def]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨(s.cpu k).l "f" :: L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => absurd hc (h.not_holding hck hhold))
        (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => Or.inr (by simp [Store.set_def])) (fun hc => absurd hc (h.not_holding hck hhold))
  · have hpriv := fun c hck => h.frame_private hL k hfz hhold (Or.inr ⟨hcl, hfnl⟩) c hck
    refine ⟨?_, List.nodup_cons.2 ⟨hfnl, hL.nodup⟩, fun f hf => ?_, fun h1 _ => ?_, fun c hc => ?_, fun c hc => ?_,
            fun c h1 h2 => ?_, fun c hc => ?_, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fhead" 0 ((s.cpu k).l "f")) "fhead" 0) _
      simp only [Store.set_def, true_and, ite_true]
      refine .cons hfz ?_ (hL.chain.congr_on fun a _ b => by simp only [Nxt, hGx a])
      show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fnext" _ = s.g "fhead" 0
      rw [hGx, hlk, hhl]
    · show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fowner" f = 0
      rw [hGo]
      rcases List.mem_cons.1 hf with e | hf
      · rw [e]; exact hcl
      · exact hL.listed f hf
    · exfalso; have := h1 k; simp [upd_same, cntLow] at this
    · by_cases hck : c = k
      · show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "nfree" 0 + 1 = _
        rw [hGn, hcnt]; rfl
      · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hhold).1
    · by_cases hck : c = k
      · subst hck; simp [upd_same, cntHigh] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hhold).2
    · by_cases hck : c = k
      · subst hck; simp [upd_same, pushing] at h2
      · simp only [upd_ne _ _ _ _ hck] at h1 h2 ⊢
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact (hpriv c hck).1 h1 (by have hnh := h.not_holding hck hhold; unfold holdsL pushing at *; omega) e
        · exact hL.heldNL c h1 h2 hm
    · by_cases hck : c = k
      · subst hck; simp [upd_same, popping] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact (hpriv c hck).2.2 (Or.inr ⟨by unfold popping at hc; omega, by unfold popping at hc; omega⟩) e
        · exact hL.popped c hc hm
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hGo f]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      have hne : f ≠ (s.cpu k).l "f" := fun e => by rw [e] at hf'; exact hf' hcl
      refine ⟨fun hm => ?_, c, ?_, ?_⟩
      · rcases List.mem_cons.1 hm with e | hm
        · exact hne e
        · exact hnl hm
      · show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hGo f]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢; omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, fun hm => ?_, fun c₂ => ?_⟩
      · show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fowner" _ = 0
        rw [hGo]; exact h1
      · rcases List.mem_cons.1 hm with e | hm
        · exact hfnu c hc e.symm
        · exact h2 hm
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fhead" 0 ((s.cpu k).l "f")) "fowner" 0 = 0
      rw [hGo]; exact hL.dead0

/-- pc 27: the count catches up with the list. -/
theorem Inv.countUp (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hcl := hk.cLoaded27 hp
  have hnew : (s.cpu k).l "c" + 1 = L.length := by have := hL.cntL k (by simp [cntLow, hp]); omega
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hGo : ∀ i, (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fowner" i = s.g "fowner" i := fun i => by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  have hGh : (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fhead" 0 = s.g "fhead" 0 := by simp [Store.set_def]
  have hGN : (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "nfree" 0 = L.length := by simp [Store.set_def, hnew]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => absurd hc (h.not_holding hck hhold))
        (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => Or.inr (by simp [Store.set_def])) (fun hc => absurd hc (h.not_holding hck hhold))
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hL.roles_held h k { pc := 27 + 1, id := (s.cpu k).id, l := (s.cpu k).l } (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) rfl hhold
      (fun x hx => hGo x)
      (fun c hck h1 h2 => hL.heldNL c h1 h2)
      (fun h1 h2 => hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega)))
      (fun hc => hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega))
      (by simp [cntLow]) (by simp [cntHigh]) hGN
    refine ⟨?_, hL.nodup, m1, m2, m3, m4, m5, m6, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fhead" 0) L
      rw [hGh]
      exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hGx a]
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hGo f]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨hnl, c, ?_, ?_⟩
      · show (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hGo f]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢; omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fowner" _ = 0
        rw [hGo]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "nfree" 0 ((s.cpu k).l "c" + 1)) "fowner" 0 = 0
      rw [hGo]; exact hL.dead0

/-- pc 51: the count catches up with the list. -/
theorem Inv.countDown (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hcl := hk.cLoaded51 hp
  have hnew : (s.cpu k).l "c" - 1 = L.length := by have := hL.cntH k (by simp [cntHigh, hp]); omega
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hGo : ∀ i, (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fowner" i = s.g "fowner" i := fun i => by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  have hGh : (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fhead" 0 = s.g "fhead" 0 := by simp [Store.set_def]
  have hGN : (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "nfree" 0 = L.length := by simp [Store.set_def, hnew]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => absurd hc (h.not_holding hck hhold))
        (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => Or.inr (by simp [Store.set_def])) (fun hc => absurd hc (h.not_holding hck hhold))
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hL.roles_held h k { pc := 51 + 1, id := (s.cpu k).id, l := (s.cpu k).l } (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) rfl hhold
      (fun x hx => hGo x)
      (fun c hck h1 h2 => hL.heldNL c h1 h2)
      (fun h1 h2 => hL.heldNL k h1 (fun hp' => h2 (by simp only [pushing, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hp' ⊢; omega)))
      (fun hc => hL.popped k (by simp only [popping, hp, upd_apply, String.reduceEq, ite_true, ite_false] at hc ⊢; omega))
      (by simp [cntLow]) (by simp [cntHigh]) hGN
    refine ⟨?_, hL.nodup, m1, m2, m3, m4, m5, m6, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fhead" 0) L
      rw [hGh]
      exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hGx a]
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hGo f]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨hnl, c, ?_, ?_⟩
      · show (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hGo f]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢; omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fowner" _ = 0
        rw [hGo]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "nfree" 0 ((s.cpu k).l "c" - 1)) "fowner" 0 = 0
      rw [hGo]; exact hL.dead0

/-- pc 49: the head is taken off the list. -/
theorem Inv.pop (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hfz := hk.fNZ (by omega)
  have hhd := hk.fHead48 (by omega)
  have hnn := hk.nNext hp
  have hhz := hk.heldZero (by omega)
  have hcnt := hL.cnt_clean h k hhold (by simp [cntLow, hp]) (by simp [cntHigh, hp])
  have hch := hL.chain
  rw [hhd] at hch
  obtain ⟨n', L', hL', hr, hch'⟩ := hch.uncons hfz
  have hn' : n' = (s.cpu k).l "n" := by rw [hnn]; exact hr.symm
  subst hn'
  have hnd := hL.nodup
  rw [hL'] at hnd hcnt
  have hfnl' : (s.cpu k).l "f" ∉ L' := (List.nodup_cons.1 hnd).1
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hGo : ∀ i, (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fowner" i = s.g "fowner" i := fun i => by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  have hGn : (s.g.set "fhead" 0 ((s.cpu k).l "n")) "nfree" 0 = s.g "nfree" 0 := by simp [Store.set_def]
  have hsub : ∀ x, x ∈ L' → x ∈ L := fun x hx => by rw [hL']; exact List.mem_cons_of_mem _ hx
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L', ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hc => absurd hc (h.not_holding hck hhold))
        (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => Or.inr (by simp [Store.set_def])) (fun hc => absurd hc (h.not_holding hck hhold))
  · refine ⟨?_, (List.nodup_cons.1 hnd).2, fun f hf => ?_, fun _ h2 => ?_, fun c hc => ?_, fun c hc => ?_,
            fun c h1 h2 => ?_, fun c hc => ?_, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fhead" 0 ((s.cpu k).l "n")) "fhead" 0) L'
      simp only [Store.set_def, true_and, ite_true]
      exact hch'.congr_on fun a _ b => by simp only [Nxt, hGx a]
    · show (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fowner" f = 0
      rw [hGo]; exact hL.listed f (hsub f hf)
    · exfalso; have := h2 k; simp [upd_same, cntHigh] at this
    · by_cases hck : c = k
      · subst hck; simp [upd_same, cntLow] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hhold).1
    · by_cases hck : c = k
      · show (s.g.set "fhead" 0 ((s.cpu k).l "n")) "nfree" 0 = L'.length + 1
        rw [hGn, hcnt]; rfl
      · simp only [upd_ne _ _ _ _ hck] at hc; exact absurd hc (h.no_window hck hhold).2
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at h1; simp [hhz] at h1
      · simp only [upd_ne _ _ _ _ hck] at h1 h2 ⊢; exact fun hm => hL.heldNL c h1 h2 (hsub _ hm)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hfnl'
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact fun hm => hL.popped c hc (hsub _ hm)
    · have hf' : s.g "fowner" f ≠ 0 := by rw [← hGo f]; exact hf
      obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf'
      refine ⟨fun hm => hnl (hsub _ hm), c, ?_, ?_⟩
      · show (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fowner" f = (upd s.cpu k _ c).id + 1
        rw [hGo f]
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact htag
        · simp only [upd_ne _ _ _ _ hck]; exact htag
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]
          simp only [ownsF, hp, upd_apply] at how ⊢
          rcases how with e | ⟨hr, -⟩ | ⟨hr, -⟩
          · exfalso; rw [hhz] at e; subst e; rw [hL.dead0] at hf'; exact hf' rfl
          · omega
          · omega
        · simp only [upd_ne _ _ _ _ hck]; exact how
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, fun hm => h2 (hsub _ hm), fun c₂ => ?_⟩
      · show (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fowner" _ = 0
        rw [hGo]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fhead" 0 ((s.cpu k).l "n")) "fowner" 0 = 0
      rw [hGo]; exact hL.dead0

/-- pc 52: the taken frame is marked as the caller's. -/
theorem Inv.mark (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  obtain ⟨L, hL⟩ := h.lists
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hfz := hk.fNZ (by omega)
  have hun := hk.unownedF (by omega)
  have how := hk.ownerArg (by omega)
  have hhz := hk.heldZero (by omega)
  have hfnl : (s.cpu k).l "f" ∉ L := hL.popped k ⟨by omega, by omega, hfz⟩
  have hfnu := h.f_not_unborn hL k (Or.inr ⟨⟨by omega, by omega⟩, hfz⟩)
  step_simp hp progA_eq with [headRef, nfreeRef, fnextOf, fownerOf, curOf, ownerOf, stateOf]
  have hG : ∀ w i, i ≠ (s.cpu k).l "f" → (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) w i = s.g w i :=
    fun w i hne => by simp only [Store.set_def]; rw [if_neg (fun e => hne e.2)]
  have hGc : ∀ i, (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "current" i = s.g "current" i := fun i => by simp [Store.set_def]
  have hGh : (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fhead" 0 = s.g "fhead" 0 := by simp [Store.set_def]
  have hGn : (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "nfree" 0 = s.g "nfree" 0 := by simp [Store.set_def]
  have hGx : ∀ a, (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fnext" a = s.g "fnext" a := fun a => by simp [Store.set_def]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ⟨L, ?_⟩⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; fr_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact h.others_frame hL k hfz hhold (Or.inr ⟨hun, hfnl⟩) hG hGc hGh hGn
        (fun c hck => by simp [Store.set_def, how]; have := h.id_ne hck; omega) c hck
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hL.roles_held h k { pc := 52 + 1, id := (s.cpu k).id, l := (s.cpu k).l } (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) rfl hhold
      (fun x hx => hG _ _ (fun e => hfnl (e ▸ hx)))
      (fun c hck h1 h2 => hL.heldNL c h1 h2)
      (fun h1 _ => absurd hhz h1)
      (fun _ => hfnl)
      (by simp [cntLow]) (by simp [cntHigh])
      (by rw [hGn]; exact hL.cnt_clean h k hhold (by simp [cntLow, hp]) (by simp [cntHigh, hp]))
    refine ⟨?_, hL.nodup, m1, m2, m3, m4, m5, m6, fun f hf => ?_, fun c hc => ?_, ?_⟩
    · show Chain (Nxt _) ((s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fhead" 0) L
      rw [hGh]
      exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hGx a]
    · by_cases hfk : f = (s.cpu k).l "f"
      · subst hfk
        refine ⟨hfnl, k, ?_, ?_⟩
        · simp [Store.set_def, how]
        · simp only [upd_same]; exact Or.inr (Or.inl ⟨⟨by simp, by simp⟩, rfl⟩)
      · have hf' : s.g "fowner" f ≠ 0 := by rw [← hG _ _ hfk]; exact hf
        obtain ⟨hnl, c, htag, how'⟩ := hL.owned f hf'
        refine ⟨hnl, c, ?_, ?_⟩
        · show (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fowner" f = (upd s.cpu k _ c).id + 1
          rw [hG _ _ hfk]
          by_cases hck : c = k
          · subst hck; simp only [upd_same]; exact htag
          · simp only [upd_ne _ _ _ _ hck]; exact htag
        · by_cases hck : c = k
          · subst hck; simp only [upd_same]
            simp only [ownsF, hp, upd_apply] at how' ⊢
            rcases how' with e | ⟨hr, -⟩ | ⟨hr, -⟩
            · exfalso; rw [hhz] at e; subst e; rw [hL.dead0] at hf'; exact hf' rfl
            · omega
            · omega
          · simp only [upd_ne _ _ _ _ hck]; exact how'
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc <;> omega
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hL.unborn c hc
      refine ⟨?_, h2, fun c₂ => ?_⟩
      · show (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fowner" _ = 0
        rw [hG _ _ (hfnu c hc).symm]; exact h1
      · by_cases hck2 : c₂ = k
        · subst hck2; simp only [upd_same]
          have := h3 c₂
          simp only [touches, hp] at this ⊢; omega
        · simp only [upd_ne _ _ _ _ hck2]; exact h3 c₂
    · show (s.g.set "fowner" ((s.cpu k).l "f") ((s.cpu k).l "owner")) "fowner" 0 = 0
      rw [hG _ _ (Ne.symm hfz)]; exact hL.dead0

/-! ## The step theorem -/

set_option maxHeartbeats 4000000 in
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h57 : 57 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 57 with hp
  · exact Inv.cur0 k v h hp   -- pc 0
  · fr_local hp   -- pc 1
  · exact Inv.born2 k v h hp   -- pc 2
  · exact Inv.born3 k v h hp   -- pc 3
  · fr_local hp   -- pc 4
  · fr_local hp   -- pc 5
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 6
    · fr_branch hp hc
    · fr_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 7
    · fr_branch hp hc
    · fr_branch hp hc
  · fr_local hp   -- pc 8
  · fr_local hp   -- pc 9
  · fr_local hp   -- pc 10
  · fr_local hp   -- pc 11
  · fr_local hp   -- pc 12
  · exact Inv.casFree k v h hp   -- pc 13
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 14
    · fr_branch hp hc
    · fr_branch hp hc
  · fr_local hp   -- pc 15
  · exact absurd hp hk.dead.1   -- pc 16
  · fr_local hp   -- pc 17
  · fr_local hp   -- pc 18
  · by_cases hc : (s.cpu k).l "o" = 0   -- pc 19
    · fr_branch hp hc
    · fr_branch hp hc
  · exact absurd hp hk.dead.2.1   -- pc 20
  · exact absurd hp hk.dead.2.2.1   -- pc 21
  · exact Inv.clearOwner k v h hp   -- pc 22
  · fr_local hp   -- pc 23
  · exact Inv.linkFree k v h hp   -- pc 24
  · exact Inv.push k v h hp   -- pc 25
  · fr_local hp   -- pc 26
  · exact Inv.countUp k v h hp   -- pc 27
  · exact Inv.releaseFree k v h hp   -- pc 28
  · exact Inv.unhold k v h hp   -- pc 29
  · fr_local hp   -- pc 30
  · fr_local hp   -- pc 31
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 32
    · fr_branch hp hc
    · fr_branch hp hc
  · fr_local hp   -- pc 33
  · fr_local hp   -- pc 34
  · fr_local hp   -- pc 35
  · fr_local hp   -- pc 36
  · fr_local hp   -- pc 37
  · exact Inv.casAlloc k v h hp   -- pc 38
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 39
    · fr_branch hp hc
    · fr_branch hp hc
  · fr_local hp   -- pc 40
  · exact absurd hp hk.dead.2.2.2.1   -- pc 41
  · fr_local hp   -- pc 42
  · exact Inv.loadHead k v h hp   -- pc 43
  · exact Inv.testHead k v h hp   -- pc 44
  · exact Inv.releaseNone k v h hp   -- pc 45
  · fr_local hp   -- pc 46
  · exact absurd hp hk.dead.2.2.2.2   -- pc 47
  · fr_local hp   -- pc 48
  · exact Inv.pop k v h hp   -- pc 49
  · fr_local hp   -- pc 50
  · exact Inv.countDown k v h hp   -- pc 51
  · exact Inv.mark k v h hp   -- pc 52
  · exact Inv.releaseAlloc k v h hp   -- pc 53
  · exact Inv.hold k v h hp   -- pc 54
  · fr_local hp   -- pc 55
  · fr_local hp   -- pc 56
  · omega


theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems, read off the concrete program -/

/-- The pc map of the whole concrete program: the client's own
instructions shift by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_spec.lean). Concrete 10..47 and 96..133 are
`acquire`, 58..89, 136..167 and 175..206 are `release`. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ acquireMap.map (· + 10) ++ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27] ++
  releaseMap.map (· + 28) ++ [29, 30, 31, 32, 33, 34] ++ acquireMap.map (· + 35) ++ [43, 44] ++
  releaseMap.map (· + 45) ++ [46, 47, 48, 49, 50, 51, 52] ++ releaseMap.map (· + 53) ++ [54, 55, 56]

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "fhead" || w == "fnext" || w == "fowner" || w == "nfree"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "f" || x == "n" || x == "h" ||
                      x == "c" || x == "o" || x == "owner" || x == "op" || x == "held"
    φ := fun p => phiTable.getD p 57 }

theorem respects_ok : respects rmap progA = true := by decide
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by decide

/-- A concrete CPU's roles, read through the pc map. -/
abbrev absCpu (c : Cpu) : Cpu := rmap.abs c

theorem ownsF_proj (c : Cpu) (f : Nat) : ownsF (rmap.proj c) f ↔ ownsF c f := by
  simp [ownsF, RMap.proj, RMap.locals, rmap]
theorem cntLow_proj (c : Cpu) : cntLow (rmap.proj c) ↔ cntLow c := by simp [cntLow, RMap.proj]
theorem cntHigh_proj (c : Cpu) : cntHigh (rmap.proj c) ↔ cntHigh c := by simp [cntHigh, RMap.proj]

/-- The frame allocator, as the C has it (the adaptive lock's real
bodies inlined): the free list is a `fnext` chain from the head
without repeats, whose members have owner 0; a frame with a nonzero
owner is off the list and the owner names exactly the CPU that holds
it, in `held`, between its allocation's owner store and return, or at
its birth; and the count is the list's length when no CPU is between
a head store and the count store after it. -/
theorem frames {s : Sys n} (h : Reach progC (init n) s) :
    ∃ L : List Nat,
      Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧
      (∀ f ∈ L, s.g "fowner" f = 0) ∧
      (∀ f, s.g "fowner" f ≠ 0 → f ∉ L ∧ ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpu (s.cpu c)) f) ∧
      ((∀ c, ¬ cntLow (absCpu (s.cpu c))) → (∀ c, ¬ cntHigh (absCpu (s.cpu c))) → s.g "nfree" 0 = L.length) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hi := inv_reach hr
  obtain ⟨L, hL⟩ := hi.lists
  have hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i := fun w i hk => refines_word rmap he hk i
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c => congrArg (fun t => t.cpu c) he
  have hid : ∀ c, (s.cpu c).id = (s'.cpu c).id := fun c => by
    have := congrArg Cpu.id (hcpu c); simpa [RMap.abs, RMap.proj] using this
  refine ⟨L, ?_, hL.nodup, fun f hf => ?_, fun f hf => ?_, fun h1 h2 => ?_⟩
  · rw [hw "fhead" 0 (by decide)]
    exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hw "fnext" a (by decide)]
  · rw [hw "fowner" f (by decide)]; exact hL.listed f hf
  · rw [hw "fowner" f (by decide)] at hf ⊢
    obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf
    refine ⟨hnl, c, by rw [htag, hid c], ?_⟩
    show ownsF (rmap.abs (s.cpu c)) f
    rw [hcpu c, ownsF_proj]; exact how
  · rw [hw "nfree" 0 (by decide)]
    refine hL.cnt (fun c hc => h1 c ?_) (fun c hc => h2 c ?_)
    · show cntLow (rmap.abs (s.cpu c)); rw [hcpu c, cntLow_proj]; exact hc
    · show cntHigh (rmap.abs (s.cpu c)); rw [hcpu c, cntHigh_proj]; exact hc

/-- One owner per frame: a frame with a nonzero owner is on no free
list and its owner names exactly one CPU, which holds it. -/
theorem one_owner {s : Sys n} (h : Reach progC (init n) s) (f : Nat) (hf : s.g "fowner" f ≠ 0) :
    ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpu (s.cpu c)) f ∧
      ∀ c' : Fin n, s.g "fowner" f = (s.cpu c').id + 1 → c' = c := by
  obtain ⟨L, -, -, -, howned, -⟩ := frames h
  obtain ⟨-, c, htag, how⟩ := howned f hf
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hi := inv_reach hr
  have hid : ∀ c, (s.cpu c).id = c.val := fun c => by
    have := congrArg (fun t => (t.cpu c).id) he; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj] at this
    rw [this]; exact hi.ids c
  exact ⟨c, htag, how, fun c' h' => by rw [htag, hid, hid] at h'; exact Fin.ext (by omega)⟩

/-- Freed once: the free list has no repeats and its members have
owner 0, so a frame on it is not freed again until allocated. -/
theorem freed_once {s : Sys n} (h : Reach progC (init n) s) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧ ∀ f ∈ L, s.g "fowner" f = 0 := by
  obtain ⟨L, hc, hnd, hl, -, -⟩ := frames h
  exact ⟨L, hc, hnd, hl⟩

/-- info: 'MemoryManagement.Frame.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames

/-- info: 'MemoryManagement.Frame.one_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_owner

/-- info: 'MemoryManagement.Frame.freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_once

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => if g = "fhead" then "frame_head" else if g = "nfree" then "frame_nfree" else g
  indexed := fun g i =>
    if g = "fnext" then s!"{i}->fnext"
    else if g = "fowner" then s!"{i}->owner"
    else s!"{g}[{i}]"   -- the lock's words live in the call bodies, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "f" ∨ x = "n" ∨ x = "h" then "struct frame *"
                        else if x = "l" then "struct adaptive *" else "uint64_t"
  wordType  := fun x => if x = "fnext" ∨ x = "fhead" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "fnext" ∨ x = "fowner" then "struct frame *" else "uint64_t"

def allocFn : Fn :=
  { name := "frame_alloc", params := "uint64_t owner", paramNames := ["owner"],
    body := alloc acquire release, retType := "struct frame *", retVal := some (.var "f") }
def freeFn : Fn :=
  { name := "frame_free", params := "struct frame *f", paramNames := ["f"], body := free acquire release }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/page_alloc/frame.lean by `lake build frame_gen`.
 * Do not edit. The Lean file holds the free list's protocol, the
 * proofs that a frame has one owner and is freed once, and the
 * printer that produced this text. The lock is the adaptive lock
 * through its specification (concurrency/adaptive_spec.lean). The
 * table, the lock and the counters are frame_table.c; the boot
 * allocator populates the list (memory_management/boot_alloc.c).
 */
#include <stdint.h>
#include \"memory_management/page_alloc/frame.h\"
#include \"memory_management/page_alloc/frame_prims.h\"
#include \"concurrency/adaptive.h\"
"

end MemoryManagement.Frame
