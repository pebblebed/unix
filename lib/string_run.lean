-- Copyright 2026 Pebblebed Management Company, LLC.
import lib.string

/-!
# lib/string_run.lean

The theorems of lib/string.lean's five routines, each of one CPU
running the routine alone from its first instruction to its last
(`run`: the instructions of model/Sem.lean one after another, with
the addresses of the bytes loaded and stored kept as two traces), as
files/path_run.lean has them for the path's readers. A routine runs
on memory its caller owns for the call (string.lean's header), so
alone is how it runs.

For each routine: it ends, in a number of instructions linear in its
length; the memory it leaves is the one its specification names
(every byte outside the range written as it was); every byte it
stored is in the range named; every byte it loaded is in the ranges
named, and, for the comparisons and strlen, no further than the first
byte that decides the answer; the answer is the specification's of
the bytes; and no local but its own is changed (`dst`, which memcpy
and memset return, among those kept).

* `memcpy_run`: `n` bytes of `src` at `dst`, forward, given `dst ≤
  src ∨ src + n ≤ dst` (C's contract asks for no overlap at all).
* `memset_run`: `n` bytes of `c % 256` at `dst`.
* `memcmp_run`: `mcmp`, the first differing pair's sign.
* `strlen_run`: `k`, of a string whose first NUL is its `k`-th byte.
* `strncmp_run`: `scmp`, `mcmp` stopped also at a common NUL.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Lib.Str
open Model

/-! ## One CPU, alone -/

/-- Memory, the CPU, and the byte addresses loaded and stored so far. -/
abbrev St := Store × Cpu × List Nat × List Nat

/-- The byte address an instruction loads, if it loads one. -/
def rd (c : Cpu) : Instr → List Nat
  | .load _ r => if r.name = "mbyte" then [r.eval c] else []
  | _ => []

/-- The byte address an instruction stores, if it stores one. -/
def wr (c : Cpu) : Instr → List Nat
  | .store r _ => if r.name = "mbyte" then [r.eval c] else []
  | _ => []

def step1 (P : List Instr) (s : St) : St :=
  match P[s.2.1.pc]? with
  | some ins => ((execInstr s.1 s.2.1 0 ins).1, (execInstr s.1 s.2.1 0 ins).2,
                 s.2.2.1 ++ rd s.2.1 ins, s.2.2.2 ++ wr s.2.1 ins)
  | none => s

/-- `n` instructions, or as many as there are before the end. -/
def run (P : List Instr) : Nat → St → St
  | 0, s => s
  | n + 1, s => run P n (step1 P s)

theorem run_add (P : List Instr) : ∀ (a b : Nat) (s : St), run P (a + b) s = run P b (run P a s)
  | 0, b, s => by simp [run]
  | a + 1, b, s => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]; simp only [run]; exact run_add P a b _

theorem step1_end {P : List Instr} {s : St} (h : P[s.2.1.pc]? = none) : step1 P s = s := by
  simp [step1, h]

theorem run_end {P : List Instr} {s : St} (h : P[s.2.1.pc]? = none) : ∀ n, run P n s = s
  | 0 => rfl
  | n + 1 => by simp only [run, step1_end h]; exact run_end h n

theorem run_trans {P : List Instr} {a b : Nat} {s s' s'' : St} (h1 : run P a s = s')
    (h2 : run P b s' = s'') : run P (a + b) s = s'' := by rw [run_add, h1, h2]

/-- A run that reached the end in `a` instructions, read at any more. -/
theorem run_done {P : List Instr} {a n : Nat} {s s' : St} (h : run P a s = s')
    (he : P[s'.2.1.pc]? = none) (hn : a ≤ n) : run P n s = s' := by
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [run_add, h, run_end he]

/-- The instruction assigns no local outside `S`. -/
def writesIn (S : List String) : Instr → Bool
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => S.contains x
  | _ => true

theorem step1_frame {P : List Instr} {S : List String} (hP : P.all (writesIn S) = true) (s : St) :
    (step1 P s).2.1.id = s.2.1.id ∧ ∀ x, x ∉ S → (step1 P s).2.1.l x = s.2.1.l x := by
  unfold step1
  cases h : P[s.2.1.pc]? with
  | none => exact ⟨rfl, fun _ _ => rfl⟩
  | some ins =>
    have hw : writesIn S ins = true := List.all_eq_true.1 hP ins (List.mem_of_getElem? h)
    refine ⟨by cases ins <;> rfl, fun x hx => ?_⟩
    cases ins <;> simp only [execInstr] <;> (try rfl) <;>
      (simp only [writesIn, List.contains_iff_mem] at hw
       exact upd_ne _ _ _ _ (fun e => hx (e ▸ hw)))

/-- A run changes no local its program does not assign. -/
theorem run_frame {P : List Instr} {S : List String} (hP : P.all (writesIn S) = true) :
    ∀ (n : Nat) (s : St), (run P n s).2.1.id = s.2.1.id ∧
      ∀ x, x ∉ S → (run P n s).2.1.l x = s.2.1.l x
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | n + 1, s => by
    have a := run_frame hP n (step1 P s)
    have b := step1_frame hP s
    exact ⟨a.1.trans b.1, fun x hx => (a.2 x hx).trans (b.2 x hx)⟩

/-- Run a stretch of a routine by computation. -/
macro "runs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [run, step1, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, byteAt, upd_apply,
      rd, wr, Store.set_def, NEG1, $ls,*])

/-! ## The programs -/

def memcpyP : List Instr := compile memcpyS 0
def memcpyL : List Instr :=
    [
      .assign "d" (.var "dst"),   -- 0
      .assign "sp" (.var "src"),   -- 1
      .br (.ne (.var "n") (.lit 0)) 9,   -- 2
      .load "mb" (Ref.at "mbyte" (.var "sp")),   -- 3
      .store (Ref.at "mbyte" (.var "d")) (.var "mb"),   -- 4
      .assign "d" (.add (.var "d") (.lit 1)),   -- 5
      .assign "sp" (.add (.var "sp") (.lit 1)),   -- 6
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 7
      .jmp 2   -- 8
    ]
theorem memcpyP_eq : memcpyP = memcpyL := by decide

def memsetP : List Instr := compile memsetS 0
def memsetL : List Instr :=
    [
      .assign "d" (.var "dst"),   -- 0
      .br (.ne (.var "n") (.lit 0)) 6,   -- 1
      .store (Ref.at "mbyte" (.var "d")) (.mod (.var "c") (.lit 256)),   -- 2
      .assign "d" (.add (.var "d") (.lit 1)),   -- 3
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 4
      .jmp 1   -- 5
    ]
theorem memsetP_eq : memsetP = memsetL := by decide

def memcmpP : List Instr := compile memcmpS 0
def memcmpL : List Instr :=
    [
      .assign "x" (.var "a"),   -- 0
      .assign "y" (.var "b"),   -- 1
      .assign "r" (.lit 0),   -- 2
      .br (.ne (.var "n") (.lit 0)) 17,   -- 3
      .load "xb" (Ref.at "mbyte" (.var "x")),   -- 4
      .load "yb" (Ref.at "mbyte" (.var "y")),   -- 5
      .br (.ne (.var "xb") (.var "yb")) 13,   -- 6
      .br (.lt (.var "xb") (.var "yb")) 10,   -- 7
      .assign "r" (.sym "-1" 4294967295),   -- 8
      .jmp 11,   -- 9
      .assign "r" (.lit 1),   -- 10
      .jmp 17,   -- 11
      .jmp 13,   -- 12
      .assign "x" (.add (.var "x") (.lit 1)),   -- 13
      .assign "y" (.add (.var "y") (.lit 1)),   -- 14
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 15
      .jmp 3   -- 16
    ]
theorem memcmpP_eq : memcmpP = memcmpL := by decide

def strlenP : List Instr := compile strlenS 0
def strlenL : List Instr :=
    [
      .assign "p" (.var "str"),   -- 0
      .load "pb" (Ref.at "mbyte" (.var "p")),   -- 1
      .br (.ne (.var "pb") (.lit 0)) 6,   -- 2
      .assign "p" (.add (.var "p") (.lit 1)),   -- 3
      .load "pb" (Ref.at "mbyte" (.var "p")),   -- 4
      .jmp 2,   -- 5
      .assign "n" (.sub (.var "p") (.var "str"))   -- 6
    ]
theorem strlenP_eq : strlenP = strlenL := by decide

def strncmpP : List Instr := compile strncmpS 0
def strncmpL : List Instr :=
    [
      .assign "sx" (.var "a"),   -- 0
      .assign "sy" (.var "b"),   -- 1
      .assign "r" (.lit 0),   -- 2
      .br (.ne (.var "n") (.lit 0)) 20,   -- 3
      .load "xb" (Ref.at "mbyte" (.var "sx")),   -- 4
      .load "yb" (Ref.at "mbyte" (.var "sy")),   -- 5
      .br (.ne (.var "xb") (.var "yb")) 13,   -- 6
      .br (.lt (.var "xb") (.var "yb")) 10,   -- 7
      .assign "r" (.sym "-1" 4294967295),   -- 8
      .jmp 11,   -- 9
      .assign "r" (.lit 1),   -- 10
      .jmp 20,   -- 11
      .jmp 13,   -- 12
      .br (.eq (.var "xb") (.lit 0)) 16,   -- 13
      .jmp 20,   -- 14
      .jmp 16,   -- 15
      .assign "sx" (.add (.var "sx") (.lit 1)),   -- 16
      .assign "sy" (.add (.var "sy") (.lit 1)),   -- 17
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 18
      .jmp 3   -- 19
    ]
theorem strncmpP_eq : strncmpP = strncmpL := by decide

/-! ## memcpy -/

/-- What the copy loop leaves: `k` bytes, each stored from where the
source cursor is when it is copied. -/
def cpy (g : Store) (d s : Nat) : Nat → Store
  | 0 => g
  | k + 1 => cpy (g.set "mbyte" d (g "mbyte" s)) (d + 1) (s + 1) k

/-- With the destination not ahead of the source inside it, the copy
is the source's bytes as they were, and nothing else changes. -/
theorem cpy_get : ∀ (k : Nat) (g : Store) (d s : Nat), (d ≤ s ∨ s + k ≤ d) → ∀ w a,
    cpy g d s k w a = if w = "mbyte" ∧ d ≤ a ∧ a < d + k then g "mbyte" (s + (a - d)) else g w a
  | 0, g, d, s, _, w, a => by simp [cpy]; intro _ h1 h2; omega
  | k + 1, g, d, s, hov, w, a => by
    simp only [cpy]
    rw [cpy_get k _ (d + 1) (s + 1) (by omega) w a]
    by_cases hw : w = "mbyte"
    · subst hw
      by_cases ha : d + 1 ≤ a ∧ a < d + 1 + k
      · have hne : s + 1 + (a - (d + 1)) ≠ d := by omega
        have he : s + 1 + (a - (d + 1)) = s + (a - d) := by omega
        simp [Store.set_def, ha, hne, he, show s + (a - d) ≠ d by omega, show d ≤ a by omega,
          show a < d + (k + 1) by omega]
      · by_cases had : a = d
        · subst had; simp [Store.set_def, show ¬ (a + 1 ≤ a) by omega]
        · have : ¬ (d ≤ a ∧ a < d + (k + 1)) := by omega
          simp [Store.set_def, ha, had, this]
    · simp [Store.set_def, hw]

theorem memcpy_loop : ∀ (k : Nat) (g : Store) (c : Cpu) (tr tw : List Nat), c.pc = 2 → c.l "n" = k →
    ∃ c' tr' tw', run memcpyL (7 * k + 1) (g, c, tr, tw) = (cpy g (c.l "d") (c.l "sp") k, c', tr', tw') ∧
      c'.pc = 9 ∧
      (∀ b, b ∈ tr' → b ∈ tr ∨ (c.l "sp" ≤ b ∧ b < c.l "sp" + k)) ∧
      (∀ b, b ∈ tw' → b ∈ tw ∨ (c.l "d" ≤ b ∧ b < c.l "d" + k))
  | 0, g, c, tr, tw, hpc, hn => by
    refine ⟨{ c with pc := 9 }, tr, tw, ?_, rfl, fun b hb => Or.inl hb, fun b hb => Or.inl hb⟩
    runs [memcpyL, hpc, hn, cpy]
  | k + 1, g, c, tr, tw, hpc, hn => by
    let g1 : Store := g.set "mbyte" (c.l "d") (g "mbyte" (c.l "sp"))
    let c1 : Cpu := { pc := 2, id := c.id,
                      l := upd (upd (upd (upd c.l "mb" (g "mbyte" (c.l "sp"))) "d" (c.l "d" + 1))
                             "sp" (c.l "sp" + 1)) "n" k }
    have e7 : run memcpyL 7 (g, c, tr, tw) = (g1, c1, tr ++ [c.l "sp"], tw ++ [c.l "d"]) := by
      runs [memcpyL, hpc, hn, g1, c1]
    obtain ⟨c', tr', tw', hr, hpc', htr, htw⟩ :=
      memcpy_loop k g1 c1 (tr ++ [c.l "sp"]) (tw ++ [c.l "d"]) rfl (by simp [c1, upd_apply])
    have hd : c1.l "d" = c.l "d" + 1 := by simp [c1, upd_apply]
    have hs : c1.l "sp" = c.l "sp" + 1 := by simp [c1, upd_apply]
    simp only [hd, hs] at hr htr htw
    refine ⟨c', tr', tw', ?_, hpc', fun b hb => ?_, fun b hb => ?_⟩
    · have : 7 * (k + 1) + 1 = 7 + (7 * k + 1) := by omega
      rw [this]; exact run_trans e7 hr
    · rcases htr b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · rcases htw b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by omega)
      · exact Or.inr (by omega)

theorem memcpy_writes : memcpyL.all (writesIn ["d", "sp", "mb", "n"]) = true := by decide

/-- `memcpy(dst, src, n)` alone on a CPU: the `n` bytes at `dst` are
the source's, every other word is as it was, every byte stored is in
`[dst, dst + n)`, every byte loaded in `[src, src + n)`, and `dst`,
the value returned, is kept. -/
theorem memcpy_run (g : Store) (c : Cpu) (hpc : c.pc = 0)
    (hov : c.l "dst" ≤ c.l "src" ∨ c.l "src" + c.l "n" ≤ c.l "dst") :
    ∃ g' c' tr tw, run memcpyP (7 * c.l "n" + 3) (g, c, [], []) = (g', c', tr, tw) ∧
      c'.pc = 9 ∧ c'.id = c.id ∧
      (∀ w a, g' w a = if w = "mbyte" ∧ c.l "dst" ≤ a ∧ a < c.l "dst" + c.l "n"
                         then g "mbyte" (c.l "src" + (a - c.l "dst")) else g w a) ∧
      (∀ b, b ∈ tw → c.l "dst" ≤ b ∧ b < c.l "dst" + c.l "n") ∧
      (∀ b, b ∈ tr → c.l "src" ≤ b ∧ b < c.l "src" + c.l "n") ∧
      (∀ x, x ∉ ["d", "sp", "mb", "n"] → c'.l x = c.l x) := by
  let c2 : Cpu := { pc := 2, id := c.id, l := upd (upd c.l "d" (c.l "dst")) "sp" (c.l "src") }
  have e2 : run memcpyL 2 (g, c, [], []) = (g, c2, [], []) := by runs [memcpyL, hpc, c2]
  obtain ⟨c', tr, tw, hr, hpc', htr, htw⟩ :=
    memcpy_loop (c.l "n") g c2 [] [] rfl (by simp [c2, upd_apply])
  have hd : c2.l "d" = c.l "dst" := by simp [c2, upd_apply]
  have hs : c2.l "sp" = c.l "src" := by simp [c2, upd_apply]
  simp only [hd, hs] at hr htr htw
  have hrun : run memcpyP (7 * c.l "n" + 3) (g, c, [], []) =
      (cpy g (c.l "dst") (c.l "src") (c.l "n"), c', tr, tw) := by
    rw [memcpyP_eq, show 7 * c.l "n" + 3 = 2 + (7 * c.l "n" + 1) by omega]; exact run_trans e2 hr
  have hfr := run_frame memcpy_writes (7 * c.l "n" + 3) (g, c, [], [])
  rw [← memcpyP_eq, hrun] at hfr
  refine ⟨_, c', tr, tw, hrun, hpc', hfr.1, fun w a => cpy_get _ _ _ _ hov w a, fun b hb => ?_,
    fun b hb => ?_, hfr.2⟩
  · rcases htw b hb with h | h
    · simp at h
    · exact h
  · rcases htr b hb with h | h
    · simp at h
    · exact h

/-! ## memset -/

/-- What the fill loop leaves: `k` bytes of `v` from `d`. -/
def fill (g : Store) (d v : Nat) : Nat → Store
  | 0 => g
  | k + 1 => fill (g.set "mbyte" d v) (d + 1) v k

theorem fill_get : ∀ (k : Nat) (g : Store) (d v : Nat) (w : String) (a : Nat),
    fill g d v k w a = if w = "mbyte" ∧ d ≤ a ∧ a < d + k then v else g w a
  | 0, g, d, v, w, a => by simp [fill]; intro _ h1 h2; omega
  | k + 1, g, d, v, w, a => by
    simp only [fill]
    rw [fill_get k _ (d + 1) v w a]
    by_cases hw : w = "mbyte"
    · subst hw
      by_cases ha : d + 1 ≤ a ∧ a < d + 1 + k
      · simp [Store.set_def, ha, show d ≤ a by omega, show a < d + (k + 1) by omega]
      · by_cases had : a = d
        · subst had; simp [Store.set_def, show ¬ (a + 1 ≤ a) by omega]
        · have : ¬ (d ≤ a ∧ a < d + (k + 1)) := by omega
          simp [Store.set_def, ha, had, this]
    · simp [Store.set_def, hw]

theorem memset_loop : ∀ (k : Nat) (g : Store) (c : Cpu) (tw : List Nat), c.pc = 1 → c.l "n" = k →
    ∃ c' tw', run memsetL (5 * k + 1) (g, c, [], tw) = (fill g (c.l "d") (c.l "c" % 256) k, c', [], tw') ∧
      c'.pc = 6 ∧ (∀ b, b ∈ tw' → b ∈ tw ∨ (c.l "d" ≤ b ∧ b < c.l "d" + k))
  | 0, g, c, tw, hpc, hn => by
    refine ⟨{ c with pc := 6 }, tw, ?_, rfl, fun b hb => Or.inl hb⟩
    runs [memsetL, hpc, hn, fill]
  | k + 1, g, c, tw, hpc, hn => by
    let g1 : Store := g.set "mbyte" (c.l "d") (c.l "c" % 256)
    let c1 : Cpu := { pc := 1, id := c.id, l := upd (upd c.l "d" (c.l "d" + 1)) "n" k }
    have e5 : run memsetL 5 (g, c, [], tw) = (g1, c1, [], tw ++ [c.l "d"]) := by
      runs [memsetL, hpc, hn, g1, c1]
    obtain ⟨c', tw', hr, hpc', htw⟩ := memset_loop k g1 c1 (tw ++ [c.l "d"]) rfl (by simp [c1, upd_apply])
    have hd : c1.l "d" = c.l "d" + 1 := by simp [c1, upd_apply]
    have hc : c1.l "c" = c.l "c" := by simp [c1, upd_apply]
    simp only [hd, hc] at hr htw
    refine ⟨c', tw', ?_, hpc', fun b hb => ?_⟩
    · have : 5 * (k + 1) + 1 = 5 + (5 * k + 1) := by omega
      rw [this]; exact run_trans e5 hr
    · rcases htw b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by omega)
      · exact Or.inr (by omega)

theorem memset_writes : memsetL.all (writesIn ["d", "n"]) = true := by decide

/-- `memset(dst, c, n)` alone on a CPU: the `n` bytes at `dst` are
`c % 256`, every other word is as it was, every byte stored is in
`[dst, dst + n)`, nothing is loaded, and `dst` is kept. -/
theorem memset_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    ∃ g' c' tw, run memsetP (5 * c.l "n" + 2) (g, c, [], []) = (g', c', [], tw) ∧
      c'.pc = 6 ∧ c'.id = c.id ∧
      (∀ w a, g' w a = if w = "mbyte" ∧ c.l "dst" ≤ a ∧ a < c.l "dst" + c.l "n"
                         then c.l "c" % 256 else g w a) ∧
      (∀ b, b ∈ tw → c.l "dst" ≤ b ∧ b < c.l "dst" + c.l "n") ∧
      (∀ x, x ∉ ["d", "n"] → c'.l x = c.l x) := by
  let c1 : Cpu := { pc := 1, id := c.id, l := upd c.l "d" (c.l "dst") }
  have e1 : run memsetL 1 (g, c, [], []) = (g, c1, [], []) := by runs [memsetL, hpc, c1]
  obtain ⟨c', tw, hr, hpc', htw⟩ := memset_loop (c.l "n") g c1 [] rfl (by simp [c1, upd_apply])
  have hd : c1.l "d" = c.l "dst" := by simp [c1, upd_apply]
  have hc : c1.l "c" = c.l "c" := by simp [c1, upd_apply]
  simp only [hd, hc] at hr htw
  have hrun : run memsetP (5 * c.l "n" + 2) (g, c, [], []) =
      (fill g (c.l "dst") (c.l "c" % 256) (c.l "n"), c', [], tw) := by
    rw [memsetP_eq, show 5 * c.l "n" + 2 = 1 + (5 * c.l "n" + 1) by omega]; exact run_trans e1 hr
  have hfr := run_frame memset_writes (5 * c.l "n" + 2) (g, c, [], [])
  rw [← memsetP_eq, hrun] at hfr
  refine ⟨_, c', tw, hrun, hpc', hfr.1, fun w a => fill_get _ _ _ _ w a, fun b hb => ?_, hfr.2⟩
  rcases htw b hb with h | h
  · simp at h
  · exact h

/-! ## memcmp -/

/-- Two differing bytes' sign, as an int's bits. -/
def sgn (a b : Nat) : Nat := if a < b then 4294967295 else 1

/-- The comparison of `k` byte pairs from `x` and `y`. -/
def mcmp (g : Store) (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if g "mbyte" x ≠ g "mbyte" y then sgn (g "mbyte" x) (g "mbyte" y)
             else mcmp g (x + 1) (y + 1) k

/-- Where a comparison may read: the `j`-th byte of either side, when
every pair before it is equal. -/
def mReads (g : Store) (x y k b : Nat) : Prop :=
  ∃ j, j < k ∧ (b = x + j ∨ b = y + j) ∧ ∀ i, i < j → g "mbyte" (x + i) = g "mbyte" (y + i)

theorem mReads_zero (g : Store) (x y k : Nat) (hk : 0 < k) : mReads g x y k x ∧ mReads g x y k y :=
  ⟨⟨0, hk, Or.inl (by simp), fun _ h => absurd h (by omega)⟩,
   ⟨0, hk, Or.inr (by simp), fun _ h => absurd h (by omega)⟩⟩

theorem mReads_succ (g : Store) (x y k b : Nat) (he : g "mbyte" x = g "mbyte" y)
    (h : mReads g (x + 1) (y + 1) k b) : mReads g x y (k + 1) b := by
  obtain ⟨j, hj, hb, hi⟩ := h
  refine ⟨j + 1, by omega, by omega, fun i hi' => ?_⟩
  cases i with
  | zero => simpa using he
  | succ i =>
    have := hi i (by omega)
    rwa [show x + 1 + i = x + (i + 1) by omega, show y + 1 + i = y + (i + 1) by omega] at this

theorem memcmp_loop (g : Store) : ∀ (k : Nat) (c : Cpu) (tr tw : List Nat), c.pc = 3 → c.l "n" = k →
    c.l "r" = 0 →
    ∃ c' tr', run memcmpL (8 * k + 1) (g, c, tr, tw) = (g, c', tr', tw) ∧ c'.pc = 17 ∧
      c'.l "r" = mcmp g (c.l "x") (c.l "y") k ∧
      (∀ b, b ∈ tr' → b ∈ tr ∨ mReads g (c.l "x") (c.l "y") k b)
  | 0, c, tr, tw, hpc, hn, _ => by
    refine ⟨{ c with pc := 17 }, tr, ?_, rfl, by simpa [mcmp], fun b hb => Or.inl hb⟩
    runs [memcmpL, hpc, hn]
  | k + 1, c, tr, tw, hpc, hn, hr0 => by
    have hz := mReads_zero g (c.l "x") (c.l "y") (k + 1) (by omega)
    by_cases he : g "mbyte" (c.l "x") = g "mbyte" (c.l "y")
    · let c1 : Cpu := { pc := 3, id := c.id,
                        l := upd (upd (upd (upd (upd c.l "xb" (g "mbyte" (c.l "x"))) "yb"
                               (g "mbyte" (c.l "y"))) "x" (c.l "x" + 1)) "y" (c.l "y" + 1)) "n" k }
      have e8 : run memcmpL 8 (g, c, tr, tw) = (g, c1, tr ++ [c.l "x", c.l "y"], tw) := by
        runs [memcmpL, hpc, hn, he, c1]
      obtain ⟨c', tr', hr, hpc', hrv, htr⟩ :=
        memcmp_loop g k c1 (tr ++ [c.l "x", c.l "y"]) tw rfl (by simp [c1, upd_apply])
          (by simp [c1, upd_apply, hr0])
      have hx : c1.l "x" = c.l "x" + 1 := by simp [c1, upd_apply]
      have hy : c1.l "y" = c.l "y" + 1 := by simp [c1, upd_apply]
      simp only [hx, hy] at hrv htr
      refine ⟨c', tr', ?_, hpc', by rw [hrv]; simp [mcmp, he], fun b hb => ?_⟩
      · rw [show 8 * (k + 1) + 1 = 8 + (8 * k + 1) by omega]; exact run_trans e8 hr
      · rcases htr b hb with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · simp at h; rcases h with h | h <;> subst h
            · exact Or.inr hz.1
            · exact Or.inr hz.2
        · exact Or.inr (mReads_succ g _ _ _ _ he h)
    · have key : ∃ a c'', a ≤ 8 ∧ run memcmpL a (g, c, tr, tw) = (g, c'', tr ++ [c.l "x", c.l "y"], tw) ∧
          c''.pc = 17 ∧ c''.l "r" = sgn (g "mbyte" (c.l "x")) (g "mbyte" (c.l "y")) := by
        let cb : Cpu := { pc := 17, id := c.id,
                           l := upd (upd c.l "xb" (g "mbyte" (c.l "x"))) "yb" (g "mbyte" (c.l "y")) }
        by_cases hl : g "mbyte" (c.l "x") < g "mbyte" (c.l "y")
        · exact ⟨8, { cb with l := upd cb.l "r" 4294967295 }, by omega,
            by runs [memcmpL, hpc, hn, he, hl, cb], rfl, by simp [sgn, hl]⟩
        · exact ⟨7, { cb with l := upd cb.l "r" 1 }, by omega,
            by runs [memcmpL, hpc, hn, he, hl, cb], rfl, by simp [sgn, hl]⟩
      obtain ⟨a, c'', ha, k1, k2, k3⟩ := key
      refine ⟨c'', tr ++ [c.l "x", c.l "y"], run_done k1 (by rw [k2]; rfl) (by omega), k2,
        by rw [k3]; simp [mcmp, he], fun b hb => ?_⟩
      · rcases List.mem_append.1 hb with h | h
        · exact Or.inl h
        · simp at h; rcases h with h | h <;> subst h
          · exact Or.inr hz.1
          · exact Or.inr hz.2

theorem memcmp_writes : memcmpL.all (writesIn ["x", "y", "r", "xb", "yb", "n"]) = true := by decide

/-- `r = memcmp(a, b, n)` alone on a CPU: `r` is `mcmp`, memory is
as it was, nothing is stored, and every byte loaded is the `j`-th of
`a` or of `b` for a `j < n` with the `j` pairs before it equal. -/
theorem memcmp_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    ∃ c' tr, run memcmpP (8 * c.l "n" + 4) (g, c, [], []) = (g, c', tr, []) ∧
      c'.pc = 17 ∧ c'.id = c.id ∧ c'.l "r" = mcmp g (c.l "a") (c.l "b") (c.l "n") ∧
      (∀ b, b ∈ tr → mReads g (c.l "a") (c.l "b") (c.l "n") b) ∧
      (∀ x, x ∉ ["x", "y", "r", "xb", "yb", "n"] → c'.l x = c.l x) := by
  let c3 : Cpu := { pc := 3, id := c.id,
                    l := upd (upd (upd c.l "x" (c.l "a")) "y" (c.l "b")) "r" 0 }
  have e3 : run memcmpL 3 (g, c, [], []) = (g, c3, [], []) := by runs [memcmpL, hpc, c3]
  obtain ⟨c', tr, hr, hpc', hrv, htr⟩ :=
    memcmp_loop g (c.l "n") c3 [] [] rfl (by simp [c3, upd_apply]) (by simp [c3, upd_apply])
  have hx : c3.l "x" = c.l "a" := by simp [c3, upd_apply]
  have hy : c3.l "y" = c.l "b" := by simp [c3, upd_apply]
  simp only [hx, hy] at hrv htr
  have hrun : run memcmpP (8 * c.l "n" + 4) (g, c, [], []) = (g, c', tr, []) := by
    rw [memcmpP_eq, show 8 * c.l "n" + 4 = 3 + (8 * c.l "n" + 1) by omega]; exact run_trans e3 hr
  have hfr := run_frame memcmp_writes (8 * c.l "n" + 4) (g, c, [], [])
  rw [← memcmpP_eq, hrun] at hfr
  refine ⟨c', tr, hrun, hpc', hfr.1, hrv, fun b hb => ?_, hfr.2⟩
  rcases htr b hb with h | h
  · simp at h
  · exact h

/-! ## strlen -/

theorem strlen_scan (g : Store) : ∀ (k : Nat) (c : Cpu) (t : List Nat), c.pc = 2 →
    c.l "pb" = g "mbyte" (c.l "p") → (∀ j, j < k → g "mbyte" (c.l "p" + j) ≠ 0) →
    g "mbyte" (c.l "p" + k) = 0 →
    ∃ c' t', run strlenL (4 * k + 1) (g, c, t, []) = (g, c', t', []) ∧ c'.pc = 6 ∧
      c'.l "p" = c.l "p" + k ∧ c'.l "str" = c.l "str" ∧
      (∀ b, b ∈ t' → b ∈ t ∨ (c.l "p" < b ∧ b ≤ c.l "p" + k))
  | 0, c, t, hpc, hpb, _, hk => by
    have h0 : c.l "pb" = 0 := by rw [hpb]; simpa using hk
    refine ⟨{ c with pc := 6 }, t, ?_, rfl, by simp, rfl, fun b hb => Or.inl hb⟩
    runs [strlenL, hpc, h0]
  | k + 1, c, t, hpc, hpb, hlt, hk => by
    have h0 : c.l "pb" ≠ 0 := by rw [hpb]; simpa using hlt 0 (by omega)
    let c1 : Cpu := { pc := 2, id := c.id,
                      l := upd (upd c.l "p" (c.l "p" + 1)) "pb" (g "mbyte" (c.l "p" + 1)) }
    have hq1 : c1.l "p" = c.l "p" + 1 := by simp [c1, upd_apply]
    have e4 : run strlenL 4 (g, c, t, []) = (g, c1, t ++ [c.l "p" + 1], []) := by
      runs [strlenL, hpc, h0, c1]
    obtain ⟨c', t', hr, h1', h2', h3', h4'⟩ :=
      strlen_scan g k c1 (t ++ [c.l "p" + 1]) rfl (by simp [c1, upd_apply])
        (fun j hj => by rw [hq1]; have := hlt (j + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 j])
        (by rw [hq1]; rwa [Nat.add_assoc, Nat.add_comm 1 k])
    refine ⟨c', t', ?_, h1', by rw [h2', hq1]; omega, by rw [h3']; simp [c1, upd_apply], fun b hb => ?_⟩
    · rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega]; exact run_trans e4 hr
    · rcases h4' b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by omega)
      · exact Or.inr (by rw [hq1] at h; omega)

theorem strlen_writes : strlenL.all (writesIn ["p", "pb", "n"]) = true := by decide

/-- `n = strlen(str)` alone on a CPU, at a string whose first NUL is
its `k`-th byte: `n` is `k`, memory is as it was, nothing is stored,
and every byte loaded is in `[str, str + k]`, the string and its
terminator. -/
theorem strlen_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat)
    (hk : ∀ j, j < k → g "mbyte" (c.l "str" + j) ≠ 0) (hk' : g "mbyte" (c.l "str" + k) = 0) :
    ∃ c' tr, run strlenP (4 * k + 4) (g, c, [], []) = (g, c', tr, []) ∧
      c'.pc = 7 ∧ c'.id = c.id ∧ c'.l "n" = k ∧
      (∀ b, b ∈ tr → c.l "str" ≤ b ∧ b ≤ c.l "str" + k) ∧
      (∀ x, x ∉ ["p", "pb", "n"] → c'.l x = c.l x) := by
  let c2 : Cpu := { pc := 2, id := c.id,
                    l := upd (upd c.l "p" (c.l "str")) "pb" (g "mbyte" (c.l "str")) }
  have e2 : run strlenL 2 (g, c, [], []) = (g, c2, [c.l "str"], []) := by runs [strlenL, hpc, c2]
  have hp2 : c2.l "p" = c.l "str" := by simp [c2, upd_apply]
  obtain ⟨c6, tr, hr, hpc6, hp6, hs6, htr⟩ :=
    strlen_scan g k c2 [c.l "str"] rfl (by simp [c2, upd_apply])
      (fun j hj => by rw [hp2]; exact hk j hj) (by rw [hp2]; exact hk')
  rw [hp2] at hp6 htr
  have hs6' : c6.l "str" = c.l "str" := by rw [hs6]; simp [c2, upd_apply]
  have e1 : run strlenL 1 (g, c6, tr, []) = (g, { pc := 7, id := c6.id, l := upd c6.l "n" k }, tr, []) := by
    runs [strlenL, hpc6, hp6, hs6']
  have hrun : run strlenP (4 * k + 4) (g, c, [], []) =
      (g, { pc := 7, id := c6.id, l := upd c6.l "n" k }, tr, []) := by
    rw [strlenP_eq, show 4 * k + 4 = 2 + ((4 * k + 1) + 1) by omega]
    exact run_trans e2 (run_trans hr e1)
  have hfr := run_frame strlen_writes (4 * k + 4) (g, c, [], [])
  rw [← strlenP_eq, hrun] at hfr
  refine ⟨_, tr, hrun, rfl, hfr.1, by simp, fun b hb => ?_, hfr.2⟩
  rcases htr b hb with h | h
  · simp at h; omega
  · omega

/-! ## strncmp -/

/-- The comparison of at most `k` byte pairs from `x` and `y`, ended
by the first pair that differs or the first NUL they share. -/
def scmp (g : Store) (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if g "mbyte" x ≠ g "mbyte" y then sgn (g "mbyte" x) (g "mbyte" y)
             else if g "mbyte" x = 0 then 0
             else scmp g (x + 1) (y + 1) k

/-- Where strncmp may read: the `j`-th byte of either string, when
every pair before it is equal and not NUL, so no byte past either
string's terminator. -/
def sReads (g : Store) (x y k b : Nat) : Prop :=
  ∃ j, j < k ∧ (b = x + j ∨ b = y + j) ∧
    ∀ i, i < j → g "mbyte" (x + i) = g "mbyte" (y + i) ∧ g "mbyte" (x + i) ≠ 0

theorem sReads_zero (g : Store) (x y k : Nat) (hk : 0 < k) : sReads g x y k x ∧ sReads g x y k y :=
  ⟨⟨0, hk, Or.inl (by simp), fun _ h => absurd h (by omega)⟩,
   ⟨0, hk, Or.inr (by simp), fun _ h => absurd h (by omega)⟩⟩

theorem sReads_succ (g : Store) (x y k b : Nat) (he : g "mbyte" x = g "mbyte" y)
    (hz : g "mbyte" x ≠ 0) (h : sReads g (x + 1) (y + 1) k b) : sReads g x y (k + 1) b := by
  obtain ⟨j, hj, hb, hi⟩ := h
  refine ⟨j + 1, by omega, by omega, fun i hi' => ?_⟩
  cases i with
  | zero => exact ⟨by simpa using he, by simpa using hz⟩
  | succ i =>
    have := hi i (by omega)
    rwa [show x + 1 + i = x + (i + 1) by omega, show y + 1 + i = y + (i + 1) by omega] at this

theorem strncmp_loop (g : Store) : ∀ (k : Nat) (c : Cpu) (tr tw : List Nat), c.pc = 3 → c.l "n" = k →
    c.l "r" = 0 →
    ∃ c' tr', run strncmpL (9 * k + 1) (g, c, tr, tw) = (g, c', tr', tw) ∧ c'.pc = 20 ∧
      c'.l "r" = scmp g (c.l "sx") (c.l "sy") k ∧
      (∀ b, b ∈ tr' → b ∈ tr ∨ sReads g (c.l "sx") (c.l "sy") k b)
  | 0, c, tr, tw, hpc, hn, _ => by
    refine ⟨{ c with pc := 20 }, tr, ?_, rfl, by simpa [scmp], fun b hb => Or.inl hb⟩
    runs [strncmpL, hpc, hn]
  | k + 1, c, tr, tw, hpc, hn, hr0 => by
    have hz := sReads_zero g (c.l "sx") (c.l "sy") (k + 1) (by omega)
    by_cases he : g "mbyte" (c.l "sx") = g "mbyte" (c.l "sy")
    · by_cases h0 : g "mbyte" (c.l "sx") = 0
      · -- the common NUL
        have h0' : g "mbyte" (c.l "sy") = 0 := by rw [← he]; exact h0
        let c' : Cpu := { pc := 20, id := c.id,
                          l := upd (upd c.l "xb" (g "mbyte" (c.l "sx"))) "yb" (g "mbyte" (c.l "sy")) }
        have e6 : run strncmpL 6 (g, c, tr, tw) = (g, c', tr ++ [c.l "sx", c.l "sy"], tw) := by
          runs [strncmpL, hpc, hn, he, h0, h0', c']
        refine ⟨c', tr ++ [c.l "sx", c.l "sy"], run_done e6 (by rfl) (by omega), rfl,
          by simp [c', upd_apply, hr0, scmp, he, h0'], fun b hb => ?_⟩
        rcases List.mem_append.1 hb with h | h
        · exact Or.inl h
        · simp at h; rcases h with h | h <;> subst h
          · exact Or.inr hz.1
          · exact Or.inr hz.2
      · have h0' : g "mbyte" (c.l "sy") ≠ 0 := by rw [← he]; exact h0
        let c1 : Cpu := { pc := 3, id := c.id,
                          l := upd (upd (upd (upd (upd c.l "xb" (g "mbyte" (c.l "sx"))) "yb"
                                 (g "mbyte" (c.l "sy"))) "sx" (c.l "sx" + 1)) "sy" (c.l "sy" + 1)) "n" k }
        have e9 : run strncmpL 9 (g, c, tr, tw) = (g, c1, tr ++ [c.l "sx", c.l "sy"], tw) := by
          runs [strncmpL, hpc, hn, he, h0, h0', c1]
        obtain ⟨c', tr', hr, hpc', hrv, htr⟩ :=
          strncmp_loop g k c1 (tr ++ [c.l "sx", c.l "sy"]) tw rfl (by simp [c1, upd_apply])
            (by simp [c1, upd_apply, hr0])
        have hx : c1.l "sx" = c.l "sx" + 1 := by simp [c1, upd_apply]
        have hy : c1.l "sy" = c.l "sy" + 1 := by simp [c1, upd_apply]
        simp only [hx, hy] at hrv htr
        refine ⟨c', tr', ?_, hpc', by rw [hrv]; simp [scmp, he, h0'], fun b hb => ?_⟩
        · rw [show 9 * (k + 1) + 1 = 9 + (9 * k + 1) by omega]; exact run_trans e9 hr
        · rcases htr b hb with h | h
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl h
            · simp at h; rcases h with h | h <;> subst h
              · exact Or.inr hz.1
              · exact Or.inr hz.2
          · exact Or.inr (sReads_succ g _ _ _ _ he h0 h)
    · have key : ∃ a c'', a ≤ 8 ∧ run strncmpL a (g, c, tr, tw) = (g, c'', tr ++ [c.l "sx", c.l "sy"], tw) ∧
          c''.pc = 20 ∧ c''.l "r" = sgn (g "mbyte" (c.l "sx")) (g "mbyte" (c.l "sy")) := by
        let cb : Cpu := { pc := 20, id := c.id,
                           l := upd (upd c.l "xb" (g "mbyte" (c.l "sx"))) "yb" (g "mbyte" (c.l "sy")) }
        by_cases hl : g "mbyte" (c.l "sx") < g "mbyte" (c.l "sy")
        · exact ⟨8, { cb with l := upd cb.l "r" 4294967295 }, by omega,
            by runs [strncmpL, hpc, hn, he, hl, cb], rfl, by simp [sgn, hl]⟩
        · exact ⟨7, { cb with l := upd cb.l "r" 1 }, by omega,
            by runs [strncmpL, hpc, hn, he, hl, cb], rfl, by simp [sgn, hl]⟩
      obtain ⟨a, c'', ha, k1, k2, k3⟩ := key
      refine ⟨c'', tr ++ [c.l "sx", c.l "sy"], run_done k1 (by rw [k2]; rfl) (by omega), k2,
        by rw [k3]; simp [scmp, he], fun b hb => ?_⟩
      · rcases List.mem_append.1 hb with h | h
        · exact Or.inl h
        · simp at h; rcases h with h | h <;> subst h
          · exact Or.inr hz.1
          · exact Or.inr hz.2

theorem strncmp_writes : strncmpL.all (writesIn ["sx", "sy", "r", "xb", "yb", "n"]) = true := by decide

/-- `r = strncmp(a, b, n)` alone on a CPU: `r` is `scmp`, memory is
as it was, nothing is stored, and every byte loaded is the `j`-th of
`a` or of `b` for a `j < n` with the `j` pairs before it equal and
not NUL. -/
theorem strncmp_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    ∃ c' tr, run strncmpP (9 * c.l "n" + 4) (g, c, [], []) = (g, c', tr, []) ∧
      c'.pc = 20 ∧ c'.id = c.id ∧ c'.l "r" = scmp g (c.l "a") (c.l "b") (c.l "n") ∧
      (∀ b, b ∈ tr → sReads g (c.l "a") (c.l "b") (c.l "n") b) ∧
      (∀ x, x ∉ ["sx", "sy", "r", "xb", "yb", "n"] → c'.l x = c.l x) := by
  let c3 : Cpu := { pc := 3, id := c.id,
                    l := upd (upd (upd c.l "sx" (c.l "a")) "sy" (c.l "b")) "r" 0 }
  have e3 : run strncmpL 3 (g, c, [], []) = (g, c3, [], []) := by runs [strncmpL, hpc, c3]
  obtain ⟨c', tr, hr, hpc', hrv, htr⟩ :=
    strncmp_loop g (c.l "n") c3 [] [] rfl (by simp [c3, upd_apply]) (by simp [c3, upd_apply])
  have hx : c3.l "sx" = c.l "a" := by simp [c3, upd_apply]
  have hy : c3.l "sy" = c.l "b" := by simp [c3, upd_apply]
  simp only [hx, hy] at hrv htr
  have hrun : run strncmpP (9 * c.l "n" + 4) (g, c, [], []) = (g, c', tr, []) := by
    rw [strncmpP_eq, show 9 * c.l "n" + 4 = 3 + (9 * c.l "n" + 1) by omega]; exact run_trans e3 hr
  have hfr := run_frame strncmp_writes (9 * c.l "n" + 4) (g, c, [], [])
  rw [← strncmpP_eq, hrun] at hfr
  refine ⟨c', tr, hrun, hpc', hfr.1, hrv, fun b hb => ?_, hfr.2⟩
  rcases htr b hb with h | h
  · simp at h
  · exact h

/-! No `sorry` beneath the theorems. -/

/-- info: 'Lib.Str.memcpy_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memcpy_run

/-- info: 'Lib.Str.memset_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memset_run

/-- info: 'Lib.Str.memcmp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memcmp_run

/-- info: 'Lib.Str.strlen_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strlen_run

/-- info: 'Lib.Str.strncmp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strncmp_run

end Lib.Str
