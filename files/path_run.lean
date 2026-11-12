-- Copyright 2026 Pebblebed Management Company, LLC.
import files.path

/-!
# files/path_run.lean

The theorems of files/path.lean's four readers, each of one CPU
running the reader alone from its first instruction to its last
(`run`: the instructions of model/Sem.lean, one after another, with
the addresses of the path's bytes it loads kept as a trace). A reader
writes nothing another CPU reads and reads nothing another CPU
writes (path.lean's header), so alone is how it runs.

For each reader: it ends; its answer and the cursor it leaves are
what the text determines; the bytes it read lie between where it
started and the first byte that ends what it was reading, so inside
the string and its terminator; and no local of its caller's is
changed.

* `stepKind_run`: the answer is `stepKindSpec`: a non-directory, "."
  or ".." at the caller's root, "..", or a name.
* `begin_run`: past `k` leading slashes, absolute exactly when `k` is
  not zero.
* `component_run`: the answer is `compSpec`, of the component of `k`
  bytes at the cursor and the `m` slashes after it.
* `wantsDir_run`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Path
open Model

/-! ## One CPU, alone -/

/-- Memory, the CPU, and the addresses of the path's bytes loaded so far. -/
abbrev St := Store × Cpu × List Nat

/-- The byte address an instruction loads, if it loads one. -/
def rd (c : Cpu) : Instr → List Nat
  | .load _ r => if r.name = "pbyte" then [r.eval c] else []
  | _ => []

def step1 (P : List Instr) (s : St) : St :=
  match P[s.2.1.pc]? with
  | some ins => ((execInstr s.1 s.2.1 0 ins).1, (execInstr s.1 s.2.1 0 ins).2, s.2.2 ++ rd s.2.1 ins)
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

/-- A run that has ended in `a` instructions has ended in any more. -/
theorem run_le {P : List Instr} {a n : Nat} {s : St} (h : P[(run P a s).2.1.pc]? = none) (hn : a ≤ n) :
    run P n s = run P a s := by
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [run_add, run_end h]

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
    ∀ (n : Nat) (s : St), (run P n s).2.1.id = s.2.1.id ∧ ∀ x, x ∉ S → (run P n s).2.1.l x = s.2.1.l x
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | n + 1, s => by
    have a := run_frame hP n (step1 P s)
    have b := step1_frame hP s
    exact ⟨a.1.trans b.1, fun x hx => (a.2 x hx).trans (b.2 x hx)⟩

/-! ## The programs -/

/-- `pathBeginS` as instructions, and as a literal. -/
def beginP : List Instr := compile pathBeginS 0
def beginL : List Instr :=
    [
      .store (Ref.at "ws_comp" (.var "ws")) (.var "path"),   -- 0
      .store (Ref.at "ws_len" (.var "ws")) (.lit 0),   -- 1
      .store (Ref.at "ws_end" (.var "ws")) (.var "path"),   -- 2
      .assign "pq" (.var "path"),   -- 3
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 4
      .br (.ne (.var "pb") (.sym "'/'" 47)) 10,   -- 5
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 6
      .assign "wk" (.lit 0),   -- 7
      .jmp 16,   -- 8
      .jmp 10,   -- 9
      .br (.eq (.var "pb") (.sym "'/'" 47)) 14,   -- 10
      .assign "pq" (.add (.var "pq") (.lit 1)),   -- 11
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 12
      .jmp 10,   -- 13
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 14
      .assign "wk" (.lit 1)   -- 15
    ]
theorem beginP_eq : beginP = beginL := by decide

/-- `pathComponentS` as instructions, and as a literal. -/
def componentP : List Instr := compile pathComponentS 0
def componentL : List Instr :=
    [
      .load "pp" (Ref.at "ws_p" (.var "ws")),   -- 0
      .load "pb" (Ref.at "pbyte" (.var "pp")),   -- 1
      .br (.eq (.var "pb") (.lit 0)) 10,   -- 2
      .br (.and (.eq (.var "want_last") (.lit 0)) (.ne (.var "nmout") (.sym "NULL" 0))) 7,   -- 3
      .store (Ref.at "nmout" (.var "nmout")) (.var "pp"),   -- 4
      .store (Ref.at "nlout" (.var "nlout")) (.lit 0),   -- 5
      .jmp 7,   -- 6
      .assign "wk" (.sym "PATH_END" 0),   -- 7
      .jmp 48,   -- 8
      .jmp 10,   -- 9
      .assign "pq" (.var "pp"),   -- 10
      .br (.and (.ne (.var "pb") (.lit 0)) (.ne (.var "pb") (.sym "'/'" 47))) 15,   -- 11
      .assign "pq" (.add (.var "pq") (.lit 1)),   -- 12
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 13
      .jmp 11,   -- 14
      .assign "plen" (.sub (.var "pq") (.var "pp")),   -- 15
      .br (.lt (.sym "NAME_MAX" 255) (.var "plen")) 24,   -- 16
      .load "pd" (Ref.at "isdir" (.var "cur")),   -- 17
      .br (.ne (.var "pd") (.lit 0)) 21,   -- 18
      .assign "wk" (.sym "PATH_TOOLONG" 1),   -- 19
      .jmp 22,   -- 20
      .assign "wk" (.sym "PATH_NOTDIR" 2),   -- 21
      .jmp 48,   -- 22
      .jmp 24,   -- 23
      .assign "pn" (.var "pq"),   -- 24
      .br (.eq (.var "pb") (.sym "'/'" 47)) 29,   -- 25
      .assign "pn" (.add (.var "pn") (.lit 1)),   -- 26
      .load "pb" (Ref.at "pbyte" (.var "pn")),   -- 27
      .jmp 25,   -- 28
      .br (.and (.eq (.var "pb") (.lit 0)) (.eq (.var "want_last") (.lit 0))) 40,   -- 29
      .load "pd" (Ref.at "isdir" (.var "cur")),   -- 30
      .br (.eq (.var "pd") (.lit 0)) 35,   -- 31
      .assign "wk" (.sym "PATH_NOTDIR" 2),   -- 32
      .jmp 48,   -- 33
      .jmp 35,   -- 34
      .store (Ref.at "nmout" (.var "nmout")) (.var "pp"),   -- 35
      .store (Ref.at "nlout" (.var "nlout")) (.var "plen"),   -- 36
      .assign "wk" (.sym "PATH_END" 0),   -- 37
      .jmp 48,   -- 38
      .jmp 40,   -- 39
      .store (Ref.at "ws_comp" (.var "ws")) (.var "pp"),   -- 40
      .store (Ref.at "ws_len" (.var "ws")) (.var "plen"),   -- 41
      .store (Ref.at "ws_end" (.var "ws")) (.var "pq"),   -- 42
      .store (Ref.at "ws_p" (.var "ws")) (.var "pn"),   -- 43
      .br (.eq (.var "pb") (.lit 0)) 47,   -- 44
      .assign "wk" (.sym "PATH_LAST" 3),   -- 45
      .jmp 48,   -- 46
      .assign "wk" (.sym "PATH_STEP" 4)   -- 47
    ]
theorem componentP_eq : componentP = componentL := by decide

/-- `pathWantsDirS` as instructions, and as a literal. -/
def wantsDirP : List Instr := compile pathWantsDirS 0
def wantsDirL : List Instr :=
    [
      .load "pq" (Ref.at "ws_end" (.var "ws")),   -- 0
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 1
      .load "pd" (Ref.at "isdir" (.var "w")),   -- 2
      .br (.and (.eq (.var "pb") (.sym "'/'" 47)) (.eq (.var "pd") (.lit 0))) 6,   -- 3
      .assign "nd" (.lit 1),   -- 4
      .jmp 7,   -- 5
      .assign "nd" (.lit 0)   -- 6
    ]
theorem wantsDirP_eq : wantsDirP = wantsDirL := by decide

/-- `stepKindS` as instructions, and as a literal. -/
def stepKindP : List Instr := compile stepKindS 0
def stepKindL : List Instr :=
    [
      .load "pd" (Ref.at "isdir" (.var "dir")),   -- 0
      .br (.eq (.var "pd") (.lit 0)) 5,   -- 1
      .assign "sk" (.sym "STEP_NOTDIR" 0),   -- 2
      .jmp 26,   -- 3
      .jmp 5,   -- 4
      .br (.eq (.var "len") (.lit 1)) 12,   -- 5
      .load "pb" (Ref.at "pbyte" (.var "name")),   -- 6
      .br (.eq (.var "pb") (.sym "'.'" 46)) 11,   -- 7
      .assign "sk" (.sym "STEP_SELF" 1),   -- 8
      .jmp 26,   -- 9
      .jmp 11,   -- 10
      .jmp 12,   -- 11
      .br (.eq (.var "len") (.lit 2)) 25,   -- 12
      .load "pb" (Ref.at "pbyte" (.var "name")),   -- 13
      .br (.eq (.var "pb") (.sym "'.'" 46)) 24,   -- 14
      .load "pb" (Ref.at "pbyte" (.add (.var "name") (.lit 1))),   -- 15
      .br (.eq (.var "pb") (.sym "'.'" 46)) 23,   -- 16
      .br (.eq (.var "dir") (.var "root")) 20,   -- 17
      .assign "sk" (.sym "STEP_SELF" 1),   -- 18
      .jmp 21,   -- 19
      .assign "sk" (.sym "STEP_UP" 2),   -- 20
      .jmp 26,   -- 21
      .jmp 23,   -- 22
      .jmp 24,   -- 23
      .jmp 25,   -- 24
      .assign "sk" (.sym "STEP_DOWN" 3)   -- 25
    ]
theorem stepKindP_eq : stepKindP = stepKindL := by decide

/-! ## A scan

The readers' three loops are one loop: while the byte under a cursor
is of a kind, move the cursor one byte on and load the next. -/

theorem scan (P : List Instr) (L X : Nat) (q : String) (cond : Cond) (f : Nat → Bool)
    (h0 : P[L]? = some (.br cond X)) (h1 : P[L + 1]? = some (.assign q (.add (.var q) (.lit 1))))
    (h2 : P[L + 2]? = some (.load "pb" (Ref.at "pbyte" (.var q)))) (h3 : P[L + 3]? = some (.jmp L))
    (hq : q ≠ "pb") (hf : ∀ c : Cpu, cond.eval c = f (c.l "pb")) (g : Store) :
    ∀ (k : Nat) (c : Cpu) (t : List Nat), c.pc = L → c.l "pb" = g "pbyte" (c.l q) →
      (∀ j, j < k → f (g "pbyte" (c.l q + j)) = true) → f (g "pbyte" (c.l q + k)) = false →
      ∃ c' t', run P (4 * k + 1) (g, c, t) = (g, c', t') ∧ c'.pc = X ∧ c'.id = c.id ∧
        c'.l q = c.l q + k ∧ c'.l "pb" = g "pbyte" (c.l q + k) ∧
        (∀ x, x ≠ q → x ≠ "pb" → c'.l x = c.l x) ∧
        (∀ b, b ∈ t' → b ∈ t ∨ (c.l q < b ∧ b ≤ c.l q + k))
  | 0, c, t, hpc, hpb, _, hk => by
    have hc : cond.eval c = false := by rw [hf, hpb]; simpa using hk
    refine ⟨{ c with pc := X }, t, ?_, rfl, rfl, by simp, by simpa using hpb, fun _ _ _ => rfl,
      fun b hb => Or.inl hb⟩
    simp [run, step1, hpc, h0, execInstr, hc, rd]
  | k + 1, c, t, hpc, hpb, hlt, hk => by
    have hc : cond.eval c = true := by rw [hf, hpb]; simpa using hlt 0 (by omega)
    let c1 : Cpu := { pc := L, id := c.id,
                      l := upd (upd c.l q (c.l q + 1)) "pb" (g "pbyte" (c.l q + 1)) }
    have hq1 : c1.l q = c.l q + 1 := by simp [c1, upd_apply, hq]
    have e4 : run P 4 (g, c, t) = (g, c1, t ++ [c.l q + 1]) := by
      simp [run, step1, hpc, h0, h1, h2, h3, execInstr, hc, rd, Expr.eval, upd_apply, c1]
    obtain ⟨c', t', hr, h1', h2', h3', h4', h5', h6'⟩ :=
      scan P L X q cond f h0 h1 h2 h3 hq hf g k c1 (t ++ [c.l q + 1]) rfl
        (by simp [c1, upd_apply, hq])
        (fun j hj => by rw [hq1]; have := hlt (j + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 j])
        (by rw [hq1]; rwa [Nat.add_assoc, Nat.add_comm 1 k])
    refine ⟨c', t', ?_, h1', h2', by rw [h3', hq1]; omega, by rw [h4', hq1]; congr 1; omega,
      fun x hx hx' => by rw [h5' x hx hx']; simp [c1, upd_apply, hx, hx'], fun b hb => ?_⟩
    · have : 4 * (k + 1) + 1 = 4 + (4 * k + 1) := by omega
      rw [this, run_add, e4]; exact hr
    · rcases h6' b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (by omega)
      · exact Or.inr (by rw [hq1] at h; omega)

/-- Run a stretch of a reader by computation. -/
macro "runs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [run, step1, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, byteAt, isdirOf, upd_apply, rd,
      Store.set_def, $ls,*])

/-! ## step_kind -/

/-- What kind of step a name is: 0 from what is no directory, 1 the
directory itself, 2 up, 3 a name to look up. -/
def stepKindSpec (g : Store) (dir name len root : Nat) : Nat :=
  if g "isdir" dir = 0 then 0
  else if len = 1 ∧ g "pbyte" name = 46 then 1
  else if len = 2 ∧ g "pbyte" name = 46 ∧ g "pbyte" (name + 1) = 46 then (if dir = root then 1 else 2)
  else 3

theorem stepKind_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run stepKindP 12 (g, c, [])).1 = g ∧ (run stepKindP 12 (g, c, [])).2.1.pc = 26 ∧
    (run stepKindP 12 (g, c, [])).2.1.id = c.id ∧
    (run stepKindP 12 (g, c, [])).2.1.l "sk" =
      stepKindSpec g (c.l "dir") (c.l "name") (c.l "len") (c.l "root") ∧
    (∀ x, x ≠ "sk" → x ≠ "pd" → x ≠ "pb" → (run stepKindP 12 (g, c, [])).2.1.l x = c.l x) ∧
    (∀ b, b ∈ (run stepKindP 12 (g, c, [])).2.2 → c.l "name" ≤ b ∧ b < c.l "name" + c.l "len") := by
  rw [stepKindP_eq]
  by_cases h0 : g "isdir" (c.l "dir") = 0
  · runs [stepKindL, hpc, stepKindSpec, h0]
    intro x h1 h2 _; simp [h1, h2]
  by_cases h1 : c.l "len" = 1
  · by_cases hb : g "pbyte" (c.l "name") = 46
    · runs [stepKindL, hpc, stepKindSpec, h0, h1, hb]
      intro x h1 h2 h3; simp [h1, h2, h3]
    · runs [stepKindL, hpc, stepKindSpec, h0, h1, hb]
      intro x h1 h2 h3; simp [h1, h2, h3]
  by_cases h2 : c.l "len" = 2
  · by_cases hb : g "pbyte" (c.l "name") = 46
    · by_cases hb2 : g "pbyte" (c.l "name" + 1) = 46
      · by_cases hr : c.l "dir" = c.l "root"
        · rw [hr] at h0
          runs [stepKindL, hpc, stepKindSpec, h0, h1, h2, hb, hb2, hr]
          intro x h1 h2 h3; simp [h1, h2, h3]
        · runs [stepKindL, hpc, stepKindSpec, h0, h1, h2, hb, hb2, hr]
          intro x h1 h2 h3; simp [h1, h2, h3]
      · runs [stepKindL, hpc, stepKindSpec, h0, h1, h2, hb, hb2]
        intro x h1 h2 h3; simp [h1, h2, h3]
    · runs [stepKindL, hpc, stepKindSpec, h0, h1, h2, hb]
      intro x h1 h2 h3; simp [h1, h2, h3]
  · runs [stepKindL, hpc, stepKindSpec, h0, h1, h2]
    intro x h1 h2 h3; simp [h1, h2, h3]

theorem run_trans {P : List Instr} {a b : Nat} {s s' s'' : St} (h1 : run P a s = s') (h2 : run P b s' = s'') :
    run P (a + b) s = s'' := by rw [run_add, h1, h2]

/-- A run that reached the end in `a` instructions, read at any more. -/
theorem run_done {P : List Instr} {a n : Nat} {s s' : St} (h : run P a s = s') (he : P[s'.2.1.pc]? = none)
    (hn : a ≤ n) : run P n s = s' := by
  rw [run_le (a := a) (by rw [h]; exact he) hn, h]

/-! ## path_wants_dir -/

theorem wantsDir_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run wantsDirP 6 (g, c, [])).1 = g ∧ (run wantsDirP 6 (g, c, [])).2.1.pc = 7 ∧
    (run wantsDirP 6 (g, c, [])).2.1.id = c.id ∧
    (run wantsDirP 6 (g, c, [])).2.1.l "nd" =
      (if g "pbyte" (g "ws_end" (c.l "ws")) = 47 ∧ g "isdir" (c.l "w") = 0 then 1 else 0) ∧
    (∀ x, x ≠ "pq" → x ≠ "pb" → x ≠ "pd" → x ≠ "nd" → (run wantsDirP 6 (g, c, [])).2.1.l x = c.l x) ∧
    (∀ b, b ∈ (run wantsDirP 6 (g, c, [])).2.2 → b = g "ws_end" (c.l "ws")) := by
  rw [wantsDirP_eq]
  by_cases h1 : g "pbyte" (g "ws_end" (c.l "ws")) = 47 <;> by_cases h2 : g "isdir" (c.l "w") = 0 <;>
    (runs [wantsDirL, hpc, wsEnd, h1, h2]
     intro x h1 h2 h3 h4; simp [h1, h2, h3, h4])

/-! ## path_begin -/

/-- `path_begin` on a path with `k` leading slashes: the cursor is
past them, the answer says whether there were any, and the bytes read
are those slashes and the byte after them. -/
theorem begin_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat)
    (hk : ∀ j, j < k → g "pbyte" (c.l "path" + j) = 47) (hk' : g "pbyte" (c.l "path" + k) ≠ 47) :
    ∃ c' t', run beginP (4 * k + 12) (g, c, []) =
        ((((g.set "ws_comp" (c.l "ws") (c.l "path")).set "ws_len" (c.l "ws") 0).set "ws_end" (c.l "ws")
          (c.l "path")).set "ws_p" (c.l "ws") (c.l "path" + k), c', t') ∧
      c'.pc = 16 ∧ c'.id = c.id ∧ c'.l "wk" = (if k = 0 then 0 else 1) ∧
      (∀ x, x ≠ "pq" → x ≠ "pb" → x ≠ "wk" → c'.l x = c.l x) ∧
      (∀ b, b ∈ t' → c.l "path" ≤ b ∧ b ≤ c.l "path" + k) := by
  rw [beginP_eq]
  generalize hg3 : ((g.set "ws_comp" (c.l "ws") (c.l "path")).set "ws_len" (c.l "ws") 0).set "ws_end"
    (c.l "ws") (c.l "path") = g3
  have hg3b : ∀ x, g3 "pbyte" x = g "pbyte" x := fun x => by rw [← hg3]; simp [Store.set_def]
  let c5 : Cpu := { pc := 5, id := c.id, l := upd (upd c.l "pq" (c.l "path")) "pb" (g "pbyte" (c.l "path")) }
  have e5 : run beginL 5 (g, c, []) = (g3, c5, [c.l "path"]) := by
    rw [← hg3]; runs [beginL, hpc, wsComp, wsLen, wsEnd, c5]
  cases k with
  | zero =>
    have hb : g "pbyte" (c.l "path") ≠ 47 := by simpa using hk'
    have e4 : run beginL 4 (g3, c5, [c.l "path"]) =
        (g3.set "ws_p" (c.l "ws") (c.l "path"), { pc := 16, id := c.id, l := upd c5.l "wk" 0 }, [c.l "path"]) := by
      runs [beginL, c5, wsP, hb]
    refine ⟨_, _, run_done (run_trans e5 e4) (by rfl) (by omega), rfl, rfl, by simp [upd_apply],
      fun x h1 h2 h3 => by simp [c5, upd_apply, h1, h2, h3], fun b hb => by simp at hb; omega⟩
  | succ k =>
    have hb : g "pbyte" (c.l "path") = 47 := by simpa using hk 0 (by omega)
    let c10 : Cpu := { c5 with pc := 10 }
    have e1 : run beginL 1 (g3, c5, [c.l "path"]) = (g3, c10, [c.l "path"]) := by
      runs [beginL, c5, c10, hb]
    obtain ⟨c', t', hr, hpc', hid', hq', -, hfr', htr'⟩ :=
      scan beginL 10 14 "pq" (.eq (.var "pb") SLASH) (fun b => b == 47) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (fun c => by simp [Cond.eval, Expr.eval, SLASH]) g3 (k + 1) c10 [c.l "path"] rfl
        (by simp [c10, c5, upd_apply, hg3b])
        (fun j hj => by simp [c10, c5, upd_apply, hg3b]; exact hk j hj)
        (by simp [c10, c5, upd_apply, hg3b]; exact hk')
    have hq0 : c10.l "pq" = c.l "path" := by simp [c10, c5, upd_apply]
    have e2 : run beginL 2 (g3, c', t') =
        (g3.set "ws_p" (c'.l "ws") (c'.l "pq"), { pc := 16, id := c'.id, l := upd c'.l "wk" 1 }, t') := by
      runs [beginL, hpc', wsP]
    have hws : c'.l "ws" = c.l "ws" := by rw [hfr' "ws" (by decide) (by decide)]; simp [c10, c5, upd_apply]
    rw [hws, hq', hq0] at e2
    refine ⟨_, _, run_done (run_trans e5 (run_trans e1 (run_trans hr e2))) (by rfl) (by omega), rfl,
      by simp [hid', c10, c5], by simp [upd_apply], fun x h1 h2 h3 => ?_, fun b hb => ?_⟩
    · simp only [upd_apply, h3, ite_false]
      rw [hfr' x h1 h2]; simp [c10, c5, upd_apply, h1, h2]
    · rcases htr' b hb with h | h
      · simp at h; omega
      · rw [hq0] at h; omega

/-! ## path_component -/

/-- What `path_component` leaves in memory and answers, of a cursor
at a component of `k` bytes followed by `m` slashes: the end of the
path (0); a name too long in a directory (1) or under what is none
(2); the parent asked for and the last component's name handed out
(0), or the parent no directory (2); or a step, the last (3) or not
(4), the cursor moved past the component and its slashes. -/
def compSpec (g : Store) (ws cur wl no lo k m : Nat) : Store × Nat :=
  if g "pbyte" (g "ws_p" ws) = 0 then
    ((if wl = 0 ∧ no ≠ 0 then (g.set "nmout" no (g "ws_p" ws)).set "nlout" lo 0 else g), 0)
  else if 255 < k then (g, if g "isdir" cur ≠ 0 then 1 else 2)
  else if g "pbyte" (g "ws_p" ws + k + m) = 0 ∧ wl = 0 then
    (if g "isdir" cur = 0 then (g, 2) else ((g.set "nmout" no (g "ws_p" ws)).set "nlout" lo k, 0))
  else ((((g.set "ws_comp" ws (g "ws_p" ws)).set "ws_len" ws k).set "ws_end" ws (g "ws_p" ws + k)).set
          "ws_p" ws (g "ws_p" ws + k + m),
        if g "pbyte" (g "ws_p" ws + k + m) = 0 then 3 else 4)

/-- The locals `path_component` uses. -/
def scratch : List String := ["pp", "pb", "pq", "plen", "pd", "pn", "wk"]

theorem component_writes : componentL.all (writesIn scratch) = true := by decide

theorem finish {P : List Instr} {N a : Nat} {s R : St} (h : run P a s = R) (hpc : P[R.2.1.pc]? = none)
    (hn : a ≤ N) : run P N s = (R.1, R.2.1, R.2.2) := run_done h hpc hn

set_option maxHeartbeats 2000000 in
theorem component_core (g : Store) (c : Cpu) (hpc : c.pc = 0) (k m : Nat)
    (hk : ∀ j, j < k → g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 0 ∧ g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 47)
    (hk' : g "pbyte" (g "ws_p" (c.l "ws") + k) = 0 ∨ g "pbyte" (g "ws_p" (c.l "ws") + k) = 47)
    (hm : ∀ j, j < m → g "pbyte" (g "ws_p" (c.l "ws") + k + j) = 47)
    (hm' : g "pbyte" (g "ws_p" (c.l "ws") + k + m) ≠ 47) :
    ∃ g' c' t', run componentP (4 * k + 4 * m + 30) (g, c, []) = (g', c', t') ∧
      c'.pc = 48 ∧ c'.id = c.id ∧
      (g', c'.l "wk") = compSpec g (c.l "ws") (c.l "cur") (c.l "want_last") (c.l "nmout") (c.l "nlout") k m ∧
      (∀ b, b ∈ t' → g "ws_p" (c.l "ws") ≤ b ∧ b ≤ g "ws_p" (c.l "ws") + k + m) := by
  rw [componentP_eq]
  generalize hp : g "ws_p" (c.l "ws") = p at *
  let c2 : Cpu := { pc := 2, id := c.id, l := upd (upd c.l "pp" p) "pb" (g "pbyte" p) }
  have e2 : run componentL 2 (g, c, []) = (g, c2, [p]) := by
    runs [componentL, hpc, wsP, c2, hp]
  by_cases hB : g "pbyte" p = 0
  · -- the path is at its end
    have key : (run componentL 8 (g, c2, [p])).2.1.pc = 48 ∧ (run componentL 8 (g, c2, [p])).2.1.id = c.id ∧
        ((run componentL 8 (g, c2, [p])).1, (run componentL 8 (g, c2, [p])).2.1.l "wk") =
          compSpec g (c.l "ws") (c.l "cur") (c.l "want_last") (c.l "nmout") (c.l "nlout") k m ∧
        (run componentL 8 (g, c2, [p])).2.2 = [p] := by
      by_cases h1 : c.l "want_last" = 0 <;> by_cases h2 : c.l "nmout" = 0 <;>
        (runs [componentL, c2, nmOut, nlOut, NUL, NONE, compSpec, hp, hB, h1, h2])
    refine ⟨_, _, _, finish (run_trans e2 rfl) (by rw [key.1]; rfl) (by omega), key.1, key.2.1, key.2.2.1,
      fun b hb => ?_⟩
    rw [key.2.2.2] at hb; simp at hb; omega
  · -- a component: scan it
    let c11 : Cpu := { pc := 11, id := c.id, l := upd c2.l "pq" p }
    have e2b : run componentL 2 (g, c2, [p]) = (g, c11, [p]) := by
      runs [componentL, c2, c11, NUL, hB]
    obtain ⟨c15, t15, hr1, hpc15, hid15, hq15, hpb15, hfr15, htr15⟩ :=
      scan componentL 11 15 "pq" (.and (.ne (.var "pb") NUL) (.ne (.var "pb") SLASH))
        (fun b => b != 0 && b != 47) (by rfl) (by rfl) (by rfl) (by rfl) (by decide)
        (fun c => by simp [Cond.eval, Expr.eval, NUL, SLASH]) g k c11 [p] rfl
        (by simp [c11, c2, upd_apply])
        (fun j hj => by simp [c11, c2, upd_apply, (hk j hj).1, (hk j hj).2])
        (by rcases hk' with h | h <;> simp [c11, c2, upd_apply, h])
    have hq11 : c11.l "pq" = p := by simp [c11, upd_apply]
    rw [hq11] at hq15 hpb15 htr15
    have hfr : ∀ x, x ∉ scratch → c15.l x = c.l x := fun x hx => by
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [hfr15 x hx.2.2.1 hx.2.1]; simp [c11, c2, upd_apply, hx]
    have hpp15 : c15.l "pp" = p := by
      rw [hfr15 "pp" (by decide) (by decide)]; simp [c11, c2, upd_apply]
    have hws := hfr "ws" (by simp [scratch])
    have hcur := hfr "cur" (by simp [scratch])
    have hwl := hfr "want_last" (by simp [scratch])
    have hno := hfr "nmout" (by simp [scratch])
    have hlo := hfr "nlout" (by simp [scratch])
    have hid15' : c15.id = c.id := by rw [hid15]
    by_cases hlong : 255 < k
    · -- too long for a name
      have key : (run componentL 8 (g, c15, t15)).2.1.pc = 48 ∧ (run componentL 8 (g, c15, t15)).2.1.id = c.id ∧
          ((run componentL 8 (g, c15, t15)).1, (run componentL 8 (g, c15, t15)).2.1.l "wk") =
            compSpec g (c.l "ws") (c.l "cur") (c.l "want_last") (c.l "nmout") (c.l "nlout") k m ∧
          (run componentL 8 (g, c15, t15)).2.2 = t15 := by
        by_cases hd : g "isdir" (c.l "cur") = 0 <;>
          (runs [componentL, hpc15, hq15, hpp15, hcur, hid15', NAME_MAX, PATH_TOOLONG, PATH_NOTDIR, compSpec,
             hp, hB, hlong, hd])
      refine ⟨_, _, _, finish (run_trans e2 (run_trans e2b (run_trans hr1 rfl))) (by rw [key.1]; rfl)
        (by omega), key.1, key.2.1, key.2.2.1, fun b hb => ?_⟩
      rw [key.2.2.2] at hb
      rcases htr15 b hb with h | h
      · simp at h; omega
      · omega
    · -- the slashes after it
      let c25 : Cpu := { pc := 25, id := c.id, l := upd (upd c15.l "plen" k) "pn" (p + k) }
      have e3 : run componentL 3 (g, c15, t15) = (g, c25, t15) := by
        runs [componentL, hpc15, hq15, hpp15, hid15', NAME_MAX, c25, hlong]
      obtain ⟨c29, t29, hr2, hpc29, hid29, hq29, hpb29, hfr29, htr29⟩ :=
        scan componentL 25 29 "pn" (.eq (.var "pb") SLASH) (fun b => b == 47) (by rfl) (by rfl) (by rfl)
          (by rfl) (by decide) (fun c => by simp [Cond.eval, Expr.eval, SLASH]) g m c25 t15 rfl
          (by simp [c25, upd_apply, hpb15])
          (fun j hj => by simp [c25, upd_apply]; exact hm j hj)
          (by simp [c25, upd_apply]; exact hm')
      have hq25 : c25.l "pn" = p + k := by simp [c25, upd_apply]
      rw [hq25] at hq29 hpb29 htr29
      have h29 : ∀ x, x ≠ "pn" → x ≠ "pb" → x ≠ "plen" → c29.l x = c15.l x := fun x h1 h2 h3 => by
        rw [hfr29 x h1 h2]; simp [c25, upd_apply, h1, h3]
      have hpp29 : c29.l "pp" = p := by rw [h29 "pp" (by decide) (by decide) (by decide), hpp15]
      have hpq29 : c29.l "pq" = p + k := by rw [h29 "pq" (by decide) (by decide) (by decide), hq15]
      have hpl29 : c29.l "plen" = k := by
        rw [hfr29 "plen" (by decide) (by decide)]; simp [c25, upd_apply]
      have hws29 : c29.l "ws" = c.l "ws" := by rw [h29 "ws" (by decide) (by decide) (by decide), hws]
      have hcur29 : c29.l "cur" = c.l "cur" := by rw [h29 "cur" (by decide) (by decide) (by decide), hcur]
      have hwl29 : c29.l "want_last" = c.l "want_last" := by
        rw [h29 "want_last" (by decide) (by decide) (by decide), hwl]
      have hno29 : c29.l "nmout" = c.l "nmout" := by rw [h29 "nmout" (by decide) (by decide) (by decide), hno]
      have hlo29 : c29.l "nlout" = c.l "nlout" := by rw [h29 "nlout" (by decide) (by decide) (by decide), hlo]
      have hid29' : c29.id = c.id := by rw [hid29]
      have key : (run componentL 8 (g, c29, t29)).2.1.pc = 48 ∧ (run componentL 8 (g, c29, t29)).2.1.id = c.id ∧
          ((run componentL 8 (g, c29, t29)).1, (run componentL 8 (g, c29, t29)).2.1.l "wk") =
            compSpec g (c.l "ws") (c.l "cur") (c.l "want_last") (c.l "nmout") (c.l "nlout") k m ∧
          (run componentL 8 (g, c29, t29)).2.2 = t29 := by
        by_cases he : g "pbyte" (p + k + m) = 0 <;> by_cases hw : c.l "want_last" = 0 <;>
          by_cases hd : g "isdir" (c.l "cur") = 0 <;>
          (runs [componentL, hpc29, hpb29, hpp29, hpq29, hq29, hpl29, hws29, hcur29, hwl29, hno29, hlo29, hid29',
             wsComp, wsLen, wsEnd, wsP, nmOut, nlOut, NUL, PATH_END, PATH_NOTDIR, PATH_LAST, PATH_STEP,
             compSpec, hp, hB, hlong, he, hw, hd])
      refine ⟨_, _, _,
        finish (run_trans e2 (run_trans e2b (run_trans hr1 (run_trans e3 (run_trans hr2 rfl)))))
          (by rw [key.1]; rfl) (by omega), key.1, key.2.1, key.2.2.1, fun b hb => ?_⟩
      rw [key.2.2.2] at hb
      rcases htr29 b hb with h | h
      · rcases htr15 b h with h | h
        · simp at h; omega
        · omega
      · omega

/-- `path_component` alone on a CPU, at a path whose next component is
`k` bytes followed by `m` slashes: it answers `compSpec`, changes no
local but its own, and reads only bytes of the string, up to the one
after those slashes. -/
theorem component_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (k m : Nat)
    (hk : ∀ j, j < k → g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 0 ∧ g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 47)
    (hk' : g "pbyte" (g "ws_p" (c.l "ws") + k) = 0 ∨ g "pbyte" (g "ws_p" (c.l "ws") + k) = 47)
    (hm : ∀ j, j < m → g "pbyte" (g "ws_p" (c.l "ws") + k + j) = 47)
    (hm' : g "pbyte" (g "ws_p" (c.l "ws") + k + m) ≠ 47) :
    ∃ g' c' t', run componentP (4 * k + 4 * m + 30) (g, c, []) = (g', c', t') ∧
      c'.pc = 48 ∧ c'.id = c.id ∧
      (g', c'.l "wk") = compSpec g (c.l "ws") (c.l "cur") (c.l "want_last") (c.l "nmout") (c.l "nlout") k m ∧
      (∀ x, x ∉ scratch → c'.l x = c.l x) ∧
      (∀ b, b ∈ t' → g "ws_p" (c.l "ws") ≤ b ∧ b ≤ g "ws_p" (c.l "ws") + k + m) := by
  obtain ⟨g', c', t', hr, h1, h2, h3, h4⟩ := component_core g c hpc k m hk hk' hm hm'
  refine ⟨g', c', t', hr, h1, h2, h3, fun x hx => ?_, h4⟩
  have := (run_frame component_writes (4 * k + 4 * m + 30) (g, c, [])).2 x hx
  rw [← componentP_eq, hr] at this; exact this

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Path.component_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms component_run

/-- info: 'Files.Path.begin_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms begin_run

end Files.Path
