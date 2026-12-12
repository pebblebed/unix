-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lp

/-!
# scheduler/whole4_ly.lean

What thread ids the list words hold, of the loop with lenders
beside it (Linear PEB-1171): the typing of
scheduler/whole4_lp.lean made an invariant of the joined system
(scheduler/whole4_la.lean), for any predicate on thread ids that is
true of 0 and never becomes false. `typed_jreach` is of every
reachable state. Its two uses (a prepared context; no idle thread)
are scheduler/whole4_lz.lean's.

It does not say the lists are lists. It says what VALUES the list
words, the wake words, three per-CPU words and certain locals can
hold, which needs no more than that every instruction of the two
listings copies thread ids from typed places to typed places.

## The predicate

`P x τ`, of a state and a thread id, with three hypotheses, each in
the form the theorem takes it:

    P0     `P x 0` in every state
    mono   `P x τ`, `x` reachable and `JStep x y` give `P y τ`
    src    at pc 28 (the wake's `ctxinit`), `P` holds of the
           woken thread in the state after the step

## The typed places (decided, not prose)

Words: `wty` (whole4_lp.lean): qhead, qtail, qnext, qprev, whead
are S; wnext is W; current, prev, next are C at the CPU's number;
and `qof[τ] ≠ 0 → P τ`.

Locals of the loop, `envW` (every other local, at every pc, U):

    t      S   29..39, 76..79     the woken thread, context made
    et     S   35..73, 95..133, 247..285   an enqueue's thread
    el     S   68..69, 128..129, 280..281  the tail it read
    wp     S   79                 the wake list's old head
    wr     S   84..87             a drain's remainder
    wc     S   86, 88..138        a drain's cursor
    wn     W   91..93             its link, perhaps pending
           S   94..135            its link, not pending
    next   S   163..221           the pick's thread
           C   222..231           that, or the CPU's idle thread
    nx     S   188..190           the pick's new head
    cur    C   20..231            `current[k]`
    p      C   238..242           `prev[k]`
           S   244..289           that, known not the idle thread
    n      C   240..290           `next[k]`

Locals of a lender, `envR`:

    t      S   94..145   past the look under the lock
    pv     S   116..124  the thread before, read from `qprev[t]`
    nx     S   117..124  the thread after, read from `qnext[t]`
    tl     S   133..134  the tail it read

NOT TYPED, and free to hold anything: a `choose`'s result; every
local after a switch until it is loaded again; the loop's `t`
before its context is made; and THE LENDER'S `t` FROM ITS CHOICE
(pcs 3, 4: a number from 1 to 64, an idle thread's included) UP TO
THE LOOK UNDER THE LOCK. The lender's unlocked read of `qof[t]` at
74 types nothing: whatever it returns, `t` stays untyped through
75..92. What types `t` is the second read, at 87 with the queue's
lock held, and the test at 88: the value read was `qof[t]` at that
instant; if it is `q + 1` it is not 0, and a thread whose `qof` is
not 0 has P (the store's clause, which only an enqueue's exchange
at its own typed thread can make true of a new thread). So `t` is
S from 94, and the lender writes `t` into a list word only at 130,
134, 135.

## The tables, and every edge taken by hand

`tyW_tbl`: `tyChk envW` of all 299 pcs of the loop's listing but
six. `tyR_tbl`: `tyChk envR` of every pc of the lender's path
(3..6, 63..71, 74..149) but 88 and the four pcs no branch targets
(78, 93, 102, 112, which `LPath` excludes). By hand:

    loop 4     `current[me] := self`: `self` is untyped; it is the
               CPU's number plus one (whole4_lw.lean), a C value
    loop 28    `ctxinit t`: the source; `src` types `t` after it
    loop 91    the drain's test of the link: not pending types
               `wn` S (the branch refines W)
    loop 221   `next := idl`: `idl` is untyped; it is the CPU's
               number plus one, a C value
    loop 231   the switch: every local is another context's;
               nothing is typed at 232 or at 0
    loop 241   `p == idl`: not the idle thread types `p` S (the
               branch refines C)
    lender 87  the read under the lock: sets the clause `look`
               (at 88, `on ≠ 0 → P t`); the checker passes it, the
               clause is by hand
    lender 88  the test: `on = q + 1` types `t` S
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The environments -/

private def rg (lo hi p : Nat) : Bool := lo ≤ p && p ≤ hi

/-- The loop's tracked locals. -/
def LW : List String := ["t", "et", "el", "wp", "wr", "wc", "wn", "next", "nx", "cur", "p", "n"]

/-- The loop's typing of its locals, by pc. -/
def envW (p : Nat) (x : String) : Ty :=
  match x with
  | "t" => if rg 29 39 p || rg 76 79 p then .S else .U
  | "et" => if rg 35 73 p || rg 95 133 p || rg 247 285 p then .S else .U
  | "el" => if rg 68 69 p || rg 128 129 p || rg 280 281 p then .S else .U
  | "wp" => if p == 79 then .S else .U
  | "wr" => if rg 84 87 p then .S else .U
  | "wc" => if p == 86 || rg 88 138 p then .S else .U
  | "wn" => if rg 91 93 p then .W else if rg 94 135 p then .S else .U
  | "next" => if rg 163 221 p then .S else if rg 222 231 p then .C else .U
  | "nx" => if rg 188 190 p then .S else .U
  | "cur" => if rg 20 231 p then .C else .U
  | "p" => if rg 238 242 p then .C else if rg 244 289 p then .S else .U
  | "n" => if rg 240 290 p then .C else .U
  | _ => .U

/-- A lender's tracked locals. -/
def LR : List String := ["t", "pv", "nx", "tl"]

/-- A lender's typing of its locals, by pc. -/
def envR (p : Nat) (x : String) : Ty :=
  match x with
  | "t" => if rg 94 145 p then .S else .U
  | "pv" => if rg 116 124 p then .S else .U
  | "nx" => if rg 117 124 p then .S else .U
  | "tl" => if rg 133 134 p then .S else .U
  | _ => .U

theorem envW_out : ∀ p y, y ∉ LW → envW p y = .U := by
  intro p y hy
  unfold envW
  split <;> first | rfl | (simp [LW] at hy)

theorem envR_out : ∀ p y, y ∉ LR → envR p y = .U := by
  intro p y hy
  unfold envR
  split <;> first | rfl | (simp [LR] at hy)

theorem envW_U {p : Nat} (hp : (LW.all fun y => envW p y == .U) = true) (y : String) :
    envW p y = .U := by
  by_cases hy : y ∈ LW
  · have := List.all_eq_true.1 hp y hy; simpa using this
  · exact envW_out p y hy

theorem envR_U {p : Nat} (hp : (LR.all fun y => envR p y == .U) = true) (y : String) :
    envR p y = .U := by
  by_cases hy : y ∈ LR
  · have := List.all_eq_true.1 hp y hy; simpa using this
  · exact envR_out p y hy

theorem envW_et {p : Nat}
    (h : (35 ≤ p ∧ p ≤ 73) ∨ (95 ≤ p ∧ p ≤ 133) ∨ (247 ≤ p ∧ p ≤ 285)) : envW p "et" = .S := by
  have : (rg 35 73 p || rg 95 133 p || rg 247 285 p) = true := by
    simp only [rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [envW, this]

theorem envW_next {p : Nat} (h : 163 ≤ p ∧ p ≤ 221) : envW p "next" = .S := by
  have : rg 163 221 p = true := by
    simp only [rg, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [envW, this]

theorem envW_nextC {p : Nat} (h : 222 ≤ p ∧ p ≤ 231) : envW p "next" = .C := by
  have h1 : rg 163 221 p = false := by
    simp only [rg, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : rg 222 231 p = true := by
    simp only [rg, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [envW, h1, h2]

theorem envW_p {p : Nat} (h : 244 ≤ p ∧ p ≤ 289) : envW p "p" = .S := by
  have h1 : rg 238 242 p = false := by
    simp only [rg, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : rg 244 289 p = true := by
    simp only [rg, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [envW, h1, h2]

theorem envR_t {p : Nat} (h : 94 ≤ p ∧ p ≤ 145) : envR p "t" = .S := by
  have : rg 94 145 p = true := by
    simp only [rg, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [envR, this]

/-- A local the step does not assign keeps a type its successor
allows. -/
theorem flow_keep {Γ : Nat → String → Ty} {L : List String}
    (hΓ : ∀ p y, y ∉ L → Γ p y = .U) {p q : Nat} {skip : Option String}
    (hf : flowOK Γ L p q skip = true) {Pp : Nat → Prop} {i : Nat} {l : String → Nat}
    (hl : ∀ y, (Γ p y).holds Pp i (l y)) (y : String) (hy : skip ≠ some y) :
    (Γ q y).holds Pp i (l y) := by
  by_cases hy' : y ∈ L
  · simp only [flowOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf y hy' with e | e
    · exact absurd e hy
    · exact Ty.holds_le e (hl y)
  · rw [hΓ _ y hy']; trivial

/-! ## The tables -/

/-- The loop's pcs taken by hand. -/
def wEdge : List Nat := [4, 28, 91, 221, 231, 241]

theorem tyW_tbl : allPcs prog 299 wEdge.contains (tyChk envW LW meR) = true := by decide +kernel

/-- The lender's pcs no branch targets. -/
def rDead (p : Nat) : Bool := p == 78 || p == 93 || p == 102 || p == 112

theorem tyR_tbl :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p || p == 88 || rDead p)
      (tyChk envR LR (fun _ => false)) = true := by decide +kernel

/-- Only 87 steps to 88. -/
theorem to88_tbl :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p || p == 87)
      (fun p i => i.plain && (i.succs p).all (fun q => q != 88)) = true := by decide +kernel

/-! ## The invariant -/

/-- Every typed place of the joined state holds a value of its type,
for the predicate `Pp` on thread ids. -/
structure Typed (Pp : Nat → Prop) (x : Joint n m) : Prop where
  loop : ∀ k, LocalsTyped Pp envW (x.p.cpu k)
  lend : ∀ j, LocalsTyped Pp envR (x.ag j)
  /-- A lender that has just read `qof[t]` under the lock. -/
  look : ∀ j, (x.ag j).pc = 88 → (x.ag j).l "on" ≠ 0 → Pp ((x.ag j).l "t")
  words : WordsTyped Pp x.p.g

theorem Typed.mono {Pp Qp : Nat → Prop} {x : Joint n m} (h : Typed Pp x)
    (hPQ : ∀ τ, Pp τ → Qp τ) : Typed Qp x :=
  ⟨fun k y => Ty.holds_mono hPQ (h.loop k y), fun j y => Ty.holds_mono hPQ (h.lend j y),
   fun j hp hne => hPQ _ (h.look j hp hne),
   ⟨fun w i => Ty.holds_mono hPQ (h.words.1 w i), fun τ hne => hPQ _ (h.words.2 τ hne)⟩⟩

/-! ## A step of the loop -/

private theorem wstep_main {Pp : Nat → Prop} (P0 : Pp 0) {s : Sys n} {k : Fin n}
    (hl : LocalsTyped Pp envW (s.cpu k)) (hw : WordsTyped Pp s.g) (own : OwnWords s)
    (hs : SavedAt s) (v : Nat) (hsrc : (s.cpu k).pc = 28 → Pp ((s.cpu k).l "t")) :
    LocalsTyped Pp envW ((step prog s k v).cpu k) ∧ WordsTyped Pp (step prog s k v).g := by
  have ho := own k
  by_cases bound : (s.cpu k).pc < 299
  · by_cases ex : wEdge.contains (s.cpu k).pc = true
    · simp only [wEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
      have hl' : ∀ y, (envW (s.cpu k).pc y).holds Pp (s.cpu k).id ((s.cpu k).l y) := hl
      rcases ex with hp | hp | hp | hp | hp | hp
      · -- 4: current[me] := self
        have e1 := ho.me (by rw [hp]; decide)
        have e2 := ho.self (by rw [hp]; decide)
        step_simp hp prog_eq with [progL]
        refine ⟨fun y => ?_, set_typed hw ?_ (fun e => by simp at e)⟩
        · simp only [upd_same]
          rw [envW_U (p := 4 + 1) (by decide)]; trivial
        · rw [e1, e2]; exact Or.inr rfl
      · -- 28: ctxinit t
        rw [hp] at hl'
        step_simp hp prog_eq with [progL]
        refine ⟨fun y => ?_, hw⟩
        simp only [upd_same]
        by_cases e : y = "t"
        · subst e
          have : envW (28 + 1) "t" = .S := by decide
          rw [this]; exact hsrc hp
        · exact flow_keep envW_out (p := 28) (q := 28 + 1) (skip := some "t") (by decide) hl' y
            (fun h => e (Option.some.inj h).symm)
      · -- 91: the drain's test of the link
        rw [hp] at hl'
        have hwn := hl' "wn"
        step_simp hp prog_eq with [progL]
        refine ⟨fun y => ?_, hw⟩
        simp only [upd_same]
        by_cases hc : (s.cpu k).l "wn" = 65
        · simp only [hc, beq_self_eq_true, ite_true]
          exact flow_keep envW_out (p := 91) (q := 91 + 1) (skip := none) (by decide) hl' y
            (by simp)
        · have hne : ((s.cpu k).l "wn" == 65) = false := by simpa using hc
          simp only [hne, Bool.false_eq_true, ite_false]
          by_cases e : y = "wn"
          · subst e
            have : envW 94 "wn" = .S := by decide
            rw [this]
            rcases hwn with h | h
            · exact h
            · exact absurd h hc
          · exact flow_keep envW_out (p := 91) (q := 94) (skip := some "wn") (by decide) hl' y
              (fun h => e (Option.some.inj h).symm)
      · -- 221: next := idl
        rw [hp] at hl'
        have e1 := ho.idl (by rw [hp]; decide)
        step_simp hp prog_eq with [progL]
        refine ⟨fun y => ?_, hw⟩
        simp only [upd_same, upd_apply]
        by_cases e : y = "next"
        · subst e
          have : envW (221 + 1) "next" = .C := by decide
          rw [this]; simp only [↓reduceIte]; exact Or.inr e1
        · simp only [e, ↓reduceIte]
          exact flow_keep envW_out (p := 221) (q := 221 + 1) (skip := some "next") (by decide)
            hl' y (fun h => e (Option.some.inj h).symm)
      · -- 231: the switch
        have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
          rw [hp]; exact entry_is.1
        have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
          have := savedAt_step hs k v ((s.cpu k).l "next")
          simpa [step, hsw, Expr.eval] using this
        have hg : (step prog s k v).g = s.g := by simp only [step, hsw]
        refine ⟨fun y => ?_, by rw [hg]; exact hw⟩
        rcases hpc with e | e <;> rw [e]
        · rw [envW_U (p := 0) (by decide)]; trivial
        · rw [envW_U (p := ENTRY) (by decide)]; trivial
      · -- 241: p == idl
        rw [hp] at hl'
        have hpp := hl' "p"
        have e1 := ho.idl (by rw [hp]; decide)
        step_simp hp prog_eq with [progL]
        refine ⟨fun y => ?_, hw⟩
        simp only [upd_same]
        by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"
        · simp only [hc, beq_self_eq_true, ite_true]
          exact flow_keep envW_out (p := 241) (q := 241 + 1) (skip := none) (by decide) hl' y
            (by simp)
        · have hne : ((s.cpu k).l "p" == (s.cpu k).l "idl") = false := by simpa using hc
          simp only [hne, Bool.false_eq_true, ite_false]
          by_cases e : y = "p"
          · subst e
            have : envW 244 "p" = .S := by decide
            rw [this]
            rcases hpp with h | h
            · exact h
            · exact absurd (h.trans e1.symm) hc
          · exact flow_keep envW_out (p := 241) (q := 244) (skip := some "p") (by decide) hl' y
              (fun h => e (Option.some.inj h).symm)
    · obtain ⟨i, hi, chk⟩ := allPcs_get tyW_tbl bound (by simpa using ex)
      have pl : i.plain = true := by
        unfold tyChk at chk; simp only [Bool.and_eq_true] at chk; exact chk.1.1
      have e := step_plain (v := v) hi pl
      rw [e]
      simp only [upd_same]
      exact ty_exec P0 envW_out chk ho.me s.g v hl hw
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact ⟨hl, hw⟩

/-- **A step of the loop keeps the typing**, for a fixed predicate
true of 0 and, at the wake's `ctxinit`, of the woken thread. -/
theorem Typed.pstep {Pp : Nat → Prop} (P0 : Pp 0) {x : Joint n m} (h : Typed Pp x)
    (own : OwnWords x.p) (hs : SavedAt x.p) (k : Fin n) (v : Nat)
    (hsrc : (x.p.cpu k).pc = 28 → Pp ((x.p.cpu k).l "t")) :
    Typed Pp { x with p := step prog x.p k v } := by
  obtain ⟨m1, m2⟩ := wstep_main P0 (h.loop k) h.words own hs v hsrc
  refine ⟨fun j => ?_, h.lend, h.look, m2⟩
  by_cases hj : j = k
  · subst hj; exact m1
  · show LocalsTyped Pp envW ((step prog x.p k v).cpu j)
    rw [step_cpu_other prog x.p k j v hj]; exact h.loop j

/-! ## A step of a lender -/

private theorem rstep_main {Pp : Nat → Prop} (P0 : Pp 0) {s : Sys m} {j : Fin m}
    (hl : LocalsTyped Pp envR (s.cpu j)) (hw : WordsTyped Pp s.g)
    (look : (s.cpu j).pc = 88 → (s.cpu j).l "on" ≠ 0 → Pp ((s.cpu j).l "t")) (v : Nat)
    (hp : LPath (s.cpu j)) :
    LocalsTyped Pp envR ((step RunQueue3.prog s j v).cpu j) ∧
    WordsTyped Pp (step RunQueue3.prog s j v).g ∧
    (((step RunQueue3.prog s j v).cpu j).pc = 88 →
      ((step RunQueue3.prog s j v).cpu j).l "on" ≠ 0 →
      Pp (((step RunQueue3.prog s j v).cpu j).l "t")) := by
  have hb := lpath_pc hp
  have hl' : ∀ y, (envR (s.cpu j).pc y).holds Pp (s.cpu j).id ((s.cpu j).l y) := hl
  by_cases h88 : (s.cpu j).pc = 88
  · -- the test under the lock
    rw [h88] at hl'
    have lk := look h88
    step_simp h88 RunQueue3.prog_eq
    simp only [upd_same]
    by_cases hc : (s.cpu j).l "on" = (s.cpu j).l "q" + 1
    · have hne : ((s.cpu j).l "on" != (s.cpu j).l "q" + 1) = false := by simp [hc]
      simp only [hne, Bool.false_eq_true, ite_false]
      refine ⟨fun y => ?_, hw, fun h => by simp at h⟩
      by_cases e : y = "t"
      · subst e
        have : envR 94 "t" = .S := by decide
        rw [this]; exact lk (by omega)
      · exact flow_keep envR_out (p := 88) (q := 94) (skip := some "t") (by decide) hl' y
          (fun h => e (Option.some.inj h).symm)
    · have hne : ((s.cpu j).l "on" != (s.cpu j).l "q" + 1) = true := by simp [hc]
      simp only [hne, ite_true]
      refine ⟨fun y => ?_, hw, fun h => by simp at h⟩
      exact flow_keep envR_out (p := 88) (q := 88 + 1) (skip := none) (by decide) hl' y (by simp)
  · have hd : rDead (s.cpu j).pc = false := by
      unfold LPath at hp
      simp only [rDead, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      omega
    obtain ⟨i, hi, chk⟩ := allPcs_get tyR_tbl hb.2 (by simp [hb.1, h88, hd])
    have pl : i.plain = true := by
      unfold tyChk at chk; simp only [Bool.and_eq_true] at chk; exact chk.1.1
    have m := ty_exec P0 envR_out chk (fun h => by cases h) s.g v hl hw
    have e := step_plain (v := v) hi pl
    by_cases h87 : (s.cpu j).pc = 87
    · -- the read under the lock
      refine ⟨by rw [e]; simp only [upd_same]; exact m.1, by rw [e]; exact m.2, ?_⟩
      step_simp h87 RunQueue3.prog_eq
      simp only [upd_same, upd_apply]
      intro _ hne
      simp only [↓reduceIte, show ("t" : String) ≠ "on" by decide] at hne ⊢
      exact hw.2 _ hne
    · obtain ⟨i', hi', chk'⟩ := allPcs_get to88_tbl hb.2 (by simp [hb.1, h87])
      rw [hi] at hi'; cases hi'
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at chk'
      refine ⟨by rw [e]; simp only [upd_same]; exact m.1, by rw [e]; exact m.2, fun h => ?_⟩
      exact absurd h (chk'.2 _ (step_pc_succs (v := v) hi pl))

/-- **A lender's step keeps the typing.** -/
theorem Typed.lstep {Pp : Nat → Prop} (P0 : Pp 0) {x : Joint n m} (h : Typed Pp x) (j : Fin m)
    (v : Nat) (hp : LPath (x.ag j)) : Typed Pp (lstep x j v) := by
  obtain ⟨m1, m2, m3⟩ :=
    rstep_main (s := x.sa) P0 (h.lend j) h.words (h.look j) v hp
  refine ⟨h.loop, fun i => ?_, fun i => ?_, m2⟩
  · by_cases hi : i = j
    · subst hi; exact m1
    · show LocalsTyped Pp envR ((step RunQueue3.prog x.sa j v).cpu i)
      rw [step_cpu_other RunQueue3.prog x.sa j i v hi]; exact h.lend i
  · by_cases hi : i = j
    · subst hi; exact m3
    · have e : (Scheduler.Whole4.lstep x j v).ag i = x.ag i :=
        step_cpu_other RunQueue3.prog x.sa j i v hi
      rw [e]; exact h.look i

/-- **A lender's next call keeps it**: nothing is typed at 3. -/
theorem Typed.lcall {Pp : Nat → Prop} {x : Joint n m} (h : Typed Pp x) (j : Fin m) :
    Typed Pp (lcall x j) := by
  refine ⟨h.loop, fun i => ?_, fun i => ?_, h.words⟩
  · by_cases hi : i = j
    · subst hi
      intro y
      simp only [Scheduler.Whole4.lcall, upd_same]
      rw [envR_U (p := 3) (by decide)]; trivial
    · simp only [Scheduler.Whole4.lcall, upd_ne _ _ _ _ hi]; exact h.lend i
  · by_cases hi : i = j
    · subst hi; simp [Scheduler.Whole4.lcall]
    · simp only [Scheduler.Whole4.lcall, upd_ne _ _ _ _ hi]; exact h.look i

/-! ## Every reachable state -/

/-- **Every typed place of every reachable state holds a value of
its type**, for a predicate that is true of 0, never becomes false,
and holds of a woken thread once its context is made. -/
theorem typed_jreach {P : Joint n m → Nat → Prop} (P0 : ∀ x, P x 0)
    (mono : ∀ x y τ, JReach x → JStep x y → P x τ → P y τ)
    (src : ∀ x k v, JReach x → (x.p.cpu k).pc = 28 →
      P { x with p := step prog x.p k v } ((x.p.cpu k).l "t"))
    {x : Joint n m} (h : JReach x) : Typed (P x) x := by
  induction h with
  | init =>
    refine ⟨fun k y => ?_, fun j y => ?_, fun j hp => ?_, ⟨fun w i => ?_, fun τ hne => ?_⟩⟩
    · show (envW 0 y).holds _ _ _
      rw [envW_U (p := 0) (by decide)]; trivial
    · show (envR 3 y).holds _ _ _
      rw [envR_U (p := 3) (by decide)]; trivial
    · simp [jinit] at hp
    · exact Ty.holds_zero (P0 _) _ _
    · exact absurd rfl hne
  | step hr hs ih =>
    have ih' := ih.mono (fun τ => mono _ _ τ hr hs)
    obtain ⟨_, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v => exact ih'.pstep (P0 _) (own_jreach hr) saved k v (src _ k v hr)
    | lender j v _ => exact ih'.lstep (P0 _) j v (lpath_reach hr j)
    | call j _ => exact ih'.lcall j

/-- info: 'Scheduler.Whole4.typed_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms typed_jreach

end Scheduler.Whole4
