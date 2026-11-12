-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/pack.lean

The four places where the file layer's core writes kernel memory at
an offset it computes, each a function of its own, emitted as
files/pack.c:

* `dirent_pack`: one `linux_dirent64` record into the caller's chunk
  of `n` bytes at `done`, if it fits; the record's length, or zero.
  `dir_readdir` (files/vfs.c) calls it once per entry.
* `path_prepend`: a name and the slash before it, before `end` in a
  buffer of PATH_MAX_KERNEL bytes that is filled from its end; the
  new `end`, or UINT64_MAX when the name does not fit.
* `path_root`: the slash of a path that has no component.
* `path_out`: the finished path, from `end` to the buffer's end, into
  the caller's `n` bytes; its length with the NUL, or zero when `n`
  is too few.
  `vfs_path_of` calls these three.

And three pieces of arithmetic that are not writes: `span_len`, how
many of `n` bytes a read at `off` of an object of `size` bytes may
take (files/initramfs.c's read copies that many from the archive);
`clamp_len`, `n` cut to a bound (files/calls.c's getcwd cuts the
caller's size to its scratch area's); and `seek_pos`, a file
position moved by a signed offset, or UINT64_MAX when the result is
negative or past INT64_MAX. It is written without a sum or a
difference that can wrap, so the model's numbers are the C's.

Each is sequential and is proved as its statement (model/Seq.lean): a
run exists from every state of the precondition, and a run that
exists is one in which no index left its array (`B`), so "the record
is inside the chunk" and "the path is inside the buffer" are the
theorems' existence half. The chunk is `cb` by bytes and, for the
record's four fields, `d_ino`, `d_off`, `d_reclen`, `d_type` by the
offset of the record: a field of w bytes at offset o of a record at
`done` is in bounds when `done + o + w` is at most `n`, which is its
array's bound here.

A value is a natural number in the model and 64 bits in the C; the
preconditions (`done` at most `n`, a name at most NAME_MAX, `end` at
most PATH_MAX_KERNEL) keep every sum these functions form below
`n + 2 * NAME_MAX`, so the theorems are of the C for any `n` a chunk
can have.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pack
open Model Model.Seq

def v (x : String) : Expr := .var x

def SLASH : Expr := .sym "'/'" 47
def PMAX : Expr := .sym "PATH_MAX_KERNEL" 256
def NOFIT : Expr := .sym "UINT64_MAX" 18446744073709551615

def cb (i : Expr) : Ref := Ref.at "cb" i
def nm (i : Expr) : Ref := Ref.at "nm" i
def tb (i : Expr) : Ref := Ref.at "tb" i
def ob (i : Expr) : Ref := Ref.at "ob" i

/-- The arrays and their sizes. -/
def B : Bounds := fun name l =>
  if name = "cb" then some (l "n")
  else if name = "d_ino" then some (l "n" - 7)
  else if name = "d_off" then some (l "n" - 15)
  else if name = "d_reclen" then some (l "n" - 17)
  else if name = "d_type" then some (l "n" - 18)
  else if name = "nm" then some (l "namelen")
  else if name = "tb" then some 256
  else if name = "ob" then some (l "n")
  else none

/-! ## dirent_pack -/

/-- The record's bytes, zeroed. -/
def zeroW : Stmt :=
  .«while» (.lt (v "i") (v "rl"))
    (.seq (.store (cb (.add (v "done") (v "i"))) (.lit 0)) (.assign "i" (.add (v "i") (.lit 1))))

/-- The four fields. -/
def fieldsS : Stmt :=
  .seq (.store (Ref.at "d_ino" (v "done")) (v "ino"))
  (.seq (.store (Ref.at "d_off" (v "done")) (v "off"))
  (.seq (.store (Ref.at "d_reclen" (v "done")) (v "rl"))
  (.seq (.store (Ref.at "d_type" (v "done")) (v "type")) (.assign "i" (.lit 0)))))

/-- The name. -/
def nameW : Stmt :=
  .«while» (.lt (v "i") (v "namelen"))
    (.seq (.load "b" (nm (v "i")))
    (.seq (.store (cb (.add (.add (v "done") (.lit 19)) (v "i"))) (v "b"))
          (.assign "i" (.add (v "i") (.lit 1)))))

def nulS : Stmt := .store (cb (.add (.add (v "done") (.lit 19)) (v "namelen"))) (.lit 0)

def fitS : Stmt := .seq (.assign "i" (.lit 0)) (.seq zeroW (.seq fieldsS (.seq nameW nulS)))

/-- `rl = dirent_pack(buf, done, n, ino, off, type, name, namelen)`. The
length is the header's nineteen bytes, the name and its NUL, rounded
up to eight. -/
def direntPackS : Stmt :=
  .seq (.assign "rl" (.sub (.add (v "namelen") (.lit 27)) (.mod (.add (v "namelen") (.lit 27)) (.lit 8))))
    (.ite (.lt (v "n") (.add (v "done") (v "rl"))) (.assign "rl" (.lit 0)) fitS)

/-- A record's length for a name of `k` bytes. -/
def reclen (k : Nat) : Nat := k + 27 - (k + 27) % 8

variable {id : Nat}

theorem zero_tr (d n k : Nat) (g0 : Store) (hfit : d + reclen k ≤ n) :
    Tr B id (4 * reclen k + 1)
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
        l "i" = 0)
      zeroW
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm") := by
  have hw := Tr.while (B := B) (id := id) (Nb := 2)
    (I := fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm")
    (V := fun _ l => reclen k - l "i")
    (c := .lt (v "i") (v "rl"))
    (body := .seq (.store (cb (.add (v "done") (v "i"))) (.lit 0)) (.assign "i" (.add (v "i") (.lit 1))))
    (fun vv => (Tr.wp (by
      intro g l ⟨⟨h1, h2, h3, h4, h5⟩, hc, hv⟩
      simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, h4] at hc
      simp only [wp, cb, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, upd_apply]
      refine ⟨by simp; omega, ?_⟩
      simp [Store.set_def, h1, h2, h3, h4, h5]
      refine ⟨?_, by omega⟩
      funext j; simp [← h5])).mono (by decide))
    (reclen k)
  exact (hw.conseq (by omega) (fun g l ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5⟩, by simp [h6]⟩)
    (fun g l h => h.1))

theorem fields_tr (d n k : Nat) (g0 : Store) (hfit : d + reclen k ≤ n) (hk : 20 ≤ reclen k) :
    Tr B id 5
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm")
      fieldsS
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
        l "i" = 0) :=
  (Tr.wp (by
    intro g l ⟨h1, h2, h3, h4, h5⟩
    simp only [fieldsS, wp, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, upd_apply]
    simp [Store.set_def, h1, h2, h3, h4]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    funext j; simp [← h5])).mono (by decide)

theorem name_tr (d n k : Nat) (g0 : Store) (hfit : d + reclen k ≤ n) (hk : k + 20 ≤ reclen k) :
    Tr B id (5 * k + 1)
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
        l "i" = 0)
      nameW
      (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
        ∀ j, j < k → g "cb" (d + 19 + j) = g0 "nm" j) := by
  have hw := Tr.while (B := B) (id := id) (Nb := 3)
    (I := fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
      l "i" ≤ k ∧ ∀ j, j < l "i" → g "cb" (d + 19 + j) = g0 "nm" j)
    (V := fun _ l => k - l "i")
    (c := .lt (v "i") (v "namelen"))
    (body := .seq (.load "b" (nm (v "i")))
      (.seq (.store (cb (.add (.add (v "done") (.lit 19)) (v "i"))) (v "b"))
            (.assign "i" (.add (v "i") (.lit 1)))))
    (fun vv => (Tr.wp (by
      intro g l ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc, hv⟩
      simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, h3] at hc
      simp only [wp, cb, nm, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, h3, upd_apply]
      refine ⟨by simpa using hc, by simp; omega, ?_⟩
      simp [Store.set_def, h1, h2, h3, h4]
      refine ⟨⟨?_, by omega, ?_⟩, by omega⟩
      · funext j; simp [← h5]
      · intro j hj
        by_cases e : j = l "i"
        · subst e; simp [h5]
        · have : j < l "i" := by omega
          simp [e, h7 j this])).mono (by decide))
    k
  exact (hw.conseq (by omega)
    (fun g l ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5, by omega, by intro j hj; omega⟩, by simp [h6]⟩)
    (fun g l ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc⟩ => by
      simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not, h3] at hc
      exact ⟨h1, h2, h3, h4, h5, fun j hj => h7 j (by omega)⟩))

theorem reclen_bounds (k : Nat) : k + 20 ≤ reclen k ∧ reclen k ≤ k + 27 ∧ reclen k % 8 = 0 := by
  unfold reclen; omega

/-- `dirent_pack`: it ends, with every write inside the chunk. A
record that does not fit is not begun; one that fits is `reclen` of
the name long, inside the chunk, and carries the name and its NUL. -/
theorem direntPack_tr (g0 : Store) (l0 : Loc) (hd : l0 "done" ≤ l0 "n") :
    ∃ N, Tr B id N (fun g l => g = g0 ∧ l = l0) direntPackS
      (fun g l =>
        (l0 "n" < l0 "done" + reclen (l0 "namelen") → l "rl" = 0 ∧ g = g0) ∧
        (¬ l0 "n" < l0 "done" + reclen (l0 "namelen") →
          l "rl" = reclen (l0 "namelen") ∧ l0 "done" + l "rl" ≤ l0 "n" ∧
          (∀ j, j < l0 "namelen" → g "cb" (l0 "done" + 19 + j) = g0 "nm" j) ∧
          g "cb" (l0 "done" + 19 + l0 "namelen") = 0)) := by
  obtain ⟨hb1, hb2, _⟩ := reclen_bounds (l0 "namelen")
  by_cases hfit : l0 "n" < l0 "done" + reclen (l0 "namelen")
  · refine ⟨direntPackS.size, Tr.wp (fun g l ⟨hg, hl⟩ => ?_)⟩
    subst hg hl
    simp only [direntPackS, wp, v, Expr.eval, Cond.eval, upd_apply]
    have : l "n" < l "done" + (l "namelen" + 27 - (l "namelen" + 27) % 8) := hfit
    simp [this, reclen, upd_apply]
  · have hfit' : l0 "done" + reclen (l0 "namelen") ≤ l0 "n" := by omega
    let d := l0 "done"; let n := l0 "n"; let k := l0 "namelen"
    have t1 : Tr B id 2 (fun g l => g = g0 ∧ l = l0)
        (.seq (.assign "rl" (.sub (.add (v "namelen") (.lit 27)) (.mod (.add (v "namelen") (.lit 27)) (.lit 8))))
          (.assign "i" (.lit 0)))
        (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
          l "i" = 0) :=
      (Tr.wp (fun g l ⟨hg, hl⟩ => by
        subst hg hl
        simp [wp, v, Expr.eval, upd_apply, reclen, d, n, k])).mono (by decide)
    have t5 : Tr B id 1
        (fun g l => l "done" = d ∧ l "n" = n ∧ l "namelen" = k ∧ l "rl" = reclen k ∧ g "nm" = g0 "nm" ∧
          ∀ j, j < k → g "cb" (d + 19 + j) = g0 "nm" j)
        nulS
        (fun g l => l "rl" = reclen k ∧ (∀ j, j < k → g "cb" (d + 19 + j) = g0 "nm" j) ∧
          g "cb" (d + 19 + k) = 0) :=
      (Tr.wp (fun g l ⟨h1, h2, h3, h4, h5, h6⟩ => by
        simp only [nulS, wp, cb, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, h3]
        refine ⟨by simp; omega, h4, fun j hj => ?_, by simp [Store.set_def]⟩
        have : j ≠ k := by omega
        simp [Store.set_def, this, h6 j hj])).mono (by decide)
    have tail := (zero_tr (id := id) d n k g0 hfit').seq
      ((fields_tr (id := id) d n k g0 hfit' (Nat.le_trans (Nat.le_add_left 20 _) hb1)).seq ((name_tr (id := id) d n k g0 hfit' hb1).seq t5))
    obtain ⟨N2, tail⟩ := (⟨_, tail⟩ : ∃ N2, Tr B id N2 _ _ _)
    refine ⟨1 + (1 + (1 + N2)), fun g l hp => ?_⟩
    -- the first assignment, the test, and the rest from `t1`'s state
    obtain ⟨g1, l1, m1, e1, _, q1⟩ := t1 g l hp
    cases e1 with
    | seq ea eb =>
      cases ea with
      | assign =>
        cases eb with
        | assign =>
          obtain ⟨hg, hl⟩ := hp
          subst hg hl
          obtain ⟨g2, l2, m2, e2, hm2, q2⟩ := tail _ _ q1
          have hc : (Cond.lt (v "n") (.add (v "done") (v "rl"))).eval
              ⟨0, id, upd l "rl" ((Expr.sub (.add (v "namelen") (.lit 27))
                (.mod (.add (v "namelen") (.lit 27)) (.lit 8))).eval ⟨0, id, l⟩)⟩ = false := by
            simp only [Cond.eval, v, Expr.eval, upd_apply, decide_eq_false_iff_not]
            have : ¬ l "n" < l "done" + (l "namelen" + 27 - (l "namelen" + 27) % 8) := hfit
            simpa using this
          refine ⟨g2, l2, 1 + (1 + (1 + m2)), .seq .assign (.iteF hc (.seq .assign e2)),
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hm2 1) 1) 1, ?_⟩
          refine ⟨fun h => absurd h hfit, fun _ => ⟨q2.1, by rw [q2.1]; exact hfit', q2.2.1, q2.2.2⟩⟩

/-! ## path_prepend, path_root, path_out -/

def prependW : Stmt :=
  .«while» (.lt (v "i") (v "namelen"))
    (.seq (.load "b" (nm (v "i")))
    (.seq (.store (tb (.add (v "ne") (v "i"))) (v "b")) (.assign "i" (.add (v "i") (.lit 1)))))

/-- `ne = path_prepend(tmp, end, name, namelen)`. -/
def pathPrependS : Stmt :=
  .ite (.lt (v "end") (.add (v "namelen") (.lit 1))) (.assign "ne" NOFIT)
    (.seq (.seq (.assign "ne" (.sub (v "end") (v "namelen"))) (.assign "i" (.lit 0)))
    (.seq prependW
    (.seq (.assign "ne" (.sub (v "ne") (.lit 1))) (.store (tb (v "ne")) SLASH))))

/-- `path_prepend`: it ends, every write inside the buffer and before
`end`. A name that does not fit is not begun; one that fits is there,
after its slash, and the new `end` is at the slash. -/
theorem pathPrepend_tr (g0 : Store) (l0 : Loc) (he : l0 "end" ≤ 256) :
    ∃ N, Tr B id N (fun g l => g = g0 ∧ l = l0) pathPrependS
      (fun g l =>
        (l0 "end" < l0 "namelen" + 1 → l "ne" = 18446744073709551615 ∧ g = g0) ∧
        (¬ l0 "end" < l0 "namelen" + 1 →
          l "ne" + l0 "namelen" + 1 = l0 "end" ∧ g "tb" (l "ne") = 47 ∧
          (∀ j, j < l0 "namelen" → g "tb" (l "ne" + 1 + j) = g0 "nm" j) ∧
          (∀ j, l0 "end" ≤ j → g "tb" j = g0 "tb" j))) := by
  by_cases hfit : l0 "end" < l0 "namelen" + 1
  · refine ⟨pathPrependS.size, Tr.wp (fun g l ⟨hg, hl⟩ => ?_)⟩
    subst hg hl
    simp only [pathPrependS, wp, v, Expr.eval, Cond.eval, upd_apply]
    simp [hfit, NOFIT, Expr.eval, upd_apply]
  · let e := l0 "end"; let k := l0 "namelen"
    have hk : k + 1 ≤ e := by show l0 "namelen" + 1 ≤ l0 "end"; omega
    have t1 : Tr B id 2 (fun g l => g = g0 ∧ l = l0)
        (.seq (.assign "ne" (.sub (v "end") (v "namelen"))) (.assign "i" (.lit 0)))
        (fun g l => l "namelen" = k ∧ l "ne" = e - k ∧ g "nm" = g0 "nm" ∧ l "i" ≤ k ∧
          (∀ j, j < l "i" → g "tb" (e - k + j) = g0 "nm" j) ∧ (∀ j, e ≤ j → g "tb" j = g0 "tb" j) ∧
          k - l "i" ≤ k) :=
      (Tr.wp (fun g l ⟨hg, hl⟩ => by
        subst hg hl
        simp [wp, v, Expr.eval, upd_apply, e, k])).mono (by decide)
    have hw := Tr.while (B := B) (id := id) (Nb := 3)
      (I := fun g l => l "namelen" = k ∧ l "ne" = e - k ∧ g "nm" = g0 "nm" ∧ l "i" ≤ k ∧
        (∀ j, j < l "i" → g "tb" (e - k + j) = g0 "nm" j) ∧ (∀ j, e ≤ j → g "tb" j = g0 "tb" j))
      (V := fun _ l => k - l "i")
      (c := .lt (v "i") (v "namelen"))
      (body := .seq (.load "b" (nm (v "i")))
        (.seq (.store (tb (.add (v "ne") (v "i"))) (v "b")) (.assign "i" (.add (v "i") (.lit 1)))))
      (fun vv => (Tr.wp (by
        intro g l ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc, hv⟩
        simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, h1] at hc
        simp only [wp, tb, nm, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, upd_apply]
        refine ⟨by simpa using hc, by simp; omega, ?_⟩
        simp [Store.set_def, h1, h2]
        refine ⟨⟨?_, by omega, ?_, ?_⟩, by omega⟩
        · funext j; simp [← h3]
        · intro j hj
          by_cases ej : j = l "i"
          · subst ej; simp [h3]
          · have : j < l "i" := by omega
            have hne : ¬ (e - k + j = e - k + l "i") := by omega
            simp [hne, ej, h5 j this]
        · intro j hj
          have hne : ¬ (j = e - k + l "i") := by omega
          simp [hne, h6 j hj])).mono (by decide))
      k
    have t3 : Tr B id 2
        (fun g l => (l "namelen" = k ∧ l "ne" = e - k ∧ g "nm" = g0 "nm" ∧ l "i" ≤ k ∧
          (∀ j, j < l "i" → g "tb" (e - k + j) = g0 "nm" j) ∧ (∀ j, e ≤ j → g "tb" j = g0 "tb" j)) ∧
          (Cond.lt (v "i") (v "namelen")).eval ⟨0, id, l⟩ = false)
        (.seq (.assign "ne" (.sub (v "ne") (.lit 1))) (.store (tb (v "ne")) SLASH))
        (fun g l => l "ne" + k + 1 = e ∧ g "tb" (l "ne") = 47 ∧
          (∀ j, j < k → g "tb" (l "ne" + 1 + j) = g0 "nm" j) ∧ (∀ j, e ≤ j → g "tb" j = g0 "tb" j)) :=
      (Tr.wp (fun g l ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc⟩ => by
        simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not, h1] at hc
        have hi : l "i" = k := by omega
        simp only [wp, tb, v, SLASH, Ref.at, Ref.eval, Expr.eval, inB, B, h2, upd_apply]
        refine ⟨by simp; omega, ?_⟩
        simp [Store.set_def]
        refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
        · have hne : ¬ (e - k + j = e - k - 1) := by omega
          have h5' := h5 j (by omega)
          have : e - k - 1 + 1 + j = e - k + j := by omega
          simp [hne, this, h5']
        · have hne : ¬ (j = e - k - 1) := by omega
          simp [hne, h6 j hj])).mono (by decide)
    have all := t1.seq (((hw).pre (fun g l h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2⟩)).seq t3)
    obtain ⟨N2, all⟩ := (⟨_, all⟩ : ∃ N2, Tr B id N2 _ _ _)
    refine ⟨1 + N2, fun g l hp => ?_⟩
    obtain ⟨g2, l2, m2, e2, hm2, q2⟩ := all g l hp
    obtain ⟨hg, hl⟩ := hp
    subst hg hl
    have hc : (Cond.lt (v "end") (.add (v "namelen") (.lit 1))).eval ⟨0, id, l⟩ = false := by
      simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not]; exact hfit
    exact ⟨g2, l2, 1 + m2, .iteF hc e2, Nat.add_le_add_left hm2 1,
      fun h => absurd h hfit, fun _ => q2⟩

/-- `ne = path_root(tmp, end)`: a path with no component is "/". -/
def pathRootS : Stmt :=
  .seq (.load "b" (tb (v "end")))
    (.ite (.and (.eq (v "b") (.lit 0)) (.lt (.lit 0) (v "end")))
      (.seq (.assign "ne" (.sub (v "end") (.lit 1))) (.store (tb (v "ne")) SLASH))
      (.assign "ne" (v "end")))

/-- `path_root`: it ends, reading and writing inside the buffer; the
new `end` is `end` or the byte before it. -/
theorem pathRoot_tr (l0 : Loc) (he : l0 "end" < 256) :
    Tr B id pathRootS.size (fun _ l => l = l0) pathRootS
      (fun _ l => l "ne" = l0 "end" ∨ (0 < l0 "end" ∧ l "ne" = l0 "end" - 1)) :=
  Tr.wp (fun g l hl => by
    subst hl
    simp only [pathRootS, wp, tb, v, SLASH, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply]
    refine ⟨by simpa using he, fun hc => ?_, fun _ => by simp⟩
    simp [upd_apply] at hc
    refine ⟨by simp; omega, ?_⟩
    simp; exact .inr hc.2)

def outW : Stmt :=
  .«while» (.lt (v "i") (v "len"))
    (.seq (.load "b" (tb (.add (v "end") (v "i"))))
    (.seq (.store (ob (v "i")) (v "b")) (.assign "i" (.add (v "i") (.lit 1)))))

/-- `len = path_out(buf, n, tmp, end)`. -/
def pathOutS : Stmt :=
  .seq (.assign "len" (.sub PMAX (v "end")))
    (.ite (.lt (v "n") (v "len")) (.assign "len" (.lit 0)) (.seq (.assign "i" (.lit 0)) outW))

/-- `path_out`: it ends, every read inside the buffer and every write
inside the caller's `n` bytes; what is copied is the buffer from
`end` to its end. -/
theorem pathOut_tr (g0 : Store) (l0 : Loc) (he : l0 "end" ≤ 256) :
    ∃ N, Tr B id N (fun g l => g = g0 ∧ l = l0) pathOutS
      (fun g l =>
        (l0 "n" < 256 - l0 "end" → l "len" = 0 ∧ g = g0) ∧
        (¬ l0 "n" < 256 - l0 "end" →
          l "len" = 256 - l0 "end" ∧ ∀ j, j < 256 - l0 "end" → g "ob" j = g0 "tb" (l0 "end" + j))) := by
  by_cases hfit : l0 "n" < 256 - l0 "end"
  · refine ⟨pathOutS.size, Tr.wp (fun g l ⟨hg, hl⟩ => ?_)⟩
    subst hg hl
    simp only [pathOutS, wp, v, PMAX, Expr.eval, Cond.eval, upd_apply]
    simp [hfit, upd_apply]
  · let e := l0 "end"; let n := l0 "n"; let k := 256 - l0 "end"
    have hn : k ≤ n := by show 256 - l0 "end" ≤ l0 "n"; omega
    have t1 : Tr B id 1
        (fun g l => g = g0 ∧ l = upd l0 "len" k)
        (.assign "i" (.lit 0))
        (fun g l => l "n" = n ∧ l "end" = e ∧ l "len" = k ∧ g "tb" = g0 "tb" ∧ l "i" ≤ k ∧
          (∀ j, j < l "i" → g "ob" j = g0 "tb" (e + j)) ∧ k - l "i" ≤ k) :=
      (Tr.wp (fun g l ⟨hg, hl⟩ => by
        subst hg hl
        simp [wp, Expr.eval, upd_apply, e, n])).mono (by decide)
    have hw := Tr.while (B := B) (id := id) (Nb := 3)
      (I := fun g l => l "n" = n ∧ l "end" = e ∧ l "len" = k ∧ g "tb" = g0 "tb" ∧ l "i" ≤ k ∧
        (∀ j, j < l "i" → g "ob" j = g0 "tb" (e + j)))
      (V := fun _ l => k - l "i")
      (c := .lt (v "i") (v "len"))
      (body := .seq (.load "b" (tb (.add (v "end") (v "i"))))
        (.seq (.store (ob (v "i")) (v "b")) (.assign "i" (.add (v "i") (.lit 1)))))
      (fun vv => (Tr.wp (by
        intro g l ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc, hv⟩
        simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, h3] at hc
        simp only [wp, tb, ob, v, Ref.at, Ref.eval, Expr.eval, inB, B, h1, h2, upd_apply]
        refine ⟨by simp; omega, by simp; omega, ?_⟩
        simp [Store.set_def, h1, h2, h3]
        refine ⟨⟨?_, by omega, ?_⟩, by omega⟩
        · funext j; simp [← h4]
        · intro j hj
          by_cases ej : j = l "i"
          · subst ej; simp [h4]
          · have : j < l "i" := by omega
            simp [ej, h6 j this])).mono (by decide))
      k
    have all := t1.seq ((hw).pre (fun g l h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2⟩))
    obtain ⟨N2, all⟩ := (⟨_, all⟩ : ∃ N2, Tr B id N2 _ _ _)
    refine ⟨1 + (1 + N2), fun g l hp => ?_⟩
    obtain ⟨hg, hl⟩ := hp
    subst hg hl
    obtain ⟨g2, l2, m2, e2, hm2, q2⟩ := all g (upd l "len" k) ⟨rfl, rfl⟩
    have hc : (Cond.lt (v "n") (v "len")).eval
        ⟨0, id, upd l "len" ((Expr.sub PMAX (v "end")).eval ⟨0, id, l⟩)⟩ = false := by
      simp only [Cond.eval, v, PMAX, Expr.eval, upd_apply, decide_eq_false_iff_not]
      simpa using hfit
    refine ⟨g2, l2, 1 + (1 + m2), .seq .assign (.iteF hc e2),
      Nat.add_le_add_left (Nat.add_le_add_left hm2 1) 1, fun h => absurd h hfit, fun _ => ?_⟩
    obtain ⟨⟨_, _, h3, _, h5, h6⟩, hc2⟩ := q2
    simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not, h3] at hc2
    exact ⟨h3, fun j hj => h6 j (by omega)⟩

/-! ## span_len -/

/-- `k = span_len(size, off, n)`. -/
def spanLenS : Stmt :=
  .ite (.lt (v "off") (v "size"))
    (.seq (.assign "left" (.sub (v "size") (v "off")))
      (.ite (.lt (v "left") (v "n")) (.assign "k" (v "left")) (.assign "k" (v "n"))))
    (.assign "k" (.lit 0))

/-- `span_len`: the bytes from `off` that are both asked for and
there: at most `n`, and `off + k` at most `size`. -/
theorem spanLen_tr (l0 : Loc) :
    Tr B id spanLenS.size (fun _ l => l = l0) spanLenS
      (fun _ l => l "k" ≤ l0 "n" ∧ (l "k" = 0 ∨ l0 "off" + l "k" ≤ l0 "size") ∧
        (l0 "off" < l0 "size" → l "k" = min (l0 "n") (l0 "size" - l0 "off"))) :=
  Tr.wp (fun g l hl => by
    subst hl
    by_cases h1 : l "off" < l "size"
    · by_cases h2 : l "size" - l "off" < l "n"
      · simp [spanLenS, wp, v, Expr.eval, Cond.eval, upd_apply, h1, h2]; omega
      · simp [spanLenS, wp, v, Expr.eval, Cond.eval, upd_apply, h1, h2]; omega
    · simp [spanLenS, wp, v, Expr.eval, Cond.eval, upd_apply, h1])

/-! ## clamp_len -/

/-- `k = clamp_len(n, lim)`. -/
def clampLenS : Stmt :=
  .ite (.lt (v "lim") (v "n")) (.assign "k" (v "lim")) (.assign "k" (v "n"))

/-- `clamp_len`: the answer is at most both arguments, and is `n`
when `n` is at most the bound. -/
theorem clampLen_tr (l0 : Loc) :
    Tr B id clampLenS.size (fun _ l => l = l0) clampLenS
      (fun _ l => l "k" ≤ l0 "n" ∧ l "k" ≤ l0 "lim" ∧ (l0 "n" ≤ l0 "lim" → l "k" = l0 "n")) :=
  Tr.wp (fun g l hl => by
    subst hl
    by_cases h1 : l "lim" < l "n"
    · simp [clampLenS, wp, v, Expr.eval, Cond.eval, upd_apply, h1]; omega
    · simp [clampLenS, wp, v, Expr.eval, Cond.eval, upd_apply, h1]; omega)

/-! ## seek_pos -/

def IMAX : Expr := .sym "(uint64_t)INT64_MAX" 9223372036854775807
def HALF : Expr := .sym "((uint64_t)1 << 63)" 9223372036854775808
def UMAX : Expr := .sym "UINT64_MAX" 18446744073709551615

/-- `np = seek_pos(base, off)`: `off` is a signed 64-bit offset in an
unsigned word. -/
def seekPosS : Stmt :=
  .ite (.lt IMAX (v "base")) (.assign "np" NOFIT)
    (.ite (.lt (v "off") HALF)
      (.ite (.lt (.sub IMAX (v "base")) (v "off")) (.assign "np" NOFIT)
        (.assign "np" (.add (v "base") (v "off"))))
      (.seq (.assign "mag" (.add (.sub UMAX (v "off")) (.lit 1)))
        (.ite (.lt (v "base") (v "mag")) (.assign "np" NOFIT) (.assign "np" (.sub (v "base") (v "mag"))))))

/-- The position `base` moved by the signed offset whose 64-bit word is
`off`, when it is a position (not negative, at most INT64_MAX). -/
def seekSpec (base off : Nat) : Nat :=
  if 9223372036854775808 ≤ base then 18446744073709551615
  else if off < 9223372036854775808 then (if base + off < 9223372036854775808 then base + off else 18446744073709551615)
  else (if 18446744073709551616 - off ≤ base then base - (18446744073709551616 - off) else 18446744073709551615)

theorem seek_cases (base off : Nat) (ho : off < 18446744073709551616) :
    (9223372036854775807 < base → seekSpec base off = 18446744073709551615) ∧
    (¬ 9223372036854775807 < base → off < 9223372036854775808 → 9223372036854775807 - base < off →
      seekSpec base off = 18446744073709551615) ∧
    (¬ 9223372036854775807 < base → off < 9223372036854775808 → ¬ 9223372036854775807 - base < off →
      seekSpec base off = base + off) ∧
    (¬ 9223372036854775807 < base → ¬ off < 9223372036854775808 → base < 18446744073709551615 - off + 1 →
      seekSpec base off = 18446744073709551615) ∧
    (¬ 9223372036854775807 < base → ¬ off < 9223372036854775808 → ¬ base < 18446744073709551615 - off + 1 →
      seekSpec base off = base - (18446744073709551615 - off + 1)) := by
  unfold seekSpec
  refine ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    (repeat' split) <;> omega

/-- `seek_pos`: it ends with `seekSpec`; no sum it forms reaches 2^64
and no difference goes below zero, for any 64-bit `base` and `off`
(2^63 and 2^64 are written out: the arithmetic's decision procedure
reads numerals). -/
theorem seekPos_tr (l0 : Loc) (ho : l0 "off" < 18446744073709551616) :
    Tr B id seekPosS.size (fun _ l => l = l0) seekPosS
      (fun _ l => l "np" = seekSpec (l0 "base") (l0 "off")) :=
  Tr.wp (fun g l hl => by
    subst hl
    obtain ⟨c1, c2, c3, c4, c5⟩ := seek_cases (l "base") (l "off") ho
    by_cases h1 : 9223372036854775807 < l "base"
    · simp [seekPosS, wp, v, IMAX, HALF, UMAX, NOFIT, Expr.eval, Cond.eval, upd_apply, h1, c1 h1]
    by_cases h2 : l "off" < 9223372036854775808
    · by_cases h3 : 9223372036854775807 - l "base" < l "off"
      · simp [seekPosS, wp, v, IMAX, HALF, UMAX, NOFIT, Expr.eval, Cond.eval, upd_apply, h1, h2, h3, c2 h1 h2 h3]
      · simp [seekPosS, wp, v, IMAX, HALF, UMAX, NOFIT, Expr.eval, Cond.eval, upd_apply, h1, h2, h3, c3 h1 h2 h3]
    · by_cases h3 : l "base" < 18446744073709551615 - l "off" + 1
      · simp [seekPosS, wp, v, IMAX, HALF, UMAX, NOFIT, Expr.eval, Cond.eval, upd_apply, h1, h2, h3, c4 h1 h2 h3]
      · simp [seekPosS, wp, v, IMAX, HALF, UMAX, NOFIT, Expr.eval, Cond.eval, upd_apply, h1, h2, h3, c5 h1 h2 h3])

/-- info: 'Files.Pack.direntPack_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direntPack_tr

/-- info: 'Files.Pack.pathPrepend_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pathPrepend_tr

end Files.Pack
