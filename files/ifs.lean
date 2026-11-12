-- Copyright 2026 Pebblebed Management Company, LLC.
import files.path_run

/-!
# files/ifs.lean

The initramfs's lookup of a name in a directory, emitted as
files/ifs.c: `ifs_find(dir, name, len)` is the directory's parent for
"..", the directory itself where it has none, and otherwise the first
of its children whose name is the `len` bytes at `name`, or NULL.
files/initramfs.c's `ifs_lookup` takes a reference to what it answers.

The tree is memory nobody writes after boot: an inode's parent, its
first child, its next sibling, its name's length and bytes. `lkOf` is
the function of that memory the lookup computes (`ifs_run`, of one
CPU running it alone, files/path_run.lean's `run`); it is the tree
files/walk_inv.lean's theorem walks.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Ifs
open Model Files.Path

def NONE : Expr := .sym "NULL" 0
def DOT : Expr := .sym "'.'" 46

/-- The name's byte `i` of inode `c`: a word per inode and offset. -/
def inameAt (c i : Expr) : Ref := Ref.at "iname" (.add (.mul c (.lit 256)) i)

/-- The bytes of the two names, compared. -/
def cmpW : Stmt :=
  .«while» (.and (.lt (v "i") (v "len")) (.ne (v "ok") (.lit 0)))
    (.seq (.load "a" (inameAt (v "w") (v "i")))
    (.seq (.load "b" (byteAt (.add (v "name") (v "i"))))
          (.ite (.ne (v "a") (v "b")) (.assign "ok" (.lit 0)) (.assign "i" (.add (v "i") (.lit 1))))))

/-- The children, searched. -/
def searchW : Stmt :=
  .«while» (.and (.ne (v "w") NONE) (.eq (v "ok") (.lit 0)))
    (.seq (.load "nl" (Ref.at "inlen" (v "w")))
    (.seq (.ite (.eq (v "nl") (v "len"))
            (.seq (.assign "i" (.lit 0)) (.seq (.assign "ok" (.lit 1)) cmpW))
            .skip)
          (.ite (.eq (v "ok") (.lit 0)) (.load "w" (Ref.at "inext" (v "w"))) .skip)))

/-- `w = ifs_find(dir, name, len)`. -/
def ifsFindS : Stmt :=
  .seq (.assign "ok" (.lit 0))
  (.seq (.ite (.eq (v "len") (.lit 2))
          (.seq (.load "a" (byteAt (v "name")))
          (.seq (.load "b" (byteAt (.add (v "name") (.lit 1))))
                (.ite (.and (.eq (v "a") DOT) (.eq (v "b") DOT)) (.assign "ok" (.lit 1)) .skip)))
          .skip)
       (.ite (.ne (v "ok") (.lit 0))
          (.seq (.load "w" (Ref.at "iparent" (v "dir"))) (.ite (.eq (v "w") NONE) (.assign "w" (v "dir")) .skip))
          (.seq (.load "w" (Ref.at "ichild" (v "dir"))) searchW)))

def ifsP : List Instr := compile ifsFindS 0

def ifsL : List Instr :=
  [ .assign "ok" (.lit 0),
    .br (.eq (.var "len") (.lit 2)) 8,
    .load "a" { name := "pbyte", idx := some (.var "name") },
    .load "b" { name := "pbyte", idx := some (.add (.var "name") (.lit 1)) },
    .br (.and (.eq (.var "a") (.sym "'.'" 46)) (.eq (.var "b") (.sym "'.'" 46))) 7,
    .assign "ok" (.lit 1),
    .jmp 7,
    .jmp 8,
    .br (.ne (.var "ok") (.lit 0)) 14,
    .load "w" { name := "iparent", idx := some (.var "dir") },
    .br (.eq (.var "w") (.sym "NULL" 0)) 13,
    .assign "w" (.var "dir"),
    .jmp 13,
    .jmp 33,
    .load "w" { name := "ichild", idx := some (.var "dir") },
    .br (.and (.ne (.var "w") (.sym "NULL" 0)) (.eq (.var "ok") (.lit 0))) 33,
    .load "nl" { name := "inlen", idx := some (.var "w") },
    .br (.eq (.var "nl") (.var "len")) 29,
    .assign "i" (.lit 0),
    .assign "ok" (.lit 1),
    .br (.and (.lt (.var "i") (.var "len")) (.ne (.var "ok") (.lit 0))) 28,
    .load "a" { name := "iname", idx := some (.add (.mul (.var "w") (.lit 256)) (.var "i")) },
    .load "b" { name := "pbyte", idx := some (.add (.var "name") (.var "i")) },
    .br (.ne (.var "a") (.var "b")) 26,
    .assign "ok" (.lit 0),
    .jmp 27,
    .assign "i" (.add (.var "i") (.lit 1)),
    .jmp 20,
    .jmp 29,
    .br (.eq (.var "ok") (.lit 0)) 32,
    .load "w" { name := "inext", idx := some (.var "w") },
    .jmp 32,
    .jmp 15  ]
theorem ifsP_eq : ifsP = ifsL := by decide

/-! ## What it computes -/

/-- An inode's name. -/
def nameOf (g : Store) (c : Nat) : List Nat := (List.range (g "inlen" c)).map (fun i => g "iname" (c * 256 + i))

/-- The `n` bytes at `a`. -/
def nameBytes (g : Store) (a n : Nat) : List Nat := (List.range n).map (fun i => g "pbyte" (a + i))

/-- Siblings from `m` through `next`, none of them NULL. -/
def Sib (g : Store) : Nat → List Nat → Prop
  | m, [] => m = 0
  | m, x :: L => m = x ∧ x ≠ 0 ∧ Sib g (g "inext" x) L

/-- The first of a list of inodes whose name is `nm`. -/
def findIn (g : Store) : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: L, nm => if nameOf g x = nm then x else findIn g L nm

/-- The lookup of `nm` in `d`, whose children are `kids`. -/
def lkOf (g : Store) (kids : List Nat) (d : Nat) (nm : List Nat) : Nat :=
  if nm = [46, 46] then (if g "iparent" d = 0 then d else g "iparent" d) else findIn g kids nm

theorem name_eq (g : Store) (x a n : Nat) (hn : g "inlen" x = n) :
    nameOf g x = nameBytes g a n ↔ ∀ q, q < n → g "iname" (x * 256 + q) = g "pbyte" (a + q) := by
  unfold nameOf nameBytes
  rw [hn]
  constructor
  · intro h q hq
    have := congrArg (fun L => L[q]?) h
    simpa [hq] using this
  · intro h
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact h i (by simpa using h1)

theorem name_ne_len (g : Store) (x a n : Nat) (hn : g "inlen" x ≠ n) : nameOf g x ≠ nameBytes g a n := by
  intro h
  have := congrArg List.length h
  simp [nameOf, nameBytes] at this
  exact hn this

theorem dotdot_iff (g : Store) (a n : Nat) :
    nameBytes g a n = [46, 46] ↔ n = 2 ∧ g "pbyte" a = 46 ∧ g "pbyte" (a + 1) = 46 := by
  constructor
  · intro h
    have hl : n = 2 := by have := congrArg List.length h; simpa [nameBytes] using this
    subst hl
    simpa [nameBytes, List.range_succ] using h
  · intro ⟨h1, h2, h3⟩
    subst h1; simp [nameBytes, List.range_succ, h2, h3]

/-! ## Alone -/

/-- The two names' bytes from `i` on. -/
theorem cmp_run (g : Store) :
    ∀ (m : Nat) (c : Cpu) (t : List Nat), c.pc = 20 → c.l "ok" = 1 → c.l "i" + m = c.l "len" →
      ∃ k c' t', run ifsL k (g, c, t) = (g, c', t') ∧ c'.pc = 28 ∧
        ((c'.l "ok" = 1 ∧ ∀ q, c.l "i" ≤ q → q < c.l "len" →
            g "iname" (c.l "w" * 256 + q) = g "pbyte" (c.l "name" + q)) ∨
         (c'.l "ok" = 0 ∧ ∃ q, q < c.l "len" ∧ g "iname" (c.l "w" * 256 + q) ≠ g "pbyte" (c.l "name" + q))) ∧
        (∀ x, x ≠ "i" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c'.l x = c.l x)
  | 0, c, t, hpc, hok, hi => by
    have hlt : ¬ c.l "i" < c.l "len" := by omega
    refine ⟨1, { c with pc := 28 }, t, ?_, rfl, .inl ⟨hok, fun q h1 h2 => by omega⟩, fun _ _ _ _ _ => rfl⟩
    runs [ifsL, hpc, hlt]
  | m + 1, c, t, hpc, hok, hi => by
    have hlt : c.l "i" < c.l "len" := by omega
    by_cases he : g "iname" (c.l "w" * 256 + c.l "i") = g "pbyte" (c.l "name" + c.l "i")
    · let la := upd (upd c.l "a" (g "iname" (c.l "w" * 256 + c.l "i"))) "b" (g "pbyte" (c.l "name" + c.l "i"))
      let c1 : Cpu := { pc := 20, id := c.id, l := upd la "i" (c.l "i" + 1) }
      obtain ⟨t1, e⟩ : ∃ t1, run ifsL 6 (g, c, t) = (g, c1, t1) := ⟨t ++ [c.l "name" + c.l "i"], by
        runs [ifsL, hpc, hlt, hok, he, c1, la]⟩
      obtain ⟨k, c', t', hr, h1, h2, h3⟩ := cmp_run g m c1 t1 rfl (by simp [c1, la, upd_apply, hok])
        (by simp [c1, la, upd_apply]; omega)
      refine ⟨6 + k, c', t', by rw [run_add, e]; exact hr, h1, ?_, fun x hx ha hb ho => ?_⟩
      · simp only [c1, la, upd_apply] at h2
        simp at h2
        rcases h2 with ⟨ho, hall⟩ | ⟨ho, q, hq, hne⟩
        · refine .inl ⟨ho, fun q h1' h2' => ?_⟩
          by_cases hqi : q = c.l "i"
          · subst hqi; exact he
          · exact hall q (by omega) h2'
        · exact .inr ⟨ho, q, hq, hne⟩
      · rw [h3 x hx ha hb ho]; simp [c1, la, upd_apply, hx, ha, hb]
    · let la := upd (upd c.l "a" (g "iname" (c.l "w" * 256 + c.l "i"))) "b" (g "pbyte" (c.l "name" + c.l "i"))
      let c1 : Cpu := { pc := 28, id := c.id, l := upd la "ok" 0 }
      obtain ⟨t1, e⟩ : ∃ t1, run ifsL 8 (g, c, t) = (g, c1, t1) := ⟨t ++ [c.l "name" + c.l "i"], by
        runs [ifsL, hpc, hlt, hok, he, c1, la]⟩
      refine ⟨8, c1, t1, e, rfl, .inr ⟨by simp [c1, upd_apply], c.l "i", hlt, he⟩, fun x hx ha hb ho => ?_⟩
      simp [c1, la, upd_apply, hx, ha, hb, ho]

/-- The children from `w` on. -/
theorem search_run (g : Store) :
    ∀ (L : List Nat) (c : Cpu) (t : List Nat), c.pc = 15 → c.l "ok" = 0 → Sib g (c.l "w") L →
      ∃ k c' t', run ifsL k (g, c, t) = (g, c', t') ∧ c'.pc = 33 ∧
        c'.l "w" = findIn g L (nameBytes g (c.l "name") (c.l "len")) ∧
        (∀ x, x ≠ "w" → x ≠ "nl" → x ≠ "i" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c'.l x = c.l x)
  | [], c, t, hpc, hok, hs => by
    have hw : c.l "w" = 0 := hs
    refine ⟨1, { c with pc := 33 }, t, ?_, rfl, by simp [hw, findIn], fun _ _ _ _ _ _ _ => rfl⟩
    runs [ifsL, hpc, hw]
  | x :: L, c, t, hpc, hok, hs => by
    obtain ⟨hw, hx, hn⟩ := hs
    by_cases hlen : g "inlen" x = c.l "len"
    · -- the lengths agree: compare the bytes
      let c1 : Cpu := { pc := 20, id := c.id, l := upd (upd (upd c.l "nl" (g "inlen" x)) "i" 0) "ok" 1 }
      have e1 : run ifsL 5 (g, c, t) = (g, c1, t) := by
        runs [ifsL, hpc, hw, hx, hok, hlen, c1]
      obtain ⟨k2, c2, t2, hr2, hpc2, hres, hfr2⟩ := cmp_run g (c.l "len") c1 t rfl (by simp [c1, upd_apply])
        (by simp [c1, upd_apply])
      have hw2 : c2.l "w" = x := by
        rw [hfr2 "w" (by decide) (by decide) (by decide) (by decide)]; simp [c1, upd_apply, hw]
      have f2 : ∀ y, y ≠ "nl" → y ≠ "i" → y ≠ "a" → y ≠ "b" → y ≠ "ok" → c2.l y = c.l y := fun y h1 h2 h3 h4 h5 => by
        rw [hfr2 y h2 h3 h4 h5]; simp [c1, upd_apply, h1, h2, h5]
      simp only [c1, upd_apply] at hres
      simp at hres
      rcases hres with ⟨ho, hall⟩ | ⟨ho, q, hq, hne⟩
      · -- found
        have hname : nameOf g x = nameBytes g (c.l "name") (c.l "len") :=
          (name_eq g x _ _ hlen).2 (fun q hq => by have := hall q hq; rwa [hw] at this)
        refine ⟨5 + (k2 + 4), { c2 with pc := 33 }, t2, ?_, rfl, by simp [hw2, findIn, hname],
          fun y h0 h1 h2 h3 h4 h5 => f2 y h1 h2 h3 h4 h5⟩
        rw [run_add, e1, run_add, hr2]
        runs [ifsL, hpc2, ho, hw2, hx]
      · -- a byte differs: the next sibling
        have hname : nameOf g x ≠ nameBytes g (c.l "name") (c.l "len") := fun h =>
          hne (by have := (name_eq g x _ _ hlen).1 h q hq; rwa [hw])
        let c3 : Cpu := { pc := 15, id := c2.id, l := upd c2.l "w" (g "inext" x) }
        have e3 : run ifsL 5 (g, c2, t2) = (g, c3, t2) := by
          runs [ifsL, hpc2, ho, hw2, c3]
        obtain ⟨k4, c4, t4, hr4, hpc4, hw4, hfr4⟩ := search_run g L c3 t2 rfl (by simp [c3, upd_apply, ho])
          (by simpa [c3, upd_apply] using hn)
        refine ⟨5 + (k2 + (5 + k4)), c4, t4, ?_, hpc4, ?_, fun y h0 h1 h2 h3 h4 h5 => ?_⟩
        · rw [run_add, e1, run_add, hr2, run_add, e3]; exact hr4
        · rw [hw4]
          have hnm : c3.l "name" = c.l "name" := by
            simp [c3, upd_apply]; exact f2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          have hln : c3.l "len" = c.l "len" := by
            simp [c3, upd_apply]; exact f2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hnm, hln]; simp [findIn, hname]
        · rw [hfr4 y h0 h1 h2 h3 h4 h5]; simp [c3, upd_apply, h0]; exact f2 y h1 h2 h3 h4 h5
    · -- another length: the next sibling
      have hname : nameOf g x ≠ nameBytes g (c.l "name") (c.l "len") := name_ne_len g x _ _ hlen
      let c3 : Cpu := { pc := 15, id := c.id, l := upd (upd c.l "nl" (g "inlen" x)) "w" (g "inext" x) }
      have e3 : run ifsL 7 (g, c, t) = (g, c3, t) := by
        runs [ifsL, hpc, hw, hx, hok, hlen, c3]
      obtain ⟨k4, c4, t4, hr4, hpc4, hw4, hfr4⟩ := search_run g L c3 t rfl (by simp [c3, upd_apply, hok])
        (by simpa [c3, upd_apply] using hn)
      refine ⟨7 + k4, c4, t4, by rw [run_add, e3]; exact hr4, hpc4, ?_, fun y h0 h1 h2 h3 h4 h5 => ?_⟩
      · rw [hw4]; simp [c3, upd_apply, findIn, hname]
      · rw [hfr4 y h0 h1 h2 h3 h4 h5]; simp [c3, upd_apply, h0, h1]

/-- `ifs_find`, alone, in a directory whose children are `kids`: it
ends with memory as it was and `lkOf` of the name's bytes; no local
but its own is changed. -/
theorem ifs_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (kids : List Nat)
    (hk : Sib g (g "ichild" (c.l "dir")) kids) :
    ∃ k c' t', run ifsL k (g, c, []) = (g, c', t') ∧ c'.pc = 33 ∧
      c'.l "w" = lkOf g kids (c.l "dir") (nameBytes g (c.l "name") (c.l "len")) ∧
      (∀ x, x ≠ "w" → x ≠ "nl" → x ≠ "i" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c'.l x = c.l x) := by
  by_cases hdd : c.l "len" = 2 ∧ g "pbyte" (c.l "name") = 46 ∧ g "pbyte" (c.l "name" + 1) = 46
  · have hnm := (dotdot_iff g (c.l "name") (c.l "len")).2 hdd
    obtain ⟨h1, h2, h3⟩ := hdd
    let l1 := upd (upd (upd (upd c.l "ok" 0) "a" 46) "b" 46) "ok" 1
    by_cases hp : g "iparent" (c.l "dir") = 0
    · let c1 : Cpu := { pc := 33, id := c.id, l := upd (upd l1 "w" 0) "w" (c.l "dir") }
      have e : run ifsL 14 (g, c, []) = (g, c1, [c.l "name", c.l "name" + 1]) := by
        runs [ifsL, hpc, h1, h2, h3, hp, c1, l1]
      refine ⟨14, c1, _, e, rfl, by simp [c1, upd_apply, lkOf, hnm, hp], fun x h0 _ _ h4 h5 h6 => ?_⟩
      simp [c1, l1, upd_apply, h0, h4, h5, h6]
    · let c1 : Cpu := { pc := 33, id := c.id, l := upd l1 "w" (g "iparent" (c.l "dir")) }
      have e : run ifsL 13 (g, c, []) = (g, c1, [c.l "name", c.l "name" + 1]) := by
        runs [ifsL, hpc, h1, h2, h3, hp, c1, l1]
      refine ⟨13, c1, _, e, rfl, by simp [c1, upd_apply, lkOf, hnm, hp], fun x h0 _ _ h4 h5 h6 => ?_⟩
      simp [c1, l1, upd_apply, h0, h4, h5, h6]
  · have hnm : nameBytes g (c.l "name") (c.l "len") ≠ [46, 46] := fun h => hdd ((dotdot_iff g _ _).1 h)
    obtain ⟨c1, t1, j, e1, hpc1, hok1, hw1, hf1⟩ : ∃ c1 t1 j, run ifsL j (g, c, []) = (g, c1, t1) ∧
        c1.pc = 15 ∧ c1.l "ok" = 0 ∧ c1.l "w" = g "ichild" (c.l "dir") ∧
        (∀ x, x ≠ "w" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c1.l x = c.l x) := by
      by_cases h1 : c.l "len" = 2
      · let c1 : Cpu := { pc := 15, id := c.id,
                          l := upd (upd (upd (upd c.l "ok" 0) "a" (g "pbyte" (c.l "name"))) "b"
                                 (g "pbyte" (c.l "name" + 1))) "w" (g "ichild" (c.l "dir")) }
        have e : run ifsL 8 (g, c, []) = (g, c1, [c.l "name", c.l "name" + 1]) := by
          by_cases ha : g "pbyte" (c.l "name") = 46
          · have hb : ¬ g "pbyte" (c.l "name" + 1) = 46 := fun h => hdd ⟨h1, ha, h⟩
            runs [ifsL, hpc, h1, c1, ha, hb]
          · runs [ifsL, hpc, h1, c1, ha]
        exact ⟨c1, _, 8, e, rfl, by simp [c1, upd_apply], by simp [c1, upd_apply],
          fun x h0 h4 h5 h6 => by simp [c1, upd_apply, h0, h4, h5, h6]⟩
      · let c1 : Cpu := { pc := 15, id := c.id, l := upd (upd c.l "ok" 0) "w" (g "ichild" (c.l "dir")) }
        have e : run ifsL 4 (g, c, []) = (g, c1, []) := by
          runs [ifsL, hpc, h1, c1]
        exact ⟨c1, [], 4, e, rfl, by simp [c1, upd_apply], by simp [c1, upd_apply],
          fun x h0 _ _ h6 => by simp [c1, upd_apply, h0, h6]⟩
    obtain ⟨k, c', t', hr, hpc', hw', hfr⟩ := search_run g kids c1 t1 hpc1 hok1 (by rw [hw1]; exact hk)
    have hnm1 : c1.l "name" = c.l "name" := hf1 _ (by decide) (by decide) (by decide) (by decide)
    have hln1 : c1.l "len" = c.l "len" := hf1 _ (by decide) (by decide) (by decide) (by decide)
    refine ⟨j + k, c', t', by rw [run_add, e1]; exact hr, hpc', ?_, fun x h0 h1 h2 h3 h4 h5 => ?_⟩
    · rw [hw', hnm1, hln1]; simp [lkOf, hnm]
    · rw [hfr x h0 h1 h2 h3 h4 h5]; exact hf1 x h0 h3 h4 h5

/-- info: 'Files.Ifs.ifs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ifs_run

end Files.Ifs
