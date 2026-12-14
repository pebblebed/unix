-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_opts_proof

/-! One induction on the unread bytes, then Seq.Exec.flat to the
instructions of parseS. The earlier bound lets us forget the exact
number of steps taken down each branch. -/

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Files.TmpfsOpts
open Model Model.Seq Grammar Files.Path

/-- Each element is a byte and appears at the given address. -/
def Bytes (g : Store) (s : Nat) (bs : List Nat) : Prop :=
  ∀ j b, bs[j]? = some b → b < 256 ∧ g "pbyte" (s + j) = b

/-- Read the return word and the entire caller's record. -/
def output (g : Store) (o err : Nat) : Answer :=
  ⟨err, g "o_bk" o, g "o_bv" o, g "o_ino" o, g "o_ino_set" o,
   g "o_mode" o, g "o_mode_set" o, g "o_uid" o, g "o_uid_set" o,
   g "o_gid" o, g "o_gid_set" o, g "o_nsrc" o, g "o_sbro" o,
   g "o_sbsync" o, g "o_sbmand" o⟩

namespace Proof

def test := Cond.and (.lt (v "i") (.add (v "len") (n 1))) (eqv "err" 0)
def loopS := Stmt.while test body

theorem body_exec (id : Nat) (g : Store) (l : Loc) (b : Nat)
    (hb : (if l "i" < l "len" then g "pbyte" (l "s" + l "i") else 256) = b) :
    ∃ m, Exec bounds id body g l g (ev id events (upd l "b" b)) m := by
  obtain ⟨m, h⟩ := ev_exec id g events (by decide) (upd l "b" b)
  let read := Stmt.ite (.lt (v "i") (v "len"))
    (.load "b" (Ref.at "pbyte" (.add (v "s") (v "i")))) (set "b" endB)
  change ∃ m, Exec bounds id (.seq read events) g l g _ m
  unfold read
  split at hb <;> subst b
  · exact ⟨_, .seq (.iteT (decide_eq_true (by assumption)) (.load trivial)) h⟩
  · exact ⟨_, .seq (.iteF (decide_eq_false (by assumption)) .assign) h⟩

theorem loop_exec (id : Nat) (g : Store) (bs : List Nat) (l : Loc)
    (len : l "len" = l "i" + bs.length) (bytes : Bytes g (l "s" + l "i") bs) :
    ∃ l' m, Exec bounds id loopS g l g l' m ∧
      l' "o" = l "o" ∧ answer l' = parse (view l).stream bs := by
  induction bs generalizing l with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    by_cases he : l "err" = 0
    · have ht : test.eval ⟨0,id,l⟩ = true := by
        simp [test, Cond.eval, Expr.eval, eqv, v, n, len, he]
      obtain ⟨m, h⟩ := body_exec id g l 256 (by simp [len])
      let r := ev id events (upd l "b" 256)
      have hv : view r = { (view l).tick with b := 256, stream := { ans := (view l).stream.finish } } :=
        endByte_ev id (upd l "b" 256) rfl
      have hi : r "i" = l "i" + 1 := congrArg View.i hv
      have hl : r "len" = l "len" := congrArg View.len hv
      have hf : test.eval ⟨0,id,r⟩ = false := by
        simp [test, Cond.eval, Expr.eval, v, n, hi, hl, len]
      refine ⟨r, _, .whileT ht h (.whileF hf), congrArg View.o hv, ?_⟩
      rw [parse, ite_eq_left (show (view l).stream.ans.err == 0 from beq_iff_eq.mpr he)]
      exact congrArg (fun w => w.stream.ans) hv
    · have hf : test.eval ⟨0,id,l⟩ = false := by
        simp [test, Cond.eval, Expr.eval, eqv, v, n, he]
      refine ⟨l, _, .whileF hf, rfl, ?_⟩
      rw [parse, ite_eq_right (show ¬ ((view l).stream.ans.err == 0) = true from fun h => he (beq_iff_eq.mp h))]
      rfl
  | cons b bs ih =>
    by_cases he : l "err" = 0
    · simp only [List.length_cons] at len
      have lt : l "i" < l "len" := by omega
      have ht : test.eval ⟨0,id,l⟩ = true := by
        simp [test, Cond.eval, Expr.eval, eqv, v, n, he, show l "i" < l "len" + 1 by omega]
      obtain ⟨hb, hg⟩ := bytes 0 b rfl
      obtain ⟨m, h⟩ := body_exec id g l b (by simpa [lt] using hg)
      let r := ev id events (upd l "b" b)
      have hv : view r = { (view l).tick with b := b, stream := (view l).stream.next b } :=
        byte_ev id (upd l "b" b) (show (b == 256) = false by simp [show b ≠ 256 by omega])
      have hi : r "i" = l "i" + 1 := congrArg View.i hv
      have hl : r "len" = l "len" := congrArg View.len hv
      have hs : r "s" = l "s" := congrArg View.s hv
      have tail : Bytes g (r "s" + r "i") bs := by
        intro j x hx
        rw [hs, hi, show l "s" + (l "i" + 1) + j = l "s" + l "i" + (j + 1) by omega]
        exact bytes (j+1) x (by simpa using hx)
      obtain ⟨l', k, run', ho, ha⟩ := ih r (by omega) tail
      refine ⟨l', _, .whileT ht h run', ho.trans (congrArg View.o hv), ?_⟩
      rw [ha, hv, parse.eq_2, ite_eq_left (show (view l).stream.ans.err == 0 from beq_iff_eq.mpr he)]
    · have hf : test.eval ⟨0,id,l⟩ = false := by
        simp [test, Cond.eval, Expr.eval, eqv, v, n, he]
      refine ⟨l, _, .whileF hf, rfl, ?_⟩
      rw [parse, ite_eq_right (show ¬ ((view l).stream.ans.err == 0) = true from fun h => he (beq_iff_eq.mp h))]
      rfl

theorem join {id : Nat} {g g' g'' : Store} {l l' l'' : Loc} {m k : Nat}
    {xs ys : List Stmt} (a : Exec bounds id (seqs xs) g l g' l' m)
    (b : Exec bounds id (seqs ys) g' l' g'' l'' k) (ne : ys ≠ []) :
    Exec bounds id (seqs (xs ++ ys)) g l g'' l'' (m + k) := by
  induction xs generalizing g l m with
  | nil =>
    simp only [seqs] at a
    cases a
    simpa using b
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons => exact .seq a b
    | cons y r =>
      rw [show seqs (x :: y :: r) = .seq x (seqs (y :: r)) by rfl] at a
      cases a with
      | seq h t =>
        rw [Nat.add_assoc]
        exact .seq h (ih t)

def initial :=
  [set "err" (n 0)] ++
  (outs.filter (fun x => x ≠ "nsrc")).map (fun x => set x (n 0)) ++
  [set "nsrc" (v "src0"), set "b" (n 0), set "d" (n 0), set "go" (n 0), set "ok" (n 0), set "sh" (n 0),
   set "cm" (n 0), set "e" (n 0), set "g" (n 0)] ++ reset ++ [set "i" (n 0)]

def stores (xs : List String) := xs.map fun x => Stmt.store (Ref.at s!"o_{x}" (v "o")) (v x)

def write (l : Loc) (g : Store) (xs : List String) :=
  xs.foldl (fun a x => a.set s!"o_{x}" (l "o") (l x)) g

theorem stores_exec (id : Nat) (l : Loc) (g : Store) (xs : List String) :
    Exec bounds id (seqs (stores xs)) g l (write l g xs) l xs.length := by
  induction xs generalizing g with
  | nil => exact .skip
  | cons x xs ih =>
    cases xs with
    | nil => exact .store trivial
    | cons y r =>
      rw [List.length_cons, Nat.add_comm]
      exact .seq (.store trivial) (ih _)

theorem parsed (id : Nat) (g : Store) (bs : List Nat) (l : Loc)
    (len : l "len" = bs.length) (bytes : Bytes g (l "s") bs) :
    ∃ g' l' m, Exec bounds id parseS g l g' l' m ∧ output g' (l "o") (l' "err") = spec (l "src0") bs := by
  obtain ⟨_, init⟩ := ev_exec id g (seqs initial) (by decide) l
  let a := ev id (seqs initial) l
  have start : view a = ⟨l "s", l "len", l "o", 0, { ans := { nsrc := l "src0" } }, 0⟩ := rfl
  have hi : a "i" = 0 := congrArg View.i start
  have hl : a "len" = l "len" := congrArg View.len start
  have hs : a "s" = l "s" := congrArg View.s start
  obtain ⟨z, _, loop, ho, ha⟩ := loop_exec id g bs a (by omega) (by rw [hi, hs]; exact bytes)
  have out : output (write z g outs) (z "o") (z "err") = answer z := by
    simp +decide [output, write, outs, answer]
  refine ⟨_, _, _, join (ys := loopS :: stores outs) init
    (Exec.seq loop (stores_exec id z g outs)) (by decide), ?_⟩
  rw [← show z "o" = l "o" from ho.trans (congrArg View.o start), out, ha, start]
  rfl

theorem trace {p : List Instr} {m : Nat} {g g' : Store} {c c' : Cpu}
    (h : frun bounds p m g c = some (g', c')) (t : List Nat) :
    ∃ t', run p m (g, c, t) = (g', c', t') := by
  induction m generalizing g c t with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl⟩
  | succ m ih =>
    rw [frun, fstep] at h
    cases hp : p[c.pc]? with
    | none => simp [hp] at h
    | some ins =>
      by_cases ok : okInstr bounds c ins = true
      · simp only [hp, ok, ↓reduceIte] at h
        simp only [run, step1, hp]
        exact ih h _
      · simp [hp, ok] at h

end Proof

open Proof in
/-- Running the emitted parser to its proved bound returns the grammar's
answer, including all fourteen stores even on EINVAL (err = 1). -/
theorem opts_answer (g : Store) (c : Cpu) (bs : List Nat) (hpc : c.pc = 0)
    (len : c.l "len" = bs.length) (bytes : Bytes g (c.l "s") bs) :
    let r := run prog ((c.l "len" + 2) * optsW + optsC) (g, c, [])
    r.2.1.pc = progN ∧ output r.1 (c.l "o") (r.2.1.l "err") = spec (c.l "src0") bs := by
  obtain ⟨g', l', m, h, ans⟩ := parsed c.id g bs c.l len bytes
  have length : prog.length = progN := by rw [prog_eq, progL_len]
  have emb : Emb prog 0 (compileAt parseS 0 0) := by
    intro i _
    rw [Nat.zero_add]; rfl
  have flat := h.flat 0 0 progN emb (by rw [Nat.zero_add]; exact length.symm)
  rw [show (⟨0,c.id,c.l⟩ : Cpu) = c by rw [← hpc]] at flat
  obtain ⟨_, hr⟩ := trace flat []
  let k := (c.l "len" + 2) * optsW + optsC
  let s : St := (g,c,[])
  have done : prog[(run prog k s).2.1.pc]? = none :=
    List.getElem?_eq_none (by rw [length, show (run prog k s).2.1.pc = progN from opts_ends g c hpc]; exact Nat.le_refl _)
  have done' : prog[(run prog m s).2.1.pc]? = none := by
    apply List.getElem?_eq_none
    unfold s
    rw [hr, length]
    exact Nat.le_refl _
  have same : run prog k s = run prog m s := by
    rcases Nat.le_total k m with le | le
    · exact (run_le done le).symm
    · exact run_le done' le
  refine ⟨opts_ends g c hpc, ?_⟩
  change output (run prog k s).1 _ ((run prog k s).2.1.l "err") = _
  rw [same]
  unfold s
  rw [hr]
  exact ans

/-- info: 'Files.TmpfsOpts.opts_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms opts_answer

end Files.TmpfsOpts
