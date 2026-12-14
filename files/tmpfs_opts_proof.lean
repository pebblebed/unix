-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_opts_spec
import files.tmpfs_opts_run
import model.Seq

/-!
Simulation of the loop-free parts of parseS. The evaluator below
only needs assignments, sequencing and conditionals. `ev_exec` proves
it sound for those blocks. Each block lemma projects out the same
`View` of the locals, so the proofs compose without unfolding earlier
blocks. Temporary words such as the digit and shift are related only
across the statements that use them. The load, loop and stores are
handled separately in tmpfs_opts_answer.lean.
-/

set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Files.TmpfsOpts
open Model Model.Seq Grammar

namespace Proof

def bounds : Bounds := fun _ _ => none

/-- Evaluate assignment-only blocks. For tables of independent tests
we put the conditional inside the assigned word, avoiding a tree of
states exponential in the number of candidates. -/
def localOnly : Stmt → Bool
  | .skip | .assign .. => true
  | .seq a b | .ite _ a b => localOnly a && localOnly b
  | _ => false

def branch (id : Nat) (l : Loc) (c : Bool) (a b : Stmt) (x y : Loc) : Loc :=
  match a, b with
  | .skip, .assign k e => upd l k (if c then l k else e.eval ⟨0,id,l⟩)
  | .assign k e, .skip => upd l k (if c then e.eval ⟨0,id,l⟩ else l k)
  | _, _ => if c then x else y

def ev (id : Nat) : Stmt → Loc → Loc
  | .assign k e, l => upd l k (e.eval ⟨0,id,l⟩)
  | .seq a b, l => ev id b (ev id a l)
  | .ite c a b, l => branch id l (c.eval ⟨0,id,l⟩) a b (ev id a l) (ev id b l)
  | _, l => l

theorem ev_if (id : Nat) (l : Loc) (c : Cond) (a b : Stmt) :
    ev id (.ite c a b) l = if c.eval ⟨0,id,l⟩ then ev id a l else ev id b l := by
  rw [ev]
  unfold branch
  split
  · split <;> simp [ev, *] <;> funext k <;> unfold upd <;> split <;> simp_all
  · split <;> simp [ev, *] <;> funext k <;> unfold upd <;> split <;> simp_all
  · rfl

theorem ev_exec (id : Nat) (g : Store) (p : Stmt) (h : localOnly p = true) (l : Loc) :
    ∃ m, Exec bounds id p g l g (ev id p l) m := by
  induction p generalizing l <;> simp only [localOnly, Bool.and_eq_true] at h <;> try contradiction
  case skip => exact ⟨_, .skip⟩
  case assign => exact ⟨_, .assign⟩
  case seq a b ha hb =>
    obtain ⟨_, h1⟩ := ha h.1 l
    obtain ⟨_, h2⟩ := hb h.2 (ev id a l)
    exact ⟨_, .seq h1 h2⟩
  case ite c a b ha hb =>
    rw [ev_if]
    cases hc : c.eval ⟨0,id,l⟩ with
    | true =>
      obtain ⟨_, h1⟩ := ha h.1 l
      exact ⟨_, .iteT hc h1⟩
    | false =>
      obtain ⟨_, h2⟩ := hb h.2 l
      exact ⟨_, .iteF hc h2⟩

/-- Input and output addresses, cursor, grammar state and current byte. -/
structure View where
  s : Nat
  len : Nat
  o : Nat
  i : Nat
  stream : Stream
  b : Nat

def answer (l : Loc) : Answer :=
  ⟨l "err", l "bk", l "bv", l "ino", l "ino_set", l "mode", l "mode_set",
   l "uid", l "uid_set", l "gid", l "gid_set", l "nsrc", l "sbro", l "sbsync", l "sbmand"⟩

def uint (l : Loc) : Grammar.UInt := ⟨l "vph", l "base", l "val", l "nd", l "vbad"⟩
def mem (l : Loc) : Mem := ⟨l "mph", l "mb", l "mval", l "mpct", l "mbad"⟩
def token (l : Loc) : Token :=
  ⟨l "klen", (List.range 20).map (fun j => l (mk j)), l "st", l "kid", l "vlen",
   (List.range 4).map (fun j => l (hk j)), uint l, mem l⟩

def view (l : Loc) : View :=
  ⟨l "s", l "len", l "o", l "i", ⟨answer l, token l, l "cm"⟩, l "b"⟩

def View.change (v : View) (t : Token) : View := { v with stream := { v.stream with token := t } }
def View.t (v : View) := v.stream.token

theorem keyChar_ev (id : Nat) (l : Loc) :
    view (ev id keyChar l) = (view l).change
      { token l with klen := l "klen" + 1,
                     names := advance keyNames (token l).names (l "klen") (l "b") } := by
  rfl

theorem digit_ev (id : Nat) (l : Loc) :
    view (ev id digit l) = view l ∧ ev id digit l "d" = hex (l "b") := by
  exact ⟨rfl, rfl⟩

theorem suffix_ev (id : Nat) (l : Loc) :
    view (ev id suffix l) = view l ∧ ev id suffix l "sh" = power (l "b") := by
  exact ⟨rfl, rfl⟩

/-- Check both arms of a branch against a conditional in the grammar. -/
theorem fork {α : Type} {id : Nat} {l : Loc} {c : Cond} {a b : Stmt}
    {f : Loc → α} {x y : α} (ha : f (ev id a l) = x) (hb : f (ev id b l) = y) :
    f (ev id (.ite c a b) l) = if c.eval ⟨0,id,l⟩ then x else y := by
  rw [ev_if]; split <;> assumption

theorem keyId_ev (id : Nat) (l : Loc) :
    ev id keyId l = upd l "kid" (token l).identify := by
  unfold keyId Token.identify
  simp only [keys, keyNames, List.zipIdx_cons, List.zipIdx_nil, List.foldr_cons, List.foldr_nil, ev_if,
    set, ev.eq_1, apply_ite (upd l "kid")]
  rfl

def View.withMem (v : View) (m : Mem) := v.change { v.t with mem := m }
def View.withUInt (v : View) (u : Grammar.UInt) := v.change { v.t with uint := u }

theorem shift_ev (id j : Nat) (l : Loc) :
    view (ev id (shift1 j) l) = (view l).withMem
      (if decide (j < l "sh") && (view l).t.mem.bad == 0 then
        (view l).t.mem.checked ((view l).t.mem.value * 1024) else (view l).t.mem) ∧
    ev id (shift1 j) l "sh" = l "sh" := by
  unfold shift1
  rw [ev_if]
  change (view (if decide (j < l "sh") && (view l).t.mem.bad == 0 then _ else _) = _ ∧ _)
  split <;> constructor <;> first | rfl | split <;> rfl

def shifts := seqs ((List.range 6).map shift1 ++ [set "mph" (n 4)])

theorem shifts_ev (id : Nat) (l : Loc) :
    view (ev id shifts l) = (view l).withMem { (mem l).scale (l "sh") with phase := 4 } := by
  have last (a : Loc) : view (ev id (set "mph" (n 4)) a) =
      (view a).withMem { (view a).t.mem with phase := 4 } := rfl
  change view (ev id (seqs [shift1 0, shift1 1, shift1 2, shift1 3, shift1 4, shift1 5,
    set "mph" (n 4)]) l) = _
  simp only [seqs, ev.eq_2, last, (shift_ev id _ _).1, (shift_ev id _ _).2]
  rfl

theorem rest_ev (id : Nat) (l : Loc) :
    view (ev id mRest l) = (view l).withMem ((mem l).rest (l "b")) := by
  let tail := Stmt.ite (.lt (n 0) (v "sh")) shifts
    (.ite (.eq (v "b") (ch '%')) (seqs [set "mpct" (n 1), set "mph" (n 5)]) (set "mbad" (n 1)))
  have h (a : Loc) : view (ev id tail a) = (view a).withMem
      (if decide (0 < a "sh") then { (view a).t.mem.scale (a "sh") with phase := 4 }
       else (view a).t.mem.percent (view a).b) := by
    unfold tail Mem.percent
    simp only [apply_ite (View.withMem (view a))]
    apply fork
    · exact shifts_ev id a
    · apply fork <;> rfl
  change view (ev id tail (ev id suffix l)) = _
  rw [h, (suffix_ev id l).1, (suffix_ev id l).2]
  rfl

theorem mem_ev (id : Nat) (l : Loc) :
    view (ev id mChar l) = (view l).withMem ((mem l).read (l "b") (l "d")) := by
  unfold mChar Mem.read Mem.percent
  simp only [apply_ite (View.withMem (view l))]
  repeat' first | exact rest_ev id l | rfl | apply fork

theorem digitStep_ev (id : Nat) (l : Loc) :
    view (ev id digitStep l) = (view l).withUInt ((uint l).digit (l "b") (l "d")) := by
  unfold digitStep Grammar.UInt.digit
  simp only [apply_ite (View.withUInt (view l))]
  apply fork
  · rfl
  · apply fork <;> rfl

/-- As for fork, with a common continuation after the branch. -/
theorem before {id : Nat} {l : Loc} {c : Cond} {a b tail : Stmt}
    {x y : View} (ha : view (ev id tail (ev id a l)) = x)
    (hb : view (ev id tail (ev id b l)) = y) :
    view (ev id tail (ev id (.ite c a b) l)) =
      if c.eval ⟨0,id,l⟩ then x else y := by
  rw [ev_if]; split <;> assumption

theorem unseq (id : Nat) (a b : Stmt) (r : List Stmt) (l : Loc) :
    ev id (seqs (a :: b :: r)) l = ev id (seqs (b :: r)) (ev id a l) := rfl

theorem k_ev (id : Nat) (l : Loc) :
    view (ev id kChar l) = (view l).withUInt
      ((uint l).read (l "kid" == 3) (l "b") (l "d")) := by
  unfold kChar Grammar.UInt.read
  dsimp only
  simp only [apply_ite (View.withUInt (view l))]
  apply fork
  · rw [unseq, unseq]
    apply before
    · conv => lhs; arg 1; arg 3; rw [unseq]
      apply before
      · rfl
      · rw [unseq]
        unfold Grammar.UInt.unsigned
        simp only [apply_ite (View.withUInt (view l))]
        apply before
        · apply before
          · exact digitStep_ev id _
          · apply before
            · rfl
            · exact digitStep_ev id _
        · rfl
    · rw [unseq]
      unfold Grammar.UInt.unsigned
      simp only [apply_ite (View.withUInt (view l))]
      repeat' first | rfl | apply before | apply fork | exact digitStep_ev id _
  · rfl

def keeps (x : String) : Stmt → Bool
  | .assign k _ => k != x
  | .seq a b | .ite _ a b => keeps x a && keeps x b
  | _ => true

theorem frame (id : Nat) (x : String) (p : Stmt) (h : keeps x p = true) (l : Loc) :
    ev id p l x = l x := by
  induction p generalizing l <;> try rfl
  case assign k e =>
    simp [keeps] at h
    exact upd_ne _ _ _ _ (Ne.symm h)
  case seq a b ha hb =>
    simp only [keeps, Bool.and_eq_true] at h
    exact (hb h.2 _).trans (ha h.1 l)
  case ite c a b ha hb =>
    simp only [keeps, Bool.and_eq_true] at h
    rw [ev_if]
    split
    · exact ha h.1 l
    · exact hb h.2 l

theorem val_ev (id : Nat) (l : Loc) :
    view (ev id valChar l) = (view l).change ((token l).valueByte (l "b")) := by
  have hHuge (a : Loc) : view (ev id hChar a) = (view a).change
      { (view a).t with huge := advance hugeNames (view a).t.huge (view a).t.len (view a).b } := rfl
  have hLen (a : Loc) : view (ev id (set "vlen" (.add (v "vlen") (n 1))) a) =
      (view a).change { (view a).t with len := (view a).t.len + 1 } := rfl
  have hm (a : Loc) : view (ev id mChar a) =
      (view a).withMem ((view a).t.mem.read (view a).b (a "d")) := mem_ev id a
  have hk (a : Loc) : view (ev id kChar a) =
      (view a).withUInt ((view a).t.uint.read ((view a).t.key == 3) (view a).b (a "d")) := k_ev id a
  unfold valChar
  simp only [seqs, ev.eq_2, hLen, hm, hk, hHuge, (digit_ev id l).1, (digit_ev id l).2,
    frame id "d" kChar (by decide), frame id "d" hChar (by decide)]
  rfl

theorem glue_ev (id : Nat) (l : Loc) :
    view (ev id glue l) = (view l).change (token l).comma := by
  unfold glue Token.comma
  rw [apply_ite (View.change (view l))]
  apply fork <;> rfl

def dispatch := keys.zipIdx.foldr (fun (k, j) acc =>
  Stmt.ite (eqv "kid" j) (action k.kind) acc) err1

def View.result (v : View) (a : Answer) := { v with stream := { v.stream with ans := a } }

theorem dispatch_ev (id : Nat) (l : Loc) (hok : l "ok" = (uint l).valid) :
    view (ev id dispatch l) = (view l).result (accept (answer l) (token l) (l "kid")) := by
  unfold accept
  dsimp only
  change l "ok" = (token l).uint.valid at hok
  rw [← hok]
  simp only [apply_ite (View.result (view l))]
  simp only [dispatch, keys, List.zipIdx_cons, List.zipIdx_nil, List.foldr_cons, List.foldr_nil, action]
  repeat' first | apply fork | rfl
  rw [unseq, ev_if]
  change view (ev id _ (if (token l).mem.pct == 0 then _ else _)) = _
  split <;> rfl

def checkNum := seqs [
  set "ok" (n 0),
  .ite (.or (eqv "vph" 2) (eqv "vph" 5)) (set "ok" (n 1)) .skip,
  .ite (.and (eqv "vph" 3) (.lt (n 0) (v "nd"))) (set "ok" (n 1)) .skip,
  .ite (eqv "vbad" 0) .skip (set "ok" (n 0)), dispatch]

theorem check_ev (id : Nat) (l : Loc) :
    view (ev id checkNum l) = (view l).result (accept (answer l) (token l) (l "kid")) := by
  unfold checkNum
  rw [unseq, unseq, unseq, unseq, seqs, dispatch_ev id _ (by rfl)]
  rfl

def finishKey := Stmt.ite (eqv "st" 0) keyId .skip
def finishBody := Stmt.ite (.and (eqv "klen" 0) (eqv "st" 0)) .skip (.seq finishKey checkNum)

def View.clear (v : View) := v.change {}

theorem end_ev (id : Nat) (l : Loc) :
    view (ev id endOpt l) = ((view l).result (view l).stream.finish).clear := by
  have reset_ev (a : Loc) : view (ev id (seqs reset) a) = (view a).clear := rfl
  change view (ev id (seqs reset) (ev id finishBody l)) = _
  rw [reset_ev]
  unfold finishBody Stream.finish
  dsimp only
  rw [ev_if]
  change (view (if l "klen" == 0 && l "st" == 0 then _ else _)).clear =
    ((view l).result (if l "klen" == 0 && l "st" == 0 then _ else _)).clear
  split
  · rfl
  · rw [ev.eq_2, check_ev]
    have key (a : Loc) : ev id finishKey a = upd a "kid"
        (if a "st" == 0 then (token a).identify else a "kid") := by
      unfold finishKey
      rw [ev_if, keyId_ev]
      change (if a "st" == 0 then _ else _) = _
      split
      · rfl
      · funext x; change a x = upd a "kid" (a "kid") x
        unfold upd; split <;> simp_all
    rw [key]
    rfl

def ordinary := Stmt.ite (eqv "st" 0)
  (.ite (.eq (v "b") (ch '=')) (seqs [keyId, set "st" (n 1)]) keyChar) valChar

theorem ordinary_ev (id : Nat) (l : Loc) :
    view (ev id ordinary l) = (view l).change ((token l).byte (l "b")) := by
  unfold ordinary Token.byte
  simp only [apply_ite (View.change (view l))]
  apply fork
  · apply fork
    · rw [unseq, keyId_ev]; rfl
    · exact keyChar_ev id l
  · exact val_ev id l

def consume := Stmt.ite (.eq (v "b") endB) .skip
  (.ite (.eq (v "b") (ch ',')) (set "cm" (n 1)) ordinary)

def View.consumeByte (w : View) : View :=
  if w.b == 256 then w
  else if w.b == 44 then { w with stream := { w.stream with pending := 1 } }
  else w.change (w.t.byte w.b)

theorem consume_ev (id : Nat) (l : Loc) :
    view (ev id consume l) = (view l).consumeByte := by
  unfold consume View.consumeByte
  apply fork
  · rfl
  · apply fork
    · rfl
    · exact ordinary_ev id l

/-- The body after the load. First resolve the held comma, then
consume the new byte unless it is TMPFS_END. -/
def events : Stmt := seqs [
  set "e" (n 0), set "g" (n 0),
  .ite (eqv "cm" 1) (.ite isDigit (set "g" (n 1)) (set "e" (n 1))) .skip,
  .ite (.eq (v "b") endB) (set "e" (n 1)) .skip,
  set "cm" (n 0),
  .ite (eqv "g" 1) glue .skip,
  .ite (eqv "e" 1) endOpt .skip,
  consume, set "i" (.add (v "i") (n 1))]

def post := seqs [.ite (eqv "g" 1) glue .skip, .ite (eqv "e" 1) endOpt .skip,
  consume, set "i" (.add (v "i") (n 1))]

def View.tick (w : View) := { w with i := w.i + 1 }

theorem post_ev (id : Nat) (l : Loc) :
    view (ev id post l) =
      let w := if l "g" == 1 then (view l).change (token l).comma else view l
      let w := if l "e" == 1 then (w.result w.stream.finish).clear else w
      w.consumeByte.tick := by
  have inc (a : Loc) : view (ev id (set "i" (.add (v "i") (n 1))) a) = (view a).tick := rfl
  have h (a : Loc) : view (ev id (.ite (eqv "e" 1) endOpt .skip) a) =
      if a "e" == 1 then ((view a).result (view a).stream.finish).clear else view a :=
    fork (end_ev id a) rfl
  unfold post
  rw [unseq, unseq, unseq, seqs, inc, consume_ev, h, ev_if]
  simp only [eqv, Cond.eval, Expr.eval, v, n]
  cases hg : l "g" == 1
  · rfl
  · simp only [↓reduceIte, glue_ev, frame id "e" glue (by decide)]

def mark := Stmt.ite (eqv "cm" 1)
  (.ite isDigit (set "g" (n 1)) (set "e" (n 1))) .skip

def flags (l : Loc) : Loc :=
  let a := upd (upd l "e" 0) "g" 0
  if l "cm" == 1 then
    if decimal (l "b") then upd a "g" 1 else upd a "e" 1
  else a

theorem mark_ev (id : Nat) (l : Loc) :
    ev id mark (upd (upd l "e" 0) "g" 0) = flags l := by
  unfold mark
  rw [ev_if, ev_if]
  rfl

def marked (l : Loc) : Loc :=
  upd (upd (flags l) "e" (if l "b" == 256 then 1 else flags l "e")) "cm" 0

theorem events_ev (id : Nat) (l : Loc) :
    view (ev id events l) = view (ev id post (marked l)) := by
  change view (ev id post (upd (ev id (.ite (.eq (v "b") endB) (set "e" (n 1)) .skip)
    (ev id mark (upd (upd l "e" 0) "g" 0))) "cm" 0)) = _
  rw [mark_ev]
  have h : flags l "b" = l "b" := by unfold flags; split <;> first | rfl | split <;> rfl
  change view (ev id post (upd (upd (flags l) "e"
    (if flags l "b" == 256 then 1 else flags l "e")) "cm" 0)) = _
  rw [h]; rfl

def View.more (w : View) := { w.tick with stream := w.stream.next w.b }

theorem byte_ev (id : Nat) (l : Loc) (hb : (l "b" == 256) = false) :
    view (ev id events l) = (view l).more := by
  rw [events_ev, post_ev]
  have next (w : View) (h : w.b = l "b") :
      w.consumeByte = (if l "b" == 44 then
        { w with stream := { w.stream with pending := 1 } }
        else w.change (w.t.byte (l "b"))) := by
    simp only [View.consumeByte, h, hb, Bool.false_eq_true, ↓reduceIte]
  have expand (a : Answer) (t : Token) (p b : Nat) :
      Stream.next ⟨a,t,p⟩ b =
        let s : Stream := if p == 1 then
          if decimal b then ⟨a,t.comma,p⟩ else { ans := Stream.finish ⟨a,t,p⟩ }
          else ⟨a,t,p⟩
        if b == 44 then { s with pending := 1 }
        else { s with pending := 0, token := s.token.byte b } := rfl
  change _ = { (view l).tick with stream := Stream.next ⟨answer l, token l, l "cm"⟩ (l "b") }
  rw [expand]
  simp only [marked, flags, hb, Bool.false_eq_true, ↓reduceIte]
  cases hc : l "cm" == 1 <;> cases hd : decimal (l "b") <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;>
    rw [next _ rfl] <;> split <;> rfl

theorem endByte_ev (id : Nat) (l : Loc) (hb : l "b" = 256) :
    view (ev id events l) = { (view l).tick with stream := { ans := (view l).stream.finish } } := by
  have done (w : View) (h : w.b = l "b") : w.consumeByte = w := by
    simp [View.consumeByte, h, hb]
  rw [events_ev, post_ev]
  simp only [marked, flags, hb]
  cases hc : l "cm" == 1 <;> rw [done _ rfl] <;> rfl

end Proof
end Files.TmpfsOpts
