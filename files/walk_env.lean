-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_inv

/-!
# files/walk_env.lean

vnode.c's walk beside mounts and unmounts: it arrives where the path
names in every world that answers the walk's questions of the mount
table as the walk was answered.

files/walk_inv.lean's theorem is of a run in which no record of the
mount table changes. Here the run has a second kind of step, the
environment's (`EnvStep`): any change at all to the records' two
words, `mcov` and `mroot`, at any time, any number of times (a
mount, an unmount, on another CPU; files/mtabd.lean's program is one
such environment). Nothing else is the environment's: the list the
records are on is linked at boot and never changes, and a vnode's
`mnt` is written by nothing.

What the walk reads of the table (`reading`), each at one step of
its own. Its crossings are files/mtabd.lean's `mount_up` and
`mount_down` (PLAN.md, u1b3): under the mount lock they look at the
record again and cross only if it is still the reader's.

* `mount_rooted_at(dir)` returning NULL at its first call
  (`Rd.ra dir 0`), and `mount_covering(w)` returning NULL
  (`Rd.cv w 0`). A reader's answer that names a record is no
  reading: the walk acts on it only through the crossing, which
  looks again. The second call of `mount_rooted_at`, after a
  crossing, is of a vnode that `Boot` says is no mount's root: its
  NULL tells the world nothing new.
* the second look of `mount_up`, the record's root read as `r0`: the
  reader's question again, answered the record if `r0` is `dir` and
  NULL if not (`Rd.ra dir (if r0 = dir then m else 0)`); and of
  `mount_down`, the record's covered word read as `c0`
  (`Rd.cv w (if c0 = w then m else 0)`).
* the word the crossing then loads: `m`'s covered word going up
  (`Rd.cov m x`), its root going down (`Rd.root m x`), as memory has
  it at the instant of the load.

A world (`envW`: the tree and the links' texts as memory has them,
and any `ra`, `cv` and records' words whatever) sees a reading
(`Env.Sees`) when it answers the same. `walk_arrives_env`: for every
such world that satisfies `Boot` and sees every reading of the walk,
whenever the walk has ended its `r` and `w` are `walkP`'s answer in
that world. So when the walk's readings fit no one world (a mount
landed between two of them and the walk could tell), nothing is
promised, and when the table did not change the world is the table
(files/walk_inst.lean: each answer is the table's at an instant
between the question's call and its return, and `walk_arrives_tab`
again).

How, with no step of files/walk_own.lean proved again. Memory with
the records' words taken from the world (`sub`) is a memory in which
they never change, so walk_inv.lean's `RO` holds of it at every
instant. A step of the walking CPU that loads no record's word is
the same step over that memory (`step_sub`); at the two crossings'
loads of the other word it is the same step because the world sees
the reading; at their second looks the step is files/walk_inv.lean's
`nx233` and `nx337`, which take what the look answers as a
hypothesis: here the reading the world sees, there the table that
does not change. So outside the readers the old steps apply as they
are (`jk5_step`).
Inside a reader nothing is claimed of what it has read: only that
the CPU is in it, came in where `Jp` held, and has changed no local
but the reader's own (`Win`, by a check of the reader's instructions,
`winOK`); at its last step the reading is what the world sees, which
is `Jp` at the return (NULL: the world's answer; a record: `Jp` there
claims nothing of the world, `Kc.fix` being false). A step of another
CPU or of the environment changes nothing the invariant reads
(`Out`). The environment may also change any word the walk's theorem
does not read (the counts, the lock's owner word): files/walk_run.lean
has files/mtabd.lean's program as that environment.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

variable {n : Nat}

/-! ## The run -/

/-- The environment's step: the records' words change, in any way,
and any word that is none of the walk's footprint (`F`: what its
readers read, its walk state, the two words it hands a name out
through); no CPU moves. -/
def EnvStep (s s' : Sys n) : Prop :=
  s'.cpu = s.cpu ∧ ∀ w, w ∈ F.ro ++ F.pr ++ F.jk → w ≠ "mcov" → w ≠ "mroot" → s'.g w = s.g w

/-- A run of the walk's program beside the environment: at each
instant a CPU's step or the environment's. -/
def IsRunE (S : Nat → Sys n) : Prop :=
  ∀ t, (∃ i v, S (t + 1) = step progL (S t) i v) ∨ EnvStep (S t) (S (t + 1))

/-- What a walk reads of the mount table. -/
inductive Rd where
  | ra (dir m : Nat)
  | cv (w m : Nat)
  | cov (m x : Nat)
  | root (m x : Nat)

/-- The world answers as the walk was answered. -/
def Env.Sees (E : Env) : Rd → Prop
  | .ra d m => E.ra d = m
  | .cv w m => E.cv w = m
  | .cov m x => E.g0 "mcov" m = x
  | .root m x => E.g0 "mroot" m = x

/-- The reading CPU `k` makes in the step from `s` to `s'`: a
reader's NULL at the step that returns it, a crossing's second look
and the word it then loads at the steps that load them. -/
def reading (s s' : Sys n) (k : Fin n) : Option Rd :=
  if 215 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 222 ∧ (s'.cpu k).pc = 222 ∧ (s'.cpu k).l "m" = 0 then
    some (.ra ((s'.cpu k).l "dir") 0)
  else if (s.cpu k).pc = 233 ∧ (s'.cpu k).pc = 234 then
    some (.ra ((s.cpu k).l "dir")
      (if s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "dir" then (s.cpu k).l "m" else 0))
  else if 315 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 326 ∧ (s'.cpu k).pc = 326 ∧ (s'.cpu k).l "m" = 0 then
    some (.cv ((s'.cpu k).l "w") 0)
  else if (s.cpu k).pc = 337 ∧ (s'.cpu k).pc = 338 then
    some (.cv ((s.cpu k).l "w")
      (if s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "w" then (s.cpu k).l "m" else 0))
  else if (s.cpu k).pc = 235 ∧ (s'.cpu k).pc = 236 then
    some (.cov ((s.cpu k).l "m") (s.g "mcov" ((s.cpu k).l "m")))
  else if (s.cpu k).pc = 339 ∧ (s'.cpu k).pc = 340 then
    some (.root ((s.cpu k).l "m") (s.g "mroot" ((s.cpu k).l "m")))
  else none

/-- A world over a memory: the tree's lookup and the links' texts as
the memory has them, the two questions' answers `ra` and `cv`. -/
def envW (g0 : Store) (kids : Nat → List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) : Env :=
  ⟨g0, fun d nm => Ifs.lkOf g0 (kids d) d nm, ra, cv, lt⟩

/-! ## Memory with the world's records -/

/-- A memory with the records' two words from `g0`. -/
def sub (g0 g : Store) : Store := fun w i => if w = "mcov" ∨ w = "mroot" then g0 w i else g w i

def subS (g0 : Store) (s : Sys n) : Sys n := { s with g := sub g0 s.g }

theorem sub_read (g0 g : Store) {w : String} (h1 : w ≠ "mcov") (h2 : w ≠ "mroot") (i : Nat) :
    sub g0 g w i = g w i := by
  simp [sub, h1, h2]

theorem sub_set (g0 g : Store) {w : String} (h1 : w ≠ "mcov") (h2 : w ≠ "mroot") (i a : Nat) :
    sub g0 (g.set w i a) = (sub g0 g).set w i a := by
  funext w' i'
  simp only [sub, Store.set_def]
  by_cases h : w' = "mcov" ∨ w' = "mroot"
  · have hn : ¬ (w' = w ∧ i' = i) := by
      rintro ⟨rfl, _⟩
      rcases h with h | h
      · exact h1 h
      · exact h2 h
    simp [h, hn]
  · simp [h]

/-- The instruction writes no word of a record. -/
def tabFree : Instr → Bool
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => r.name != "mcov" && r.name != "mroot"
  | _ => true

/-- An instruction that writes no record's word and loads none but
what `g0` has there: over the memory with `g0`'s records it does the
same. -/
theorem exec_sub (g0 g : Store) (c : Cpu) (v : Nat) (ins : Instr) (hf : tabFree ins = true)
    (hl : ∀ x r, ins = .load x r → (r.name = "mcov" ∨ r.name = "mroot") →
      g r.name (r.eval c) = g0 r.name (r.eval c)) :
    execInstr (sub g0 g) c v ins = (sub g0 (execInstr g c v ins).1, (execInstr g c v ins).2) := by
  cases ins with
  | load x r =>
    have e : sub g0 g r.name (r.eval c) = g r.name (r.eval c) := by
      unfold sub
      split
      · rename_i ht; exact (hl x r rfl ht).symm
      · rfl
    simp only [execInstr, e]
  | store r e =>
    simp only [tabFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [execInstr, sub_set g0 g hf.1 hf.2]
  | fetchAdd x r e =>
    simp only [tabFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [execInstr, sub_set g0 g hf.1 hf.2, sub_read g0 g hf.1 hf.2]
  | xchg x r e =>
    simp only [tabFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [execInstr, sub_set g0 g hf.1 hf.2, sub_read g0 g hf.1 hf.2]
  | cas x r a b =>
    simp only [tabFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [execInstr, sub_read g0 g hf.1 hf.2]
    by_cases h : g r.name (r.eval c) = a.eval c
    · simp only [h, ite_true, sub_set g0 g hf.1 hf.2]
    · simp only [h, ite_false]
  | assign x e => rfl
  | choose x b => rfl
  | br cd t => rfl
  | jmp t => rfl
  | label t => rfl
  | prim t => rfl
  | fence => rfl
  | «switch» a b => rfl
  | ctxinit a b => rfl

/-- And so the CPU's step. -/
theorem step_sub {g0 : Store} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hi : progL[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) (hf : tabFree ins = true)
    (hl : ∀ x r, ins = .load x r → (r.name = "mcov" ∨ r.name = "mroot") →
      s.g r.name (r.eval (s.cpu k)) = g0 r.name (r.eval (s.cpu k))) :
    subS g0 (step progL s k v) = step progL (subS g0 s) k v := by
  rw [step_plain hi hp, step_plain (s := subS g0 s) hi hp]
  simp only [subS, exec_sub g0 s.g (s.cpu k) v ins hf hl]

def isTabLoad : Instr → Bool
  | .load _ r => r.name == "mcov" || r.name == "mroot"
  | _ => false

theorem free_all : progL.all tabFree = true := by decide

/-- A record's word is loaded at six pcs: four in the two readers,
and the two crossings. -/
theorem tab_pcs : (List.range 492).all (fun p => p == 217 || p == 255 || p == 318 || p == 323 || p == 233 ||
    p == 337 || p == 235 || p == 339 || !((progL[p]?).map isTabLoad).getD false) = true := by decide

theorem i235 : progL[235]? = some (.load "x" (Ref.at "mcov" (.var "m"))) := by decide
theorem i339 : progL[339]? = some (.load "x" (Ref.at "mroot" (.var "m"))) := by decide

variable {E : Env} {K : Kc}

/-- The walking CPU's step outside the readers' loads, over the
memory with the world's records: the same step, when the world sees
what the step reads. -/
theorem step_sim {s : Sys n} {k : Fin n} {v : Nat}
    (h217 : (s.cpu k).pc ≠ 217) (h255 : (s.cpu k).pc ≠ 255) (h318 : (s.cpu k).pc ≠ 318)
    (h323 : (s.cpu k).pc ≠ 323) (h233 : (s.cpu k).pc ≠ 233) (h337 : (s.cpu k).pc ≠ 337)
    (hsee : ∀ r, reading s (step progL s k v) k = some r → E.Sees r) :
    subS E.g0 (step progL s k v) = step progL (subS E.g0 s) k v := by
  cases hi : progL[(s.cpu k).pc]? with
  | none => rw [step_none hi, step_none (s := subS E.g0 s) hi]
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hi)
    have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
    have hf : tabFree ins = true := List.all_eq_true.1 free_all ins (List.mem_of_getElem? hi)
    refine step_sub hi hpl hf (fun x r e ht => ?_)
    subst e
    have hlen : progL.length = 492 := by decide
    have hlt : (s.cpu k).pc < 492 := by
      rcases Nat.lt_or_ge (s.cpu k).pc 492 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by rw [hlen]; exact h)] at hi; cases hi
    have ht' := List.all_eq_true.1 tab_pcs _ (List.mem_range.2 hlt)
    have hT : isTabLoad (.load x r) = true := by simpa [isTabLoad] using ht
    simp only [hi, Option.map_some, Option.getD_some, hT, Bool.not_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq, h217, h255, h318, h323, h233, h337, false_or] at ht'
    rcases ht' with p | p
    · have hi' := hi
      rw [p, i235] at hi'
      injection hi' with hi'
      injection hi' with hx hr
      subst hx hr
      have hpc' : ((step progL s k v).cpu k).pc = 236 := by
        rw [step_cpu_self hi hpl]; simp [execInstr, p]
      have hrd : reading s (step progL s k v) k =
          some (.cov ((s.cpu k).l "m") (s.g "mcov" ((s.cpu k).l "m"))) := by
        simp [reading, p, hpc']
      exact (hsee _ hrd).symm
    · have hi' := hi
      rw [p, i339] at hi'
      injection hi' with hi'
      injection hi' with hx hr
      subst hx hr
      have hpc' : ((step progL s k v).cpu k).pc = 340 := by
        rw [step_cpu_self hi hpl]; simp [execInstr, p]
      have hrd : reading s (step progL s k v) k =
          some (.root ((s.cpu k).l "m") (s.g "mroot" ((s.cpu k).l "m"))) := by
        simp [reading, p, hpc']
      exact (hsee _ hrd).symm

theorem jg_sub {G : Gh} {g0 g : Store} {c : Cpu} : Jg E K G (sub g0 g) c ↔ Jg E K G g c := by
  unfold Jg
  simp [sub]

/-! ## Inside a reader of the table -/

/-- An instruction of a reader of the table, as the invariant needs
it: it writes no memory and no local but `m`, `x` and `c`, and jumps
inside the reader or to its end. -/
def winI (a len : Nat) : Instr → Bool
  | .load x _ | .assign x _ => x == "m" || x == "x" || x == "c"
  | .br _ t => decide (a ≤ t ∧ t ≤ a + len)
  | .jmp t => decide (a ≤ t ∧ t ≤ a + len)
  | _ => false

def winOK (a len : Nat) : Bool :=
  (List.range len).all (fun q => ((progL[a + q]?).map (winI a len)).getD false)

theorem w215 : winOK 215 7 = true := by decide
theorem w253 : winOK 253 7 = true := by decide
theorem w315 : winOK 315 11 = true := by decide

theorem win_exec {a len : Nat} {ins : Instr} (h : winI a len ins = true) (g : Store) (c : Cpu) (v : Nat)
    (hlo : a ≤ c.pc) (hhi : c.pc < a + len) :
    (execInstr g c v ins).1 = g ∧ a ≤ (execInstr g c v ins).2.pc ∧ (execInstr g c v ins).2.pc ≤ a + len ∧
    ∀ y, y ≠ "m" → y ≠ "x" → y ≠ "c" → (execInstr g c v ins).2.l y = c.l y := by
  cases ins <;> simp only [winI, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
  case load x r =>
    refine ⟨rfl, by show a ≤ c.pc + 1; omega, by show c.pc + 1 ≤ a + len; omega, fun y h1 h2 h3 => ?_⟩
    refine upd_ne _ _ _ _ ?_
    rcases h with (h | h) | h <;> rw [h] <;> assumption
  case assign x e =>
    refine ⟨rfl, by show a ≤ c.pc + 1; omega, by show c.pc + 1 ≤ a + len; omega, fun y h1 h2 h3 => ?_⟩
    refine upd_ne _ _ _ _ ?_
    rcases h with (h | h) | h <;> rw [h] <;> assumption
  case br cd t =>
    refine ⟨rfl, ?_, ?_, fun _ _ _ _ => rfl⟩
    · show a ≤ (if cd.eval c then c.pc + 1 else t); split <;> omega
    · show (if cd.eval c then c.pc + 1 else t) ≤ a + len; split <;> omega
  case jmp t => exact ⟨rfl, h.1, h.2, fun _ _ _ _ => rfl⟩

/-- The CPU is inside the reader at `a`, entered where `Jp` held with
locals `l1`; no local but the reader's own has changed. -/
def Win (E : Env) (K : Kc) (a len : Nat) (g : Store) (c : Cpu) : Prop :=
  ∃ G l1, a ≤ c.pc ∧ c.pc < a + len ∧
    Jp E K G a l1 (g "ws_p" K.X) (g "ws_comp" K.X) (g "ws_len" K.X) (g "ws_end" K.X) ∧
    ∀ y, y ≠ "m" → y ≠ "x" → y ≠ "c" → c.l y = l1 y

/-- A step inside a reader: memory as it was, and still inside, or at
its end with the entry's `Jp` and frame. -/
theorem win_self {a len : Nat} (hw : winOK a len = true) {s : Sys n} {k : Fin n}
    (h : Win E K a len s.g (s.cpu k)) (v : Nat) :
    (step progL s k v).g = s.g ∧
    (Win E K a len (step progL s k v).g ((step progL s k v).cpu k) ∨
     ∃ G l1, ((step progL s k v).cpu k).pc = a + len ∧ a ≤ (s.cpu k).pc ∧ (s.cpu k).pc < a + len ∧
       Jp E K G a l1 ((step progL s k v).g "ws_p" K.X) ((step progL s k v).g "ws_comp" K.X)
         ((step progL s k v).g "ws_len" K.X) ((step progL s k v).g "ws_end" K.X) ∧
       ∀ y, y ≠ "m" → y ≠ "x" → y ≠ "c" → ((step progL s k v).cpu k).l y = l1 y) := by
  obtain ⟨G, l1, hlo, hhi, hJ, hfr⟩ := h
  have hq := List.all_eq_true.1 hw ((s.cpu k).pc - a) (List.mem_range.2 (by omega))
  rw [show a + ((s.cpu k).pc - a) = (s.cpu k).pc by omega] at hq
  cases hi : progL[(s.cpu k).pc]? with
  | none => rw [hi] at hq; cases hq
  | some ins =>
    rw [hi] at hq
    simp only [Option.map_some, Option.getD_some] at hq
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hi)
    have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
    obtain ⟨e1, e2, e3, e4⟩ := win_exec hq s.g (s.cpu k) v hlo hhi
    have hg : (step progL s k v).g = s.g := by rw [step_g hi hpl]; exact e1
    have hc : (step progL s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := step_cpu_self hi hpl
    refine ⟨hg, ?_⟩
    rw [hg, hc]
    rcases Nat.lt_or_ge (execInstr s.g (s.cpu k) v ins).2.pc (a + len) with hlt | hge
    · exact .inl ⟨G, l1, e2, hlt, hJ, fun y h1 h2 h3 => by rw [e4 y h1 h2 h3]; exact hfr y h1 h2 h3⟩
    · exact .inr ⟨G, l1, Nat.le_antisymm e3 hge, hlo, hhi, hJ,
        fun y h1 h2 h3 => by rw [e4 y h1 h2 h3]; exact hfr y h1 h2 h3⟩

/-! ## The invariant -/

/-- Where the walking CPU is, outside the readers of the table:
files/walk_inv.lean's `Jk` less its three cases for them. -/
def Jk5 (E : Env) (K : Kc) (s : Sys n) (k : Fin n) : Prop :=
  (∃ G, Jg E K G s.g (s.cpu k)) ∨ In E K 6 beginL s k ∨ In E K 426 beginL s k ∨ In E K 36 componentW s k ∨
  In E K 170 stepKindL s k ∨ In E K 264 Ifs.ifsL s k

structure InvE (E : Env) (K : Kc) (k : Fin n) (s : Sys n) : Prop where
  ro : RO E (sub E.g0 s.g)
  x : (s.cpu k).l "ws" = K.X
  inj : ∀ j, j ≠ k → (s.cpu j).l "ws" ≠ K.X
  j : Jk5 E K (subS E.g0 s) k ∨ Win E K 215 7 s.g (s.cpu k) ∨ Win E K 253 7 s.g (s.cpu k) ∨
    Win E K 315 11 s.g (s.cpu k)

/-- No record's word is loaded where `Jk5` holds. -/
theorem jk5_pc {s : Sys n} {k : Fin n} (h : Jk5 E K s k) :
    (s.cpu k).pc ≠ 217 ∧ (s.cpu k).pc ≠ 255 ∧ (s.cpu k).pc ≠ 318 ∧ (s.cpu k).pc ≠ 323 := by
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases h with ⟨G, hJ⟩ | hin | hin | hin | hin | hin
  · unfold Jg at hJ
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hJ
    · simp only [jp217] at hJ
    · simp only [jp255] at hJ
    · simp only [jp318] at hJ
    · simp only [jp323] at hJ
  all_goals
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc; omega

/-- The walking CPU's step outside the readers of the table, by
files/walk_inv.lean's steps: `Jk5` again, or the CPU was at the first
instruction of a reader of the table. -/
theorem jk5_step (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) {kids : Nat → List Nat} (hT : Tree E kids)
    {k : Fin n} {s : Sys n} (hro : RO E s.g) (hx : (s.cpu k).l "ws" = K.X) (h : Jk5 E K s k) (v : Nat) :
    Jk5 E K (step progL s k v) k ∨
    ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) := by
  have fin : ∀ {a : Nat} {P : List Instr}, Emb progL a P → P.all (quietI F) = true → jumpsIn P = true →
      In E K a P s k →
      (∀ {G g1 c1 m}, Alone P a F (step progL s k v) k g1 c1 m → c1.pc = 0 → RO E g1 →
        Jp E K G a c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X) →
        c1.l "ws" = K.X → (run P m (g1, c1, [])).2.1.pc = P.length →
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      In E K a P (step progL s k v) k ∨ ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k) := by
    intro a P he hq hj hin hexit
    rcases in_self he hq hj hin v with h' | ⟨G, g1, c1, m, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h'
    · exact .inr (hexit h1 h2 h3 h4 h5 h6)
  have pl : (∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => .inl (.inl h')
  have r6 := fun hin => fin e_begin1 q_begin j_begin hin exit_begin1
  have c6 : (In E K 6 beginL (step progL s k v) k ∨
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => h'.elim (fun a => .inl (.inr (.inl a))) pl
  have r426 := fun hin => fin e_begin2 q_begin j_begin hin exit_begin2
  have c426 : (In E K 426 beginL (step progL s k v) k ∨
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => h'.elim (fun a => .inl (.inr (.inr (.inl a)))) pl
  have r36 := fun hin => fin e_component q_component j_component hin exit_component
  have c36 : (In E K 36 componentW (step progL s k v) k ∨
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => h'.elim (fun a => .inl (.inr (.inr (.inr (.inl a))))) pl
  have r170 := fun hin => fin e_stepKind q_stepKind j_stepKind hin exit_stepKind
  have c170 : (In E K 170 stepKindL (step progL s k v) k ∨
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => h'.elim (fun a => .inl (.inr (.inr (.inr (.inr (.inl a)))))) pl
  have r264 := fun hin => fin e_ifs q_ifs j_ifs hin (exit_lookup hT)
  have c264 : (In E K 264 Ifs.ifsL (step progL s k v) k ∨
        ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) →
      Jk5 E K (step progL s k v) k ∨
      ∃ G, Jg E K G s.g (s.cpu k) ∧ ((s.cpu k).pc = 215 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 315 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) :=
    fun h' => h'.elim (fun a => .inl (.inr (.inr (.inr (.inr (.inr a)))))) pl
  rcases h with ⟨G, hJ⟩ | h6 | h426 | h36 | h170 | h264
  · by_cases p215 : (s.cpu k).pc = 215
    · exact .inr ⟨G, hJ, .inl p215⟩
    by_cases p253 : (s.cpu k).pc = 253
    · exact .inr ⟨G, hJ, .inr (.inl p253)⟩
    by_cases p315 : (s.cpu k).pc = 315
    · exact .inr ⟨G, hJ, .inr (.inr (.inl p315))⟩
    by_cases p233 : (s.cpu k).pc = 233
    · exact .inr ⟨G, hJ, .inr (.inr (.inr (.inl p233)))⟩
    by_cases p337 : (s.cpu k).pc = 337
    · exact .inr ⟨G, hJ, .inr (.inr (.inr (.inr p337)))⟩
    by_cases p6 : (s.cpu k).pc = 6
    · exact c6 (r6 (in_enter hJ p6 hro hx (by decide)))
    by_cases p36 : (s.cpu k).pc = 36
    · exact c36 (r36 (in_enter hJ p36 hro hx (by decide)))
    by_cases p170 : (s.cpu k).pc = 170
    · exact c170 (r170 (in_enter hJ p170 hro hx (by decide)))
    by_cases p264 : (s.cpu k).pc = 264
    · exact c264 (r264 (in_enter hJ p264 hro hx (by decide)))
    by_cases p426 : (s.cpu k).pc = 426
    · exact c426 (r426 (in_enter hJ p426 hro hx (by decide)))
    cases hins : progL[(s.cpu k).pc]? with
    | none => rw [step_none hins]; exact .inl (.inl ⟨G, hJ⟩)
    | some ins =>
      have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
      have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
      obtain ⟨G', hG'⟩ := own hB hW hS hA hro hJ hins ⟨p6, p36, p170, p215, p233, p253, p264, p315, p337, p426⟩ (v := v)
      refine .inl (.inl ⟨G', ?_⟩)
      rw [step_g hins hpl, step_cpu_self hins hpl]; exact hG'
  · exact c6 (r6 h6)
  · exact c426 (r426 h426)
  · exact c36 (r36 h36)
  · exact c170 (r170 h170)
  · exact c264 (r264 h264)

/-! ## A step of another CPU, or of the environment -/

/-- A step that is not the walking CPU's, as the invariant sees it:
the CPU as it was, every CPU's `ws`, what nobody writes but the
records' words, and the walk's own words. -/
structure Out (g0 : Store) (x : Nat) (k : Fin n) (s s' : Sys n) : Prop where
  c : s'.cpu k = s.cpu k
  ws : ∀ i, (s'.cpu i).l "ws" = (s.cpu i).l "ws"
  ro : ∀ w, w ∈ F.ro → ∀ i, sub g0 s'.g w i = sub g0 s.g w i
  pr : ∀ w, w ∈ F.pr → s'.g w x = s.g w x

theorem pr_ne {w : String} (hw : w ∈ F.pr) : w ≠ "mcov" ∧ w ≠ "mroot" := by
  simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

theorem out_step {g0 : Store} {x : Nat} {k j : Fin n} {s : Sys n} (hj : j ≠ k)
    (hne : (s.cpu j).l "ws" ≠ x) (v : Nat) : Out g0 x k s (step progL s j v) where
  c := step_cpu_ne (Ne.symm hj)
  ws := fun i => step_X calm s j i v
  ro := fun w hw i => by
    by_cases h : w = "mcov" ∨ w = "mroot"
    · simp [sub, h]
    · have h1 : w ≠ "mcov" := fun e => h (.inl e)
      have h2 : w ≠ "mroot" := fun e => h (.inr e)
      rw [sub_read g0 _ h1 h2, sub_read g0 _ h1 h2]; exact step_ro calm s j v hw i
  pr := fun w hw => step_pr_other calm s j v (F := F) hne hw

theorem out_env {g0 : Store} {x : Nat} {k : Fin n} {s s' : Sys n} (h : EnvStep s s') : Out g0 x k s s' where
  c := by rw [h.1]
  ws := fun i => by rw [h.1]
  ro := fun w hm i => by
    by_cases hw : w = "mcov" ∨ w = "mroot"
    · simp [sub, hw]
    · have h1 : w ≠ "mcov" := fun e => hw (.inl e)
      have h2 : w ≠ "mroot" := fun e => hw (.inr e)
      rw [sub_read g0 _ h1 h2, sub_read g0 _ h1 h2, h.2 w (by simp [hm]) h1 h2]
  pr := fun w hw => by rw [h.2 w (by simp [hw]) (pr_ne hw).1 (pr_ne hw).2]

theorem ro_congr {g g' : Store} (h : ∀ w, w ∈ F.ro → ∀ i, g' w i = g w i) (hro : RO E g) : RO E g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hro
  have e : ∀ w, w ∈ F.ro → g' w = g w := fun w hw => funext (h w hw)
  exact ⟨(e _ (by simp [F])).trans h1, (e _ (by simp [F])).trans h2, (e _ (by simp [F])).trans h3,
    (e _ (by simp [F])).trans h4, (e _ (by simp [F])).trans h5, (e _ (by simp [F])).trans h6,
    (e _ (by simp [F])).trans h7, (e _ (by simp [F])).trans h8, (e _ (by simp [F])).trans h9,
    (e _ (by simp [F])).trans h10, (e _ (by simp [F])).trans h11, (e _ (by simp [F])).trans h12,
    (e _ (by simp [F])).trans h13, (e _ (by simp [F])).trans h14⟩

theorem in_frame {a : Nat} {P : List Instr} {s s' : Sys n} {k : Fin n} (h : In E K a P s k)
    (hc : s'.cpu k = s.cpu k) (hro : ∀ w, w ∈ F.ro → ∀ i, s'.g w i = s.g w i)
    (hpr : ∀ w, w ∈ F.pr → s'.g w K.X = s.g w K.X) : In E K a P s' k := by
  obtain ⟨G, g1, c1, m, hal, h1, h2, h3, h4, h5⟩ := h
  have e : c1.l F.X = K.X := h4
  refine ⟨G, g1, c1, m, ⟨by rw [hc]; exact hal.pc, by rw [hc]; exact hal.l, by rw [hc]; exact hal.id,
    by rw [hc]; exact hal.x, ⟨fun w hw i => by rw [hro w hw i]; exact hal.agree.1 w hw i, fun w hw => ?_⟩⟩,
    h1, h2, h3, h4, h5⟩
  have := hal.agree.2 w hw
  rw [e] at this ⊢
  rw [hpr w hw]; exact this

theorem win_frame {a len : Nat} {g g' : Store} {c : Cpu} (h : Win E K a len g c)
    (hpr : ∀ w, w ∈ F.pr → g' w K.X = g w K.X) : Win E K a len g' c := by
  obtain ⟨G, l1, hlo, hhi, hJ, hfr⟩ := h
  refine ⟨G, l1, hlo, hhi, ?_, hfr⟩
  rw [hpr _ (by simp [F]), hpr _ (by simp [F]), hpr _ (by simp [F]), hpr _ (by simp [F])]
  exact hJ

/-- The invariant is kept by a step that is not the walking CPU's. -/
theorem inv_out {k : Fin n} {s s' : Sys n} (h : InvE E K k s) (ho : Out E.g0 K.X k s s') : InvE E K k s' := by
  refine ⟨ro_congr ho.ro h.ro, by rw [ho.ws]; exact h.x, fun j hj => by rw [ho.ws]; exact h.inj j hj, ?_⟩
  have hpr' : ∀ w, w ∈ F.pr → (subS E.g0 s').g w K.X = (subS E.g0 s).g w K.X := fun w hw => by
    show sub E.g0 s'.g w K.X = sub E.g0 s.g w K.X
    rw [sub_read _ _ (pr_ne hw).1 (pr_ne hw).2, sub_read _ _ (pr_ne hw).1 (pr_ne hw).2]; exact ho.pr w hw
  have hc' : (subS E.g0 s').cpu k = (subS E.g0 s).cpu k := ho.c
  rcases h.j with (⟨G, hJ⟩ | h6 | h426 | h36 | h170 | h264) | hw | hw | hw
  · refine .inl (.inl ⟨G, ?_⟩)
    unfold Jg at hJ ⊢
    rw [hc', hpr' _ (by simp [F]), hpr' _ (by simp [F]), hpr' _ (by simp [F]), hpr' _ (by simp [F])]
    exact hJ
  · exact .inl (.inr (.inl (in_frame h6 hc' ho.ro hpr')))
  · exact .inl (.inr (.inr (.inl (in_frame h426 hc' ho.ro hpr'))))
  · exact .inl (.inr (.inr (.inr (.inl (in_frame h36 hc' ho.ro hpr')))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl (in_frame h170 hc' ho.ro hpr'))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (in_frame h264 hc' ho.ro hpr'))))))
  · exact .inr (.inl (by rw [ho.c]; exact win_frame hw ho.pr))
  · exact .inr (.inr (.inl (by rw [ho.c]; exact win_frame hw ho.pr)))
  · exact .inr (.inr (.inr (by rw [ho.c]; exact win_frame hw ho.pr)))

/-! ## The walking CPU's step -/

/-- A step inside a reader of the table keeps the invariant, given
what its last step leaves. -/
theorem win_fin {a len : Nat} (hw : winOK a len = true) {k : Fin n} {s : Sys n} (h : InvE E K k s)
    (hwin : Win E K a len s.g (s.cpu k)) (v : Nat)
    (hin : Win E K a len (step progL s k v).g ((step progL s k v).cpu k) →
      Jk5 E K (subS E.g0 (step progL s k v)) k ∨ Win E K 215 7 (step progL s k v).g ((step progL s k v).cpu k) ∨
      Win E K 253 7 (step progL s k v).g ((step progL s k v).cpu k) ∨
      Win E K 315 11 (step progL s k v).g ((step progL s k v).cpu k))
    (hexit : ∀ G l1, ((step progL s k v).cpu k).pc = a + len → a ≤ (s.cpu k).pc → (s.cpu k).pc < a + len →
      Jp E K G a l1 ((step progL s k v).g "ws_p" K.X) ((step progL s k v).g "ws_comp" K.X)
        ((step progL s k v).g "ws_len" K.X) ((step progL s k v).g "ws_end" K.X) →
      (∀ y, y ≠ "m" → y ≠ "x" → y ≠ "c" → ((step progL s k v).cpu k).l y = l1 y) →
      ∃ G', Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)) :
    InvE E K k (step progL s k v) := by
  obtain ⟨hg, hs⟩ := win_self hw hwin v
  refine ⟨by rw [hg]; exact h.ro, by rw [show "ws" = F.X from rfl, step_X calm]; exact h.x,
    fun j hj => by rw [show "ws" = F.X from rfl, step_X calm]; exact h.inj j hj, ?_⟩
  rcases hs with hs | ⟨G, l1, h1, h2, h3, h4, h5⟩
  · exact hin hs
  · obtain ⟨G', hG'⟩ := hexit G l1 h1 h2 h3 h4 h5
    exact .inl (.inl ⟨G', jg_sub.2 hG'⟩)

theorem win_enter {a len : Nat} {s : Sys n} {k : Fin n} {G : Gh} (hJ : Jg E K G s.g (s.cpu k))
    (hpc : (s.cpu k).pc = a) (hlen : 0 < len) : Win E K a len s.g (s.cpu k) := by
  unfold Jg at hJ
  rw [hpc] at hJ
  exact ⟨G, (s.cpu k).l, by omega, by omega, hJ, fun _ _ _ _ => rfl⟩

/-- The invariant is kept by a step of the walking CPU, when the
world sees what the step reads of the table. -/
theorem inv_self (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) {kids : Nat → List Nat} (hT : Tree E kids)
    (hfix : K.fix = false) {k : Fin n} {s : Sys n} (h : InvE E K k s) (v : Nat)
    (hsee : ∀ r, reading s (step progL s k v) k = some r → E.Sees r) : InvE E K k (step progL s k v) := by
  -- the three readers of the table: NULL is the world's answer; a
  -- record's says nothing of the world yet
  have f215 : Win E K 215 7 s.g (s.cpu k) → InvE E K k (step progL s k v) := fun hwin =>
    win_fin w215 h hwin v (fun a => .inr (.inl a)) (fun G l1 hpc' hlo hhi hJ hfr => by
      simp only [jp215] at hJ
      have hd : ((step progL s k v).cpu k).l "dir" = l1 "dir" := hfr _ (by decide) (by decide) (by decide)
      have h0 : ((step progL s k v).cpu k).l "m" = 0 → E.ra G.cur = 0 := fun hm => by
        have hrd : reading s (step progL s k v) k = some (.ra (((step progL s k v).cpu k).l "dir") 0) := by
          simp [reading, hpc', hlo, hhi, hm]
        have hsees : E.ra (((step progL s k v).cpu k).l "dir") = 0 := hsee _ hrd
        rw [hd, hJ.2] at hsees; exact hsees
      refine ⟨G, ?_⟩
      unfold Jg
      rw [hpc']
      simp only [Nat.reduceAdd, jp222]
      exact ⟨⟨sn_frame hJ.1.1 (fr3 hfr _ (by decide) (by decide) (by decide)), hJ.1.2⟩,
        .inl ⟨by rw [hd]; exact hJ.2, h0⟩, fun f => by rw [hfix] at f; cases f⟩)
  have f253 : Win E K 253 7 s.g (s.cpu k) → InvE E K k (step progL s k v) := fun hwin =>
    win_fin w253 h hwin v (fun a => .inr (.inr (.inl a))) (fun G l1 hpc' hlo hhi hJ hfr => by
      simp only [jp253] at hJ
      have hd : ((step progL s k v).cpu k).l "dir" = l1 "dir" := hfr _ (by decide) (by decide) (by decide)
      refine ⟨G, ?_⟩
      unfold Jg
      rw [hpc']
      simp only [Nat.reduceAdd, jp260]
      exact ⟨⟨sn_frame hJ.1.1 (fr3 hfr _ (by decide) (by decide) (by decide)), hJ.1.2⟩,
        by rw [hd]; exact hJ.2.1, fun _ => hJ.2.2, fun f => by rw [hfix] at f; cases f⟩)
  have f315 : Win E K 315 11 s.g (s.cpu k) → InvE E K k (step progL s k v) := fun hwin =>
    win_fin w315 h hwin v (fun a => .inr (.inr (.inr a))) (fun G l1 hpc' hlo hhi hJ hfr => by
      simp only [jp315] at hJ
      obtain ⟨hL183, hwn, hr0, _⟩ := hJ
      have fw : ((step progL s k v).cpu k).l "w" = l1 "w" := hfr _ (by decide) (by decide) (by decide)
      have fr : ((step progL s k v).cpu k).l "r" = l1 "r" := hfr _ (by decide) (by decide) (by decide)
      have h0 : ((step progL s k v).cpu k).l "m" = 0 → E.cv (((step progL s k v).cpu k).l "w") = 0 := fun hm => by
        have hrd : reading s (step progL s k v) k = some (.cv (((step progL s k v).cpu k).l "w") 0) := by
          simp [reading, hpc', hlo, hhi, hm]
        exact hsee _ hrd
      refine ⟨G, ?_⟩
      unfold Jg
      rw [hpc']
      simp only [Nat.reduceAdd, jp326]
      exact ⟨⟨sc_frame hL183.1.1.1 (fr3 hfr _ (by decide) (by decide) (by decide)), by rw [fr]; exact hr0,
        by rw [fw]; exact l183_found hL183 hwn⟩, h0, fun f => by rw [hfix] at f; cases f⟩)
  have hx' : ((step progL s k v).cpu k).l "ws" = K.X := by
    rw [show "ws" = F.X from rfl, step_X calm]; exact h.x
  have hinj' : ∀ j, j ≠ k → ((step progL s k v).cpu j).l "ws" ≠ K.X := fun j hj => by
    rw [show "ws" = F.X from rfl, step_X calm]; exact h.inj j hj
  rcases h.j with h5 | hw | hw | hw
  · rcases jk5_step hB hW hS hA hT (s := subS E.g0 s) h.ro h.x h5 v with h5' | ⟨G, hJ, hp⟩
    · obtain ⟨p1, p2, p3, p4⟩ := jk5_pc h5
      by_cases p233 : (s.cpu k).pc = 233
      · -- the second look in `mount_up`: the world sees its answer
        rcases h5 with ⟨G, hJ⟩ | hin | hin | hin | hin | hin
        · have hJ' : Jg E K G s.g (s.cpu k) := jg_sub.1 hJ
          have hins := i233
          rw [← p233] at hins
          have hpc' : ((step progL s k v).cpu k).pc = 234 := by
            rw [step_cpu_self hins rfl]; simp [execInstr, p233]
          have hrd : reading s (step progL s k v) k = some (.ra ((s.cpu k).l "dir")
              (if s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "dir" then (s.cpu k).l "m" else 0)) := by
            simp [reading, p233, hpc']
          obtain ⟨G', hG'⟩ := nx233 (v := v) p233 hJ' (hsee _ hrd)
          refine ⟨by rw [step_g hins rfl]; exact h.ro, hx', hinj', .inl (.inl ⟨G', jg_sub.2 ?_⟩)⟩
          show Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)
          rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
        all_goals
          obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
          have hpc := hal.pc
          have l1 : beginL.length = 16 := by decide
          have l2 : componentW.length = 48 := by decide
          have l3 : stepKindL.length = 26 := by decide
          have l7 : Ifs.ifsL.length = 33 := by decide
          have hc : ((subS E.g0 s).cpu k).pc = 233 := p233
          omega
      by_cases p337 : (s.cpu k).pc = 337
      · rcases h5 with ⟨G, hJ⟩ | hin | hin | hin | hin | hin
        · have hJ' : Jg E K G s.g (s.cpu k) := jg_sub.1 hJ
          have hins := i337
          rw [← p337] at hins
          have hpc' : ((step progL s k v).cpu k).pc = 338 := by
            rw [step_cpu_self hins rfl]; simp [execInstr, p337]
          have hrd : reading s (step progL s k v) k = some (.cv ((s.cpu k).l "w")
              (if s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "w" then (s.cpu k).l "m" else 0)) := by
            simp [reading, p337, hpc']
          obtain ⟨G', hG'⟩ := nx337 (v := v) p337 hJ' (hsee _ hrd)
          refine ⟨by rw [step_g hins rfl]; exact h.ro, hx', hinj', .inl (.inl ⟨G', jg_sub.2 ?_⟩)⟩
          show Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)
          rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
        all_goals
          obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
          have hpc := hal.pc
          have l1 : beginL.length = 16 := by decide
          have l2 : componentW.length = 48 := by decide
          have l3 : stepKindL.length = 26 := by decide
          have l7 : Ifs.ifsL.length = 33 := by decide
          have hc : ((subS E.g0 s).cpu k).pc = 337 := p337
          omega
      have hsim := step_sim (E := E) (s := s) p1 p2 p3 p4 p233 p337 hsee
      have hro := ro_step (E := E) (s := subS E.g0 s) h.ro k v
      rw [← hsim] at h5' hro
      exact ⟨hro, hx', hinj', .inl h5'⟩
    · have hJ' : Jg E K G s.g (s.cpu k) := jg_sub.1 hJ
      rcases hp with p | p | p | p | p
      · exact f215 (win_enter hJ' p (by decide))
      · exact f253 (win_enter hJ' p (by decide))
      · exact f315 (win_enter hJ' p (by decide))
      · have p : (s.cpu k).pc = 233 := p
        have hins := i233
        rw [← p] at hins
        have hpc' : ((step progL s k v).cpu k).pc = 234 := by
          rw [step_cpu_self hins rfl]; simp [execInstr, p]
        have hrd : reading s (step progL s k v) k = some (.ra ((s.cpu k).l "dir")
            (if s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "dir" then (s.cpu k).l "m" else 0)) := by
          simp [reading, p, hpc']
        obtain ⟨G', hG'⟩ := nx233 (v := v) p hJ' (hsee _ hrd)
        refine ⟨by rw [step_g hins rfl]; exact h.ro, hx', hinj', .inl (.inl ⟨G', jg_sub.2 ?_⟩)⟩
        show Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)
        rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
      · have p : (s.cpu k).pc = 337 := p
        have hins := i337
        rw [← p] at hins
        have hpc' : ((step progL s k v).cpu k).pc = 338 := by
          rw [step_cpu_self hins rfl]; simp [execInstr, p]
        have hrd : reading s (step progL s k v) k = some (.cv ((s.cpu k).l "w")
            (if s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "w" then (s.cpu k).l "m" else 0)) := by
          simp [reading, p, hpc']
        obtain ⟨G', hG'⟩ := nx337 (v := v) p hJ' (hsee _ hrd)
        refine ⟨by rw [step_g hins rfl]; exact h.ro, hx', hinj', .inl (.inl ⟨G', jg_sub.2 ?_⟩)⟩
        show Jg E K G' (step progL s k v).g ((step progL s k v).cpu k)
        rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
  · exact f215 hw
  · exact f253 hw
  · exact f315 hw

/-! ## The theorem -/

theorem ro_init {g : Store} (h : ∀ w, w ≠ "mcov" → w ≠ "mroot" → E.g0 w = g w) : RO E (sub E.g0 g) := by
  have e : ∀ w, sub E.g0 g w = E.g0 w := fun w => by
    funext i
    unfold sub
    split
    · rfl
    · rename_i hn
      rw [h w (fun e => hn (.inl e)) (fun e => hn (.inr e))]
  exact ⟨e _, e _, e _, e _, e _, e _, e _, e _, e _, e _, e _, e _, e _, e _⟩

/-- The invariant at every instant up to `T`, of a run in which the
world sees every reading the walk makes before `T`. -/
theorem inv_run (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) {kids : Nat → List Nat} (hT : Tree E kids)
    (hfix : K.fix = false) {k : Fin n} {S : Nat → Sys n} (hr : IsRunE S) (h0 : InvE E K k (S 0)) (T : Nat)
    (hsee : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → E.Sees r) :
    ∀ t, t ≤ T → InvE E K k (S t)
  | 0, _ => h0
  | t + 1, ht => by
    have ih := inv_run hB hW hS hA hT hfix hr h0 T hsee t (by omega)
    rcases hr t with ⟨i, v, e⟩ | henv
    · by_cases hik : i = k
      · subst hik
        rw [e]
        exact inv_self hB hW hS hA hT hfix ih v (fun r hrd => hsee t (by omega) r (by rw [e]; exact hrd))
      · rw [e]
        exact inv_out ih (out_step hik (ih.inj i hik) v)
    · exact inv_out ih (out_env henv)

/-- What a walk was given, as the invariant's constants: for either
walk, with its answer and the text it hands out. -/
def kcZ (c : Cpu) (text : List Nat) (par : Bool) (A : Res × List Nat) : Kc :=
  ⟨c.l "root", c.l "start", c.l "path", c.l "ws", text, decide (c.l "follow" ≠ 0), A.1, par, A.2, false⟩

/-- The same for a walk to the last component. -/
def kcOf (c : Cpu) (text : List Nat) (A : Res) : Kc := kcZ c text false (A, [])

/-- The invariant at `T`, of either walk from its top (`par`: to the
parent, `want_last` zero), in a world that sees every reading the walk
makes before `T`. -/
theorem inv_envZ (par : Bool) (kids : Nat → List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) (g0 : Store)
    (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : par = true ↔ ((S 0).cpu k).l "want_last" = 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hsee : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → (envW g0 kids lt ra cv).Sees r) :
    InvE (envW g0 kids lt ra cv) (kcZ ((S 0).cpu k) text par
      (walkPz par (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
        (decide (((S 0).cpu k).l "follow" ≠ 0)) text)) k (S T) := by
  let E : Env := envW g0 kids lt ra cv
  let K : Kc := kcZ ((S 0).cpu k) text par
    (walkPz par E.W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") (decide (((S 0).cpu k).l "follow" ≠ 0)) text)
  have e0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → E.g0 w = (S 0).g w := hg0
  have hTr : Tree E kids :=
    ⟨fun d => by
      show Ifs.Sib g0 (g0 "ichild" d) (kids d)
      rw [hg0 "ichild" (by decide) (by decide)]
      exact sib_congr (hg0 "inext" (by decide) (by decide)) (htree d), fun _ _ => rfl⟩
  have hbytes : ∀ i, g0 "pbyte" i = (S 0).g "pbyte" i := fun i => by rw [hg0 "pbyte" (by decide) (by decide)]
  have hW : Lnk E :=
    ⟨by show g0 "islnk" 0 = 0; rw [hg0 "islnk" (by decide) (by decide)]; exact hl0,
     fun v hv => by
      have hv' : (S 0).g "islnk" v ≠ 0 := by
        rw [← hg0 "islnk" (by decide) (by decide)]; exact hv
      show Str g0 (g0 "vlink" v) (lt v)
      rw [hg0 "vlink" (by decide) (by decide)]
      exact Str.congr hbytes (hlt v hv')⟩
  have hS' : Str E.g0 K.path K.s := Str.congr hbytes hS
  have h0 : InvE E K k (S 0) := by
    refine ⟨ro_init e0, rfl, hX, .inl (.inl ⟨⟨0, [], 0, [], 0, 0⟩, ?_⟩)⟩
    show Jg E K _ (sub g0 (S 0).g) ((S 0).cpu k)
    unfold Jg; rw [hpc]; simp only [jp0]
    exact ⟨⟨rfl, rfl, rfl, hwl, by simp [K, kcZ]⟩, rfl⟩
  exact inv_run (K := K) hB hW hS' rfl hTr rfl hr h0 T hsee T (Nat.le_refl _)

/-- The same of a walk to the last component. -/
theorem inv_env (kids : Nat → List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) (g0 : Store)
    (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hsee : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → (envW g0 kids lt ra cv).Sees r) :
    InvE (envW g0 kids lt ra cv) (kcOf ((S 0).cpu k) text
      (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
        (decide (((S 0).cpu k).l "follow" ≠ 0)) text)) k (S T) := by
  have := inv_envZ false kids lt ra cv g0 S k text T hr hg0 hpc (by simpa using hwl) hS hl0 hlt hX htree hB hsee
  rw [walkPz_false] at this
  exact this

/-- vnode.c's walk beside mounts and unmounts. For a CPU `k` that
starts at the walk's top with a path whose text is `text`, over a
tree whose directories' children are the lists `kids` and links whose
texts are `lt`, in a run in which the environment changes the mount
records' words at will: for every world over that tree (`g0`: memory
as the run began but for the records' words, which are any; `ra` and
`cv` any) that satisfies `Boot` and sees every reading of the walk
before `T`, if the walk has ended at `T` its `r` and `w` are
`walkP`'s answer in that world. -/
theorem walk_arrives_env (kids : Nat → List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) (g0 : Store)
    (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hsee : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → (envW g0 kids lt ra cv).Sees r)
    (hend : ((S T).cpu k).pc = 492) :
    Arrived (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
      (decide (((S 0).cpu k).l "follow" ≠ 0)) text) ((S T).cpu k).l := by
  have hinv := inv_env kids lt ra cv g0 S k text T hr hg0 hpc hwl hS hl0 hlt hX htree hB hsee
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases hinv.j with (⟨G, hJ⟩ | hin | hin | hin | hin | hin) | hw | hw | hw
  · have hJ' : Jg _ _ G (S T).g ((S T).cpu k) := jg_sub.1 hJ
    unfold Jg at hJ'; rw [hend] at hJ'; simp only [jp492] at hJ'
    exact hJ'.2
  iterate 5
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc
    have hc : ((subS (envW g0 kids lt ra cv).g0 (S T)).cpu k).pc = 492 := hend
    omega
  all_goals
    obtain ⟨G, l1', hlo, hhi, _, _⟩ := hw
    omega

/-- info: 'Files.Walk.walk_arrives_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_env

end Files.Walk
