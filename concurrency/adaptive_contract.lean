-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Call
import model.Progress
import model.Flag
import concurrency.adaptive_outlive

/-!
# concurrency/adaptive_contract.lean

The adaptive lock's contract with its callers, as statements
(concurrency/INVARIANTS.md, "The adaptive lock's contract"; PLAN.md,
"x-calls-by-contract", "x-seal-lock"). This module says what the two
sides hold and IMPORTS NOTHING OF THE REAL LOCK: every statement
here is of the abstract bodies (concurrency/adaptive_spec.lean), of
the lock's own names, or of whatever bodies and maps are given
(`contractWith`, `Behind`). The contract's data for the present
bodies (`lockContract`), the one check of them (`lockContract_ok`)
and the proofs that they meet what is stated here (`callee`,
`present_behind`, `Caller.frame`, `present_live`) are the leaves',
concurrency/adaptive_call.lean and adaptive_present.lean. So the
statements do not move when the bodies do; tools/contractpin.py
fails the build if one changes without its recorded decision, and
tools/sealcheck.py if this module comes to import the real bodies.

The lock's side, `Callee`. To a caller a call of the lock IS its abstract body, in
every safety property of the caller's kept words and locals
(`Callee.frame`: every state reached with the real bodies projects to
a state reached with the abstract ones; the real bodies write the
owner word at the two instructions the abstract ones do and
otherwise only the lock's own words). What the abstract bodies do is
said as one atomic step each, not as a precondition and a
postcondition over a body: between any two instructions of an
acquire other CPUs run, and the only assertion about the owner word
that survives them is the one made by the step that writes it.

* `acquire_step`: the compare-and-swap. On a free lock the caller's
  thread is the owner and the test that follows returns; on a held
  one no word changes and it does not return.
* `release_step`: the exchange. The lock is free.
* `abs_writes`: the abstract bodies write no other word.

The caller's side, `Caller`: what a client holds for the contract to
be its lock. It reads nothing that is the lock's own (`own`: its
locals and words are not the bodies', and it reaches the lock only by
the two calls; stated with the lock's own names alone, `lockKeep`,
and the pass the present contract asks is the same pass:
adaptive_call.lean's `respects_keep`); it calls as a thread (`thread`: `current` of its CPU
is not THREAD_NONE, or a taken lock would look free); it releases
only a lock it holds (`holder`); and the lock's memory is live across
each call (`alive`, concurrency/adaptive_outlive.lean's
`LockOutlives`). Not statements of this model, and so not fields:
that the caller is not in interrupt context, has interrupts on and
holds no core lock, and takes the lock's class in LOCKORDER's order.
They are checked on every acquire in the kernel that runs
(concurrency/lockorder.c) and listed in INVARIANTS.md's page.

What a caller that holds its side has, beside the frame, is a
postcondition in the one form that is true of a lock: `owner_step`,
every change of an owner word is an acquire's compare-and-swap of a
free lock by the thread that then owns it, or a release's exchange;
and `Caller.held`, a held lock's owner word is changed by no step of
a CPU whose thread is not the owner. "It is the owner until it
releases" is proved here once too, for a client that declares its
sections (`Sections`: for each acquire, the pcs from its return to
the releases that end it, and the lock's name there) and whose
abstract program's text passes one check (`Sections.ok`):
`Sections.owns`, a CPU in a section's owner word is its thread, and
`Sections.mutex`, two CPUs in sections of one lock are one. Sections
nest. A client's own invariant for the same (adaptive_spec.lean's
`holds`) is then a corollary: `counter_mutex`.

Other bodies behind the same contract: `Behind`, and what the
lending lock's family owes for its bodies to stand there,
`LendingOwes`. `Behind` asks the lock's side, that the maps send
every instruction of a body inside its abstract one (what the
lifetime hypothesis reads), and that neither body writes the
interrupt flag (`unmasked`; model/Flag.lean), so that "no lock above
the core is touched masked" is asked of any bodies that come.
Statements; their proofs are of bodies and stand beside the bodies:
adaptive_present.lean's `present_behind` is `Behind` of the present
ones, and adaptive_lending.lean's `lending_owes` is `LendingOwes` of
the lending ones (lendlock2's), all three of its clauses.

The liveness side, `Live`: that a wanted lock is taken, within a
bound. Refinement does not carry it (a real body that never returns
is a stutter); it is a theorem of the lock's own program
(concurrency/adaptive_progress.lean, `acquire_bounded_from`), and
adaptive_present.lean's `present_live` is that theorem in the
contract's words.
-/

set_option warningAsError true

namespace Concurrency.Adaptive.Spec
open Model Model.Call Model.Wait

/-! ## The lock's side -/

/-- The abstract acquire's one write: the compare-and-swap. -/
def acqCas : Instr := .cas "old" (ownerOf (.var "l")) cNONE (.var "self")
/-- The abstract release: the exchange. -/
def relXchg : Instr := .xchg "_" (ownerOf (.var "l")) cNONE

/-- The contract with the bodies `acq` and `rel` in the real ones'
place: the same two calls with the same abstract bodies. -/
def contractWith (acq rel : Stmt) (mapA mapR : List Nat) (privW privL : List String) : Contract :=
  { privW := privW
    privL := privL
    specs := [⟨absAcquire, acq, mapA⟩, ⟨absRelease, rel, mapR⟩] }

/-- **The lock's side of the contract**, of a contract `K`: its calls
are the two, with the abstract bodies every client's proof is over;
its real bodies refine them, checked of the lock alone; and the
lock's own words and locals are still its own. -/
structure Callee (K : Contract) : Prop where
  calls : K.specs.map (·.abs) = [absAcquire, absRelease]
  bodies : K.ok = true
  words : ∀ w ∈ privateWords, w ∈ K.privW
  locals : ∀ x ∈ privateLocals, x ∈ K.privL

/-- **The frame.** A client whose instructions read nothing that is
the lock's own cannot tell the real bodies from the abstract ones in
any safety property of what it keeps: every state it reaches with the
real bodies projects to a state it reaches with the abstract ones, by
the map constructed from its statement. No check of the client with
the real bodies is run (model/Call.lean, `Contract.refines`). -/
theorem Callee.frame {K : Contract} (h : Callee K) (sA : Stmt)
    (hr : respects (K.rmap sA) (compile sA 0) = true) {n : Nat} {s : Sys n}
    (hreach : Reach (compile (K.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧ (K.rmap sA).absS s = (K.rmap sA).projS s' :=
  K.refines h.bodies sA hr hreach

/-- **Acquire, as one atomic step.** The abstract acquire's
compare-and-swap, by a CPU whose locals `l` and `self` name the lock
and its thread: on a free lock the owner word becomes the thread, no
other word changes, and `old` is THREAD_NONE, so the test that
follows returns; on a held lock memory is as it was and `old` is not
THREAD_NONE, so it does not return. -/
theorem acquire_step (g : Store) (c : Cpu) (v : Nat) :
    (g "owner" (c.l "l") = 0 →
      (execInstr g c v acqCas).1 = g.set "owner" (c.l "l") (c.l "self") ∧
      (execInstr g c v acqCas).2.l "old" = 0) ∧
    (g "owner" (c.l "l") ≠ 0 →
      (execInstr g c v acqCas).1 = g ∧ (execInstr g c v acqCas).2.l "old" ≠ 0) := by
  constructor <;> intro h <;>
    simp [acqCas, execInstr, ownerOf, cNONE, Expr.eval, h]

/-- **Release, as one atomic step.** The exchange: the lock's owner
word is THREAD_NONE and no other word changes. -/
theorem release_step (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v relXchg).1 = g.set "owner" (c.l "l") 0 := by
  simp [relXchg, execInstr, ownerOf, cNONE, Expr.eval]

/-- The abstract bodies write shared memory at those two instructions
and nowhere else. -/
theorem abs_writes :
    (compile absAcquire 0 ++ compile absRelease 0).all
      (fun ins => ins.wref?.isNone || ins == acqCas || ins == relXchg) = true := by decide

/-! ## The caller's side -/

/-- The sites, strictly: `Sites.ok`, and an owner word is written
only by an acquire's compare-and-swap or by a release's exchange.
(`Sites.ok` lets the pc after a release write one, which is where the
real release's later instructions stand and they write none.) -/
def Sites.strict (S : Sites) (prog : List Instr) : Bool :=
  S.ok prog &&
  allPcs prog (fun pc ins =>
    match ins.wref? with
    | some r => r.name != "owner" || S.acq.any (fun b => pc == b + 3) || S.rel.contains pc
    | none => true)

/-- **The caller's side of the contract**: what a client `sA`, written
with the abstract bodies, holds, of every state it reaches. `S` is
where it calls the lock and `live` says a lock's memory is live. -/
structure Caller (sA : Stmt) (S : Sites) (live : Store → Nat → Prop) : Prop where
  /-- Its instructions read nothing that is the lock's own. -/
  own : respects lockKeep (compile sA 0) = true
  /-- The sites are its calls of the lock, and nothing else writes an
  owner word. -/
  sites : S.strict (compile sA 0) = true
  /-- It calls as a thread. -/
  thread : ∀ {n : Nat} {s : Sys n}, Reach (compile sA 0) (init n) s →
    ∀ c : Fin n, S.inCall (s.cpu c).pc = true → s.g "current" (s.cpu c).id ≠ 0
  /-- It releases only a lock its thread holds. -/
  holder : ∀ {n : Nat} {s : Sys n}, Reach (compile sA 0) (init n) s →
    ∀ c : Fin n, (s.cpu c).pc ∈ S.rel →
      s.g "owner" ((s.cpu c).l "l") = s.g "current" (s.cpu c).id
  /-- The lock outlives its calls. -/
  alive : ∀ {n : Nat} {s : Sys n}, Reach (compile sA 0) (init n) s → LockOutlives S live s

theorem acq_at (b : Nat) : (compile absAcquire b)[3]? = some acqCas := rfl

/-- **Who writes an owner word.** In a program whose sites are strict,
a step that changes the owner word of lock `l` is by a CPU whose `l`
is that lock, and is an acquire's compare-and-swap that found the
lock free and left the CPU's `self` its owner, or a release's
exchange, which left it free. -/
theorem owner_step {n : Nat} {prog : List Instr} {S : Sites} (hS : S.strict prog = true)
    (s : Sys n) (k : Fin n) (v : Nat) (l : Nat)
    (hne : (step prog s k v).g "owner" l ≠ s.g "owner" l) :
    (s.cpu k).l "l" = l ∧
    ((s.g "owner" l = 0 ∧ (step prog s k v).g "owner" l = (s.cpu k).l "self" ∧
        ∃ b ∈ S.acq, (s.cpu k).pc = b + 3) ∨
     ((step prog s k v).g "owner" l = 0 ∧ (s.cpu k).pc ∈ S.rel)) := by
  simp only [Sites.strict, Sites.ok, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hacq, hrel⟩, -⟩, hw⟩ := hS
  cases hins : prog[(s.cpu k).pc]? with
  | none => rw [step_none hins] at hne; exact absurd rfl hne
  | some ins =>
    by_cases hp : ins.plain = true
    · rw [step_plain hins hp] at hne ⊢
      simp only at hne ⊢
      have hex : ∃ r, ins.wref? = some r ∧ "owner" = r.name ∧ l = r.eval (s.cpu k) := by
        apply Classical.byContradiction
        intro hno
        exact hne (exec_g_frame ins s.g (s.cpu k) v (fun r hr hc => hno ⟨r, hr, hc.1, hc.2⟩))
      obtain ⟨r, hr, hname, hl⟩ := hex
      have hat := allPcs_at hw hins
      simp only [hr, ← hname, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq, List.contains_iff_mem] at hat
      rcases hat with ⟨b, hb, hpc⟩ | hpc
      · -- an acquire's compare-and-swap
        have hcode := of_decide_eq_true (List.all_eq_true.1 hacq b hb)
        have h3 : prog[b + 3]? = some acqCas := by
          have := congrArg (fun L => L[3]?) hcode
          simp only [List.getElem?_take, acqLen_eq, List.getElem?_drop] at this
          rw [acq_at] at this
          simpa using this
        rw [hpc, h3] at hins
        cases hins
        have hl' : l = (s.cpu k).l "l" := by
          simpa [ownerOf, Expr.eval] using
            (show l = (ownerOf (.var "l")).eval (s.cpu k) from by
              have : r = ownerOf (.var "l") := by simpa [acqCas, Instr.wref?] using hr.symm
              rw [← this]; exact hl)
        subst hl'
        refine ⟨rfl, Or.inl ?_⟩
        by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
        · exact ⟨h0, by rw [((acquire_step s.g (s.cpu k) v).1 h0).1]; simp, b, hb, hpc⟩
        · exact absurd (by rw [((acquire_step s.g (s.cpu k) v).2 h0).1]) hne
      · -- a release's exchange
        have hx := of_decide_eq_true (List.all_eq_true.1 hrel _ hpc)
        rw [hx] at hins
        cases hins
        have hl' : l = (s.cpu k).l "l" := by
          simpa [ownerOf, Expr.eval] using
            (show l = (ownerOf (.var "l")).eval (s.cpu k) from by
              have : r = ownerOf (.var "l") := by simpa [Instr.wref?] using hr.symm
              rw [← this]; exact hl)
        subst hl'
        refine ⟨rfl, Or.inr ⟨?_, hpc⟩⟩
        have := release_step s.g (s.cpu k) v
        simp only [relXchg] at this
        rw [this]; simp
    · exfalso
      apply hne
      unfold step
      rw [hins]
      cases ins <;> simp [Instr.plain] at hp ⊢

/-- **Nobody else, until it releases.** In the abstract program of a
client that holds its side, a held lock's owner word is changed by no
step of a CPU whose thread is not the owner: an acquire by another
thread finds it held and writes nothing, and a release is the
owner's. -/
theorem Caller.held {sA : Stmt} {S : Sites} {live : Store → Nat → Prop} (h : Caller sA S live)
    {n : Nat} {s : Sys n} (hreach : Reach (compile sA 0) (init n) s) (k : Fin n) (v : Nat)
    {l : Nat} (hheld : s.g "owner" l ≠ 0) (hk : s.g "current" (s.cpu k).id ≠ s.g "owner" l) :
    (step (compile sA 0) s k v).g "owner" l = s.g "owner" l := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨hl, h1 | h2⟩ := owner_step h.sites s k v l hne
  · exact hheld h1.1
  · have := h.holder hreach k h2.2
    rw [hl] at this
    exact hk this.symm

/-- The counter's sites are strict. -/
theorem counterSites_strict : counterSites.strict progA = true := by decide

/-- The first client holds the caller's side: adaptive_spec.lean's
counter, whose locks are never freed. -/
theorem counter_caller : Caller counterA counterSites (fun _ _ => True) where
  own := by decide
  sites := counterSites_strict
  thread := fun {n s} hr c hc => by
    have hi := inv_reach (n := n) hr
    have hpc : 1 ≤ (s.cpu c).pc := by
      simp only [Sites.inCall, counterSites, acqLen_eq, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      omega
    rw [(hi.cpu c).cur hpc]; omega
  holder := fun {n s} hr c hc => by
    have hi := inv_reach (n := n) hr
    have hpc : (s.cpu c).pc = 16 := by simpa [counterSites] using hc
    rw [(hi.cpu c).holds (Or.inr (Or.inr ⟨by omega, by omega⟩)), (hi.cpu c).cur (by omega)]
  alive := fun {_ s} _ => counter_outlives s

/-! ## Exclusion, once for every client

The postcondition of a call, in the form a client uses: after
`adaptive_acquire(l)` returns, the owner word of `l` is the caller's
thread, and it stays so until the caller's `adaptive_release(l)`; so
at most one CPU is between an acquire's successful step and its
release's step of one lock. Proved here once, over any program whose
sections pass a check of its text (`Sections.ok`), and not again in
each client over the abstract compare-and-swap loop.

A client declares its sections. A `Section` is one acquire (`acq`,
its first pc), the releases that end it (`rel`), the pcs from the
acquire's return to those releases (`held`), and the lock's name in
it (`lock`, an expression over the CPU's locals: `l` itself for a
client that takes one lock at a time; for a client that nests, the
local or constant the lock was taken from, since `l` is assigned
again for the inner call and again before the outer release). The
check says the declaration is the program's shape, a section at a
time: it is entered only by its acquire's return; inside it no
instruction assigns a local its lock's name reads, and
control stays inside until one of its releases, which leaves it;
every release of the program ends some section; and
(`Sites.strict`) no instruction but the two calls' writes an owner
word. Another section's acquire and release may stand inside it:
sections nest.

What is asked of the client's states is what the text cannot show:
at a section's compare-and-swap, `self` is the CPU's thread, and `l`
is the section's lock; at a section's release, `l` is the section's
lock (`hT`, `hR`: clauses of the client's own invariant about its
locals, none about an owner word). "The CPU's thread" is the model's
convention that CPU `c` runs thread `c + 1` (adaptive.lean's
`initCpu`), which is what makes two CPUs two threads;
concurrency/INVARIANTS.md's page says what it stands for.

What it gives a CPU that holds several locks: each section's clause
separately (`Sections.owns`: in section `b`, the owner word of `b`'s
lock is this CPU's thread), and that the locks of two sections it is
in are two locks (`apart`). Nothing about the order they were taken
in: that is LOCKORDER's and the checker's. -/

/-- Whether an expression reads local `y`. -/
def usesL (y : String) : Expr → Bool
  | .var x => x == y
  | .add a b | .mul a b | .mod a b | .sub a b => usesL y a || usesL y b
  | _ => false

theorem eval_stable {c c' : Cpu} (hid : c'.id = c.id) :
    ∀ {e : Expr}, (∀ y, usesL y e = true → c'.l y = c.l y) → e.eval c' = e.eval c := by
  intro e
  induction e with
  | var x => intro h; simpa [Expr.eval] using h x (by simp [usesL])
  | cpu => intro _; simp [Expr.eval, hid]
  | add a b iha ihb =>
    intro h
    simp [Expr.eval, iha (fun y hy => h y (by simp [usesL, hy])), ihb (fun y hy => h y (by simp [usesL, hy]))]
  | mul a b iha ihb =>
    intro h
    simp [Expr.eval, iha (fun y hy => h y (by simp [usesL, hy])), ihb (fun y hy => h y (by simp [usesL, hy]))]
  | mod a b iha ihb =>
    intro h
    simp [Expr.eval, iha (fun y hy => h y (by simp [usesL, hy])), ihb (fun y hy => h y (by simp [usesL, hy]))]
  | sub a b iha ihb =>
    intro h
    simp [Expr.eval, iha (fun y hy => h y (by simp [usesL, hy])), ihb (fun y hy => h y (by simp [usesL, hy]))]
  | _ => intro _; rfl

/-- Where control goes from `ins` at `pc`: its successors, a branch on
a condition that is always true (a `while (1)`'s head) having one. -/
def nexts (ins : Instr) (pc : Nat) : List Nat :=
  match ins with
  | .br .tt _ => [pc + 1]
  | _ => ins.nextPcs pc

theorem exec_pc_nexts (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ nexts ins c.pc := by
  cases ins with
  | br cnd t =>
    cases cnd <;> first
      | (simp [nexts, execInstr, Cond.eval]; done)
      | exact exec_pc_mem g c v _
  | _ => exact exec_pc_mem g c v _

/-- One section: an acquire, the releases that end it, the pcs at
which the lock it took is held, and the lock's name there. -/
structure Section where
  acq : Nat
  rel : List Nat
  held : Nat → Bool
  lock : Expr

/-- A client's sections, with its calls of the lock. -/
structure Sections where
  sites : Sites
  secs : List Section

/-- A CPU between the section's acquire's successful step and its
release's. -/
def Section.inSec (b : Section) (c : Cpu) : Prop :=
  b.held c.pc = true ∨ (c.pc = b.acq + 4 ∧ c.l "old" = 0)

/-- The section's shape at one instruction. -/
def Section.okAt (b : Section) (pc : Nat) (ins : Instr) : Bool :=
  -- only the compare-and-swap leads to its test
  (pc == b.acq + 3 || (nexts ins pc).all (fun q => q != b.acq + 4)) &&
  -- the test's success is the section's first pc
  (pc != b.acq + 4 || b.held (pc + 1)) &&
  -- inside: the lock's name stands, and out only by a release
  (!b.held pc ||
    (pc != b.acq + 3 && pc != b.acq + 4 &&
     (match ins.def? with
      | some y => !usesL y b.lock
      | none => true) &&
     (nexts ins pc).all (fun q => if b.rel.contains pc then !b.held q else b.held q))) &&
  -- outside: in only by the test's success
  (b.held pc || (nexts ins pc).all (fun q => !b.held q || (pc == b.acq + 4 && q == pc + 1))) &&
  -- a release of the section is inside it
  (!b.rel.contains pc || b.held pc)

/-- The sections are the program's shape. -/
def Sections.ok (X : Sections) (prog : List Instr) : Bool :=
  X.sites.strict prog &&
  X.secs.all (fun b =>
    X.sites.acq.contains b.acq && !b.held 0 && !usesL "old" b.lock &&
    X.secs.all (fun b' => b.acq != b'.acq || b'.rel.all (fun r => b.rel.contains r))) &&
  X.sites.rel.all (fun r => X.secs.any (fun b => b.rel.contains r)) &&
  allPcs prog (fun pc ins => ins.plain && X.secs.all (fun b => b.okAt pc ins))

/-- **The postcondition**: a CPU in a section is the owner, by its
thread, of the section's lock; and the locks of two sections it is in
are two locks. -/
structure Sections.Owns {n : Nat} (X : Sections) (s : Sys n) : Prop where
  own : ∀ c : Fin n, ∀ b ∈ X.secs, b.inSec (s.cpu c) →
    s.g "owner" (b.lock.eval (s.cpu c)) = c.val + 1
  apart : ∀ c : Fin n, ∀ b ∈ X.secs, ∀ b' ∈ X.secs, b.inSec (s.cpu c) → b'.inSec (s.cpu c) →
    b.lock.eval (s.cpu c) = b'.lock.eval (s.cpu c) → b.acq = b'.acq

theorem tst_at (b : Nat) :
    (compile absAcquire b)[4]? = some (.br (.eq (.var "old") cNONE) (b + 7)) := by
  simp [compile, compileAt, absAcquire, Stmt.size]

theorem site_at {prog : List Instr} {S : Sites} (hS : S.ok prog = true) {b : Nat} (hb : b ∈ S.acq)
    {i : Nat} (hi : i < 8) : prog[b + i]? = (compile absAcquire b)[i]? := by
  simp only [Sites.ok, Bool.and_eq_true] at hS
  have hcode := of_decide_eq_true (List.all_eq_true.1 hS.1.1 b hb)
  have := congrArg (fun L => L[i]?) hcode
  simp only [List.getElem?_take, acqLen_eq, List.getElem?_drop, hi, ite_true] at this
  exact this

/-- One instruction and one section: a CPU in the section after the
step was in it before and not at one of its releases, or has just
taken its lock by the compare-and-swap; either way the lock's name
reads as it did. -/
theorem Section.step_cases {prog : List Instr} {S : Sites} (hS : S.ok prog = true) (b : Section)
    (hb : b.acq ∈ S.acq) (hold : usesL "old" b.lock = false) {g : Store} {c : Cpu} {v : Nat}
    {ins : Instr} (hins : prog[c.pc]? = some ins) (hat : b.okAt c.pc ins = true)
    (h1 : b.inSec (execInstr g c v ins).2) :
    b.lock.eval (execInstr g c v ins).2 = b.lock.eval c ∧
    ((b.inSec c ∧ c.pc ∉ b.rel) ∨
     (c.pc = b.acq + 3 ∧ ins = acqCas ∧ g "owner" (c.l "l") = 0)) := by
  simp only [Section.okAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hat
  obtain ⟨⟨⟨⟨hlead, htst⟩, hin⟩, hout⟩, hrel⟩ := hat
  have hpc := exec_pc_nexts g c v ins
  by_cases hheld : b.held c.pc = true
  · rcases hin with hin | hin
    · rw [hin] at hheld; cases hheld
    obtain ⟨⟨⟨hn3, hn4⟩, hdef⟩, hnext⟩ := hin
    have hnr : c.pc ∉ b.rel := by
      intro hr
      have hq := hnext _ hpc
      simp only [hr, ite_true, Bool.not_eq_true'] at hq
      rcases h1 with h1 | ⟨h1, -⟩
      · rw [hq] at h1; cases h1
      · rcases hlead with hl | hl
        · exact hn3 hl
        · exact hl _ hpc h1
    refine ⟨eval_stable (Model.exec_id g c v ins) (fun y hy => exec_keeps g c v (fun hd => ?_)),
      Or.inl ⟨Or.inl hheld, hnr⟩⟩
    rw [hd] at hdef
    simp only [Bool.not_eq_true'] at hdef
    rw [hdef] at hy; cases hy
  · have hheld' : b.held c.pc = false := by simpa using hheld
    have hnh : ∀ q ∈ nexts ins c.pc, b.held q = false ∨ (c.pc = b.acq + 4 ∧ q = c.pc + 1) := by
      rcases hout with ho | ho
      · rw [hheld'] at ho; cases ho
      · exact ho
    by_cases h3 : c.pc = b.acq + 3
    · -- the compare-and-swap
      have hc := site_at hS hb (i := 3) (by omega)
      rw [← h3, hins, acq_at] at hc
      cases hc
      have hfree : g "owner" (c.l "l") = 0 := by
        rcases h1 with h1 | ⟨-, h1⟩
        · rcases hnh _ hpc with hq | ⟨hq, -⟩
          · rw [hq] at h1; cases h1
          · omega
        · simpa [acqCas, execInstr, ownerOf, cNONE, Expr.eval, upd_apply] using h1
      refine ⟨eval_stable (Model.exec_id g c v _) (fun y hy => exec_keeps g c v (fun hd => ?_)),
        Or.inr ⟨h3, rfl, hfree⟩⟩
      have : y = "old" := by simpa [acqCas, Instr.def?] using hd.symm
      rw [this, hold] at hy; cases hy
    · have hl4 : ∀ q ∈ nexts ins c.pc, q ≠ b.acq + 4 := by
        rcases hlead with hl | hl
        · exact absurd hl h3
        · exact hl
      rcases h1 with h1 | ⟨h1, -⟩
      · rcases hnh _ hpc with hq | ⟨hq4, hq⟩
        · rw [hq] at h1; cases h1
        · -- the test's success
          have hc := site_at hS hb (i := 4) (by omega)
          rw [← hq4, hins, tst_at] at hc
          cases hc
          have hold0 : c.l "old" = 0 := by
            apply Classical.byContradiction
            intro hne
            simp [execInstr, Cond.eval, Expr.eval, cNONE, hne] at hq
            omega
          have hnr : c.pc ∉ b.rel := by
            intro hr
            rcases hrel with hx | hx
            · rw [List.contains_iff_mem.2 hr] at hx; cases hx
            · rw [hheld'] at hx; cases hx
          exact ⟨eval_stable (Model.exec_id g c v _)
            (fun y _ => exec_keeps g c v (by simp [Instr.def?])),
            Or.inl ⟨Or.inr ⟨hq4, hold0⟩, hnr⟩⟩
      · exact absurd h1 (hl4 _ hpc)

theorem Sections.owns_init {n : Nat} (X : Sections) {prog : List Instr} (hok : X.ok prog = true) :
    X.Owns (init n) := by
  simp only [Sections.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  have hno : ∀ c : Fin n, ∀ b ∈ X.secs, ¬ b.inSec ((init n).cpu c) := by
    intro c b hb hc
    rcases hc with h | ⟨h, -⟩
    · rw [show ((init n).cpu c).pc = 0 from rfl, (hok.1.1.2 b hb).1.1.2] at h; cases h
    · have : ((init n).cpu c).pc = 0 := rfl
      omega
  exact ⟨fun c b hb hc => absurd hc (hno c b hb), fun c b hb _ _ hc => absurd hc (hno c b hb)⟩

/-- One step keeps the postcondition. -/
theorem Sections.owns_step {n : Nat} (X : Sections) {prog : List Instr} (hok : X.ok prog = true)
    (s : Sys n) (k : Fin n) (v : Nat)
    (hT : ∀ b ∈ X.secs, (s.cpu k).pc = b.acq + 3 →
      (s.cpu k).l "self" = k.val + 1 ∧ (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    (hR : ∀ b ∈ X.secs, (s.cpu k).pc ∈ b.rel → (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    (h : X.Owns s) : X.Owns (step prog s k v) := by
  have hok' := hok
  simp only [Sections.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, List.any_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok'
  obtain ⟨⟨⟨hstrict, hsecs⟩, hrels⟩, hall⟩ := hok'
  have hSok : X.sites.ok prog = true := by
    simp only [Sites.strict, Bool.and_eq_true] at hstrict; exact hstrict.1
  cases hins : prog[(s.cpu k).pc]? with
  | none => rw [step_none hins]; exact h
  | some ins =>
    have hat := allPcs_at hall hins
    simp only [Bool.and_eq_true, List.all_eq_true] at hat
    obtain ⟨hplain, hats⟩ := hat
    -- a release of the mover's ends a section the mover is in, of the lock its `l` names
    have hrelease : (s.cpu k).pc ∈ X.sites.rel →
        ∃ b' ∈ X.secs, (s.cpu k).pc ∈ b'.rel ∧ b'.inSec (s.cpu k) ∧
          (s.cpu k).l "l" = b'.lock.eval (s.cpu k) := by
      intro hr
      obtain ⟨b', hb', hrb⟩ := hrels _ hr
      have hat' := hats b' hb'
      simp only [Section.okAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hat'
      rcases hat'.2 with hx | hx
      · exact absurd hrb (by simpa using hx)
      · exact ⟨b', hb', hrb, Or.inl hx, hR b' hb' hrb⟩
    have hcases := fun (b : Section) (hb : b ∈ X.secs) =>
      Section.step_cases (g := s.g) (c := s.cpu k) (v := v) hSok b
        (hsecs b hb).1.1.1 (hsecs b hb).1.2 hins (hats b hb)
    rw [step_plain hins hplain]
    constructor
    · intro c b hb hc
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        obtain ⟨hlk, hcase⟩ := hcases b hb hc
        rw [hlk]
        rcases hcase with ⟨hin0, hnr⟩ | ⟨h3, hcas, hfree⟩
        · have hown := h.own c b hb hin0
          rw [← hown]
          apply Classical.byContradiction
          intro hne
          have hstep := owner_step (prog := prog) hstrict s c v (b.lock.eval (s.cpu c))
            (by rw [step_plain hins hplain]; exact hne)
          rcases hstep.2 with ⟨hfree, -, -⟩ | ⟨-, hr⟩
          · rw [hown] at hfree; omega
          · obtain ⟨b', hb', hrb, hin', hl'⟩ := hrelease hr
            have hacq := h.apart c b hb b' hb' hin0 hin' (by rw [← hl', hstep.1])
            exact hnr ((hsecs b hb).2 b' hb' |>.resolve_left (fun hx => hx hacq) _ hrb)
        · subst hcas
          obtain ⟨hself, hl⟩ := hT b hb h3
          rw [← hl, ((acquire_step s.g (s.cpu c) v).1 hfree).1]
          simp [hself]
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hown := h.own c b hb hc
        rw [← hown]
        apply Classical.byContradiction
        intro hne
        have hstep := owner_step (prog := prog) hstrict s k v (b.lock.eval (s.cpu c))
          (by rw [step_plain hins hplain]; exact hne)
        rcases hstep.2 with ⟨hfree, -, -⟩ | ⟨-, hr⟩
        · rw [hown] at hfree; omega
        · obtain ⟨b', hb', -, hin', hl'⟩ := hrelease hr
          have hk := h.own k b' hb' hin'
          rw [← hl', hstep.1, hown] at hk
          exact hck (Fin.ext (by omega))
    · intro c b hb b' hb' hc hc' heq
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc hc' heq
        obtain ⟨hlk, hcase⟩ := hcases b hb hc
        obtain ⟨hlk', hcase'⟩ := hcases b' hb' hc'
        rw [hlk, hlk'] at heq
        rcases hcase with ⟨hin0, -⟩ | ⟨h3, hcas, hfree⟩
        · rcases hcase' with ⟨hin0', -⟩ | ⟨h3', -, hfree'⟩
          · exact h.apart c b hb b' hb' hin0 hin0' heq
          · have hown := h.own c b hb hin0
            rw [heq, ← (hT b' hb' h3').2, hfree'] at hown
            omega
        · rcases hcase' with ⟨hin0', -⟩ | ⟨h3', -, -⟩
          · have hown := h.own c b' hb' hin0'
            rw [← heq, ← (hT b hb h3).2, hfree] at hown
            omega
          · omega
      · simp only [upd_ne _ _ _ _ hck] at hc hc' heq
        exact h.apart c b hb b' hb' hc hc' heq

/-- **Held until released.** In every state the program reaches, a
CPU in a section owns the section's lock, by its thread. -/
theorem Sections.owns {X : Sections} {prog : List Instr} (hok : X.ok prog = true)
    (hT : ∀ {n : Nat} {s : Sys n}, Reach prog (init n) s → ∀ k : Fin n, ∀ b ∈ X.secs,
      (s.cpu k).pc = b.acq + 3 →
        (s.cpu k).l "self" = k.val + 1 ∧ (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    (hR : ∀ {n : Nat} {s : Sys n}, Reach prog (init n) s → ∀ k : Fin n, ∀ b ∈ X.secs,
      (s.cpu k).pc ∈ b.rel → (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) : X.Owns s := by
  induction hr with
  | refl => exact X.owns_init hok
  | next k v hr ih => exact X.owns_step hok _ k v (hT hr k) (hR hr k) ih

/-- **Mutual exclusion, of every client whose sections pass the
check**: two CPUs in sections of one lock are one CPU. -/
theorem Sections.mutex {X : Sections} {prog : List Instr} (hok : X.ok prog = true)
    (hT : ∀ {n : Nat} {s : Sys n}, Reach prog (init n) s → ∀ k : Fin n, ∀ b ∈ X.secs,
      (s.cpu k).pc = b.acq + 3 →
        (s.cpu k).l "self" = k.val + 1 ∧ (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    (hR : ∀ {n : Nat} {s : Sys n}, Reach prog (init n) s → ∀ k : Fin n, ∀ b ∈ X.secs,
      (s.cpu k).pc ∈ b.rel → (s.cpu k).l "l" = b.lock.eval (s.cpu k))
    {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) (c c' : Fin n)
    {b b' : Section} (hb : b ∈ X.secs) (hb' : b' ∈ X.secs)
    (hc : b.inSec (s.cpu c)) (hc' : b'.inSec (s.cpu c'))
    (hl : b.lock.eval (s.cpu c) = b'.lock.eval (s.cpu c')) : c = c' := by
  have ho := Sections.owns hok hT hR hr
  have h1 := ho.own c b hb hc
  have h2 := ho.own c' b' hb' hc'
  rw [hl, h2] at h1
  exact Fin.ext (by omega)

/-! ### The counter's exclusion, as a corollary

adaptive_spec.lean proves `mutex_abs` from its own invariant over the
eighteen instructions (`inv_step`, a case a pc). Here the same
statement falls out of `Sections.mutex`: the client declares its
section and shows that its thread is its CPU's. -/

/-- The counter's section: from the acquire's return (10) and the
critical section (13 to 15) to the release's exchange (16). -/
def counterSec : Section :=
  { acq := 5
    rel := [16]
    held := fun pc => pc == 10 || (decide (13 ≤ pc) && decide (pc ≤ 16))
    lock := .var "l" }

def counterSections : Sections := { sites := counterSites, secs := [counterSec] }

theorem counterSections_ok : counterSections.ok progA = true := by decide

theorem counter_inSec (c : Cpu) : holdsA c ↔ counterSec.inSec c := by
  simp only [holdsA, Section.inSec, counterSec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  omega

/-- adaptive_spec.lean's `mutex_abs`, of the states the counter
reaches, from the lock's exclusion. Of the client's own invariant it
uses one clause, that `self` is the CPU's thread. -/
theorem counter_mutex {n : Nat} {s : Sys n} (hr : Reach progA (init n) s) (c c' : Fin n)
    (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' :=
  Sections.mutex counterSections_ok
    (fun {n s} hr k b hb hk => by
      have hi := inv_reach (n := n) hr
      have hbe : b = counterSec := by simpa [counterSections] using hb
      subst hbe
      refine ⟨?_, rfl⟩
      rw [(hi.cpu k).self (by simp only [counterSec] at hk; omega), hi.ids])
    (fun {n s} _ k b hb _ => by
      have hbe : b = counterSec := by simpa [counterSections] using hb
      subst hbe; rfl)
    hr c c' (b := counterSec) (b' := counterSec) (by simp [counterSections])
    (by simp [counterSections]) ((counter_inSec _).1 hc) ((counter_inSec _).1 hc') hl

/-! ## Other bodies behind the same contract -/

/-- **What bodies owe to stand behind the lock's contract** in the
present ones' place, on the safety side: with their maps and their
own words and locals they meet the lock's side (the same two abstract
bodies, refined, the check of the bodies alone; the present private
names still private), and their maps keep what
concurrency/adaptive_outlive.lean reads of the present ones, so that
`LockOutlives` at a client's sites still covers every instruction of
them: an acquire's instructions stand at the abstract acquire's, and
a release's after its exchange at the pc that follows. -/
structure Behind (acq rel : Stmt) (mapA mapR : List Nat) (privW privL : List String) : Prop where
  callee : Callee (contractWith acq rel mapA mapR privW privL)
  acq_in : ∀ i ∈ mapA, i < acqLen
  rel_tail : mapR.head? = some 0 ∧ ∀ i ∈ mapR.tail, i = 1
  /-- Neither body writes the interrupt flag (model/Flag.lean): a
  caller that enters unmasked is unmasked at every instruction of
  either, by `never_masks`. -/
  unmasked : Files.Unmasked.flagFree (compile acq 0) = true ∧
    Files.Unmasked.flagFree (compile rel 0) = true

/-- **What the switch of bodies costs a client**: one pass over its
abstract program, for the names the new bodies add to the lock's
own. Its invariant, its theorems over the abstract program and its
statement are untouched, and no check of it with the new bodies
inlined is run. -/
theorem Behind.client {acq rel : Stmt} {mapA mapR : List Nat} {privW privL : List String}
    (h : Behind acq rel mapA mapR privW privL) (sA : Stmt)
    (hr : respects ((contractWith acq rel mapA mapR privW privL).rmap sA) (compile sA 0) = true) :
    simOK ((contractWith acq rel mapA mapR privW privL).rmap sA)
      (compile ((contractWith acq rel mapA mapR privW privL).inline sA) 0) (compile sA 0) = true :=
  Contract.simOK_inline _ h.callee.bodies sA hr

/-! ## The liveness side -/

/-- **The liveness side of the contract**, of the lock's own program
`prog` on `n` CPUs: a lock that is wanted is taken within `bound`
steps of the CPUs waited on. `Sound` is the program's invariant,
`Want s l` that some thread is in an acquire of `l` and no
compare-and-swap has taken it, `Aw S D l s k` that CPU `k` is waited
on, `S` a holder's section and `D` its stretch off its CPU. A clause
of the lock's program and not of a client's: refinement does not
carry it. -/
def Live {n : Nat} (prog : List Instr) (Sound : Sys n → Prop) (Want : Sys n → Nat → Prop)
    (Aw : Nat → Nat → Nat → Sys n → Fin n → Prop) (bound : Nat → Nat → Nat) : Prop :=
  ∀ {S D : Nat} {s0 s : Sys n}, Sound s0 → 0 < S → 0 < D → ∀ (l : Nat) {σ : Trace n} {c : Nat},
    Reach prog s0 s → Awaited prog (fun s => Want s l) (Aw S D l) s σ c → c ≤ bound S D

/-- The lending lock, as its family (concurrency/lendlock2*.lean) is
to hand it over: the bodies with their maps and own names, the
family's test program with its invariant and the predicates of its
bounds, and the two bounds. `HolderOff s l` is that lock `l` has a
thread asleep on it and a holder that is off its CPU and able to
run; `AwD R T l s k` that CPU `k` is waited on for the holder to be
claimed, `R` the number of threads able to run at or above the best
sleeper's effective priority and `T` the tick. -/
structure Lending (n : Nat) where
  acq : Stmt
  rel : Stmt
  mapA : List Nat
  mapR : List Nat
  privW : List String
  privL : List String
  prog : List Instr
  Sound : Sys n → Prop
  Want : Sys n → Nat → Prop
  Aw : Nat → Nat → Nat → Sys n → Fin n → Prop
  acqMax : Nat → Nat → Nat
  HolderOff : Sys n → Nat → Prop
  AwD : Nat → Nat → Nat → Sys n → Fin n → Prop
  lendD : Nat → Nat → Nat

/-- **What the lending lock's family owes** for the lending acquire
and release to stand behind this contract (Linear PEB-1098). A
statement here; its proof of lendlock2's bodies is
concurrency/adaptive_lending.lean's `lending_owes`.

* `behind`: the bodies refine the SAME abstract program, `absAcquire`
  and `absRelease`, by maps of the present shape, with the words and
  locals they add (the class word, the thread record's chain, count
  of enrolments and level, the turnstile's queue and inheritor, the
  walk's locals) private beside the present ones. One `decide` over
  the two bodies; no client is in it.
* `taken`: the present promise, kept: a wanted lock is taken within
  `acqMax S D`.
* `lent`: the new clause, and the LOCK'S HALF of a bound on the
  holder's stretch off its CPU, the `D` that `taken` assumes: while
  a lock has a sleeper and a holder off its CPU, the CPUs the
  lending protocol waits on (`AwD`) take at most `lendD R T` steps,
  and nothing in the bound counts a thread below the best sleeper's
  effective priority. It does not say alone that the holder runs:
  as proved (`lending_lent`), `lendD` has no term in `R` or `T`,
  and that the holder's thread is then picked is the scheduler's
  (scheduler/whole4_prio.lean, `prio_bounded`). The two are joined,
  under a stated interface, by adaptive_lending_join.lean's
  `lending_joined`. -/
structure LendingOwes {n : Nat} (L : Lending n) : Prop where
  behind : Behind L.acq L.rel L.mapA L.mapR L.privW L.privL
  taken : Live L.prog L.Sound L.Want L.Aw L.acqMax
  lent : ∀ {R T : Nat} {s0 s : Sys n}, L.Sound s0 → 0 < T → ∀ (l : Nat) {σ : Trace n} {c : Nat},
    Reach L.prog s0 s → Awaited L.prog (fun s => L.HolderOff s l) (L.AwD R T l) s σ c →
      c ≤ L.lendD R T

/-- What the family's theorem gives every client, at once: its
refinement with the lending bodies, for one pass over its abstract
program. -/
theorem LendingOwes.client {n : Nat} {L : Lending n} (h : LendingOwes L) (sA : Stmt)
    (hr : respects ((contractWith L.acq L.rel L.mapA L.mapR L.privW L.privL).rmap sA)
      (compile sA 0) = true) :
    simOK ((contractWith L.acq L.rel L.mapA L.mapR L.privW L.privL).rmap sA)
      (compile ((contractWith L.acq L.rel L.mapA L.mapR L.privW L.privL).inline sA) 0)
      (compile sA 0) = true :=
  h.behind.client sA hr

/-- info: 'Concurrency.Adaptive.Spec.Caller.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Caller.held

/-- info: 'Concurrency.Adaptive.Spec.counter_caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counter_caller

end Concurrency.Adaptive.Spec
