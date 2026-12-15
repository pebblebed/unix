-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_bound
import files.pipe2_c_tso
import concurrency.adaptive_contract
import concurrency.lendlock2_apart

/-!
# files/pipe2_c.lean

The pipe with the adaptive lock inlined at both kinds of call.
As in files/vcount_lend.lean, give the lock's private locals their
own names. The pipe uses three of them. Check the renamed bodies
as a pair, with the maps and private names supplied by the lock.

The carry is parametric in that pair (Lock). No client invariant
depends on a lock implementation. All sites are named by their
abstract pc, including the release tail at the pc after the exchange.
The projection keeps every pipe word and every local the pipe reads.
It drops the lock's state word and the discarded result "_".
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
open Concurrency.LendLock2.Apart (rnS)

def lockLocal (x : String) : String :=
  if ["m", "t", "more"].contains x then "lock_" ++ x else x

def visible : RMap :=
  { keepW := fun w => pipeWord w || ["current", "boxr", "boxw", "plive", "ubuf", "rbuf", "wbuf"].contains w
    keepL := fun x => ["bx", "c", "cm", "cs", "done", "e", "end", "ev", "first", "fl", "fw",
      "got", "gt", "hd", "i", "j", "k", "kx", "l", "lf", "ln", "lt", "m", "me", "mg", "more",
      "n", "nb", "need", "np", "ns", "o", "off", "ok", "old", "op", "p", "pos", "pz", "r",
      "rc", "rc0", "rd", "rdr", "re", "rh", "rl", "room", "self", "sg", "sq", "t", "want",
      "we", "wr", "ws"].contains x
    φ := id }

def pipeContract (acq rel : Stmt) (ma mr : List Nat) (ws xs : List String) : Call.Contract :=
  contractWith (rnS lockLocal id acq) (rnS lockLocal id rel) ma mr ws (xs.map lockLocal)

/-- The data of a lock leaf and its checks. The only client text
checked here is the 652 instructions of the abstract program. -/
structure Lock where
  acq : Stmt
  rel : Stmt
  ma : List Nat
  mr : List Nat
  ws : List String
  xs : List String
  ok : (pipeContract acq rel ma mr ws xs).ok = true := by decide +kernel
  drops : (pipeContract acq rel ma mr ws xs).drops visible = true := by decide +kernel
  own : respects ((pipeContract acq rel ma mr ws xs).rmap (test absAcquire absRelease)) prog = true := by
    rw [prog_eq]; decide +kernel

def Lock.contract (L : Lock) := pipeContract L.acq L.rel L.ma L.mr L.ws L.xs

def testC (L : Lock) : Stmt := test (rnS lockLocal id L.acq) (rnS lockLocal id L.rel)

def progC (L : Lock) : List Instr := compile (testC L) 0

def rmap (L : Lock) : RMap := { visible with φ := L.contract.phi (test absAcquire absRelease) }

set_option maxHeartbeats 2000000 in
theorem test_inline (L : Lock) : L.contract.inline (test absAcquire absRelease) = testC L := by
  rfl

theorem respects_visible : respects visible prog = true := by rw [prog_eq]; decide +kernel

theorem respects_ok (L : Lock) : respects (rmap L) prog = true := by
  unfold respects
  rw [show (fun ins : Instr => ins.readsKept (rmap L)) = (fun ins => ins.readsKept visible) from
    funext (Call.readsKept_phi visible _)]
  exact respects_visible

theorem sim_ok (L : Lock) : simOK (rmap L) (progC L) prog = true := by
  have h := L.contract.simOK_inline_of L.ok (test absAcquire absRelease) (rmap L)
    rfl L.drops L.own (respects_ok L)
  rwa [test_inline] at h

variable {n : Nat} {s : Sys n} {L : Lock}

theorem refines (h : Reach (progC L) (init n) s) :
    ∃ a, Reach prog (init n) a ∧ (rmap L).absS s = (rmap L).projS a :=
  Reach_refines _ (respects_ok L) (sim_ok L) (L.contract.phi_zero L.ok _) h

/-! ## The pipe's guarantees through the map -/

theorem view_proj (L : Lock) (c : Cpu) : view ((rmap L).proj c) = view c := by
  unfold view
  simp only [RMap.proj]
  congr 1
  all_goals first
    | unfold rEd
    | unfold wEd
    | unfold cLd
    | unfold fRd
    | unfold mKd
  all_goals repeat' first | rfl | split

theorem pipe_mutex_c (h : Reach (progC L) (init n) s) (c c' : Fin n) :
    let a := (rmap L).absS s
    (holding (a.cpu c)) →
    (holding (a.cpu c')) →
    ((a.cpu c).l "p" = (a.cpu c').l "p") →
    c = c' := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact pipe_mutex ha c c'

theorem call_mutex_c (h : Reach (progC L) (init n) s) (c c' : Fin n) :
    let a := (rmap L).absS s
    (holdingC (a.cpu c)) →
    (holdingC (a.cpu c')) →
    ((a.cpu c).l "p" = (a.cpu c').l "p") →
    c = c' := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact call_mutex ha c c'

theorem stake_live_c (h : Reach (progC L) (init n) s) (c : Fin n) (p : Nat) :
    let a := (rmap L).absS s
    ((view (a.cpu c)).stake p) →
    a.g "plive" p = 1 := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  simp only [RMap.projS, view_proj]
  exact stake_live ha c p

theorem counts_exact_c (h : Reach (progC L) (init n) s) (p : Nat) :
    let a := (rmap L).absS s
    (p ≠ 0) →
    (a.g "plive" p = 1) →
    (∀ c, (view (a.cpu c)).mkr ≠ p) →
    a.g "readers" p = cpuSum a.cpu (fun c => if (view c).r = p then 1 else 0) +
        (if a.g "boxr" 0 = p then 1 else 0) ∧
    a.g "writers" p = cpuSum a.cpu (fun c => if (view c).w = p then 1 else 0) +
        (if a.g "boxw" 0 = p then 1 else 0) ∧
    a.g "closed" p + cpuSum a.cpu (fun c => (view c).refs p) +
        ((if a.g "boxr" 0 = p then 1 else 0) + (if a.g "boxw" 0 = p then 1 else 0)) = 2 := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  simp only [RMap.projS, cpuSum, view_proj]
  exact counts_exact ha p

theorem free_alone_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 476 ∨ (a.cpu c).pc = 508) →
    (a.cpu c).l "p" ≠ 0 ∧ a.g "plive" ((a.cpu c).l "p") = 1 ∧
    a.g "closed" ((a.cpu c).l "p") = 2 ∧
    a.g "readers" ((a.cpu c).l "p") = 0 ∧ a.g "writers" ((a.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (a.cpu c')).stake ((a.cpu c).l "p")) ∧
    a.g "boxr" 0 ≠ (a.cpu c).l "p" ∧ a.g "boxw" 0 ≠ (a.cpu c).l "p" := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  simp only [RMap.projS, view_proj]
  exact free_alone ha c

theorem lock_outlives_c (h : Reach (progC L) (init n) s) :
    let a := (rmap L).absS s
    LockOutlives pipeSites (fun g l => lockPipe l ≠ 0 ∧ g "plive" (lockPipe l) = 1) a := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact fun c hc => lock_outlives ha c hc

private theorem touch_live_of_projection
    (h : ∃ a, Reach prog (init n) a ∧ (rmap L).absS s = (rmap L).projS a)
    (c : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[((rmap L).abs (s.cpu c)).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ lockPipe (e.eval (s.cpu c)) ≠ 0 ∧
      s.g "plive" (lockPipe (e.eval (s.cpu c))) = 1 := by
  obtain ⟨a, ha, he⟩ := h
  have pc := refines_pc (rmap L) he c
  change prog[(rmap L).φ (s.cpu c).pc]? = some ins at hins
  rw [pc] at hins
  obtain ⟨e, he', hn, hl⟩ := touch_live ha c hins hr hw
  have ht := allPcs_at touch_table hins
  simp only [touchOK, hr, hw, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, he', Option.some.injEq] at ht
  have eq : e.eval (s.cpu c) = e.eval (a.cpu c) := by
    rcases ht with (((⟨rfl, _⟩ | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩) | ⟨rfl, _⟩) <;>
      simp only [Expr.eval] <;> exact refines_local (rmap L) he c (by simp only [rmap]; decide)
  refine ⟨e, he', ?_⟩
  rw [eq, refines_word (rmap L) he (w := "plive") (by simp only [rmap]; decide)]
  exact ⟨hn, hl⟩

/-- The pipe instruction at the mapped site touches only live
storage. During the lock's private steps use lock_outlives_c. -/
theorem touch_live_c (h : Reach (progC L) (init n) s) (c : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[((rmap L).abs (s.cpu c)).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ lockPipe (e.eval (s.cpu c)) ≠ 0 ∧
      s.g "plive" (lockPipe (e.eval (s.cpu c))) = 1 :=
  touch_live_of_projection (refines h) c hins hr hw

/-! ## Records and bytes -/

theorem ring_clean_c (h : Reach (progC L) (init n) s) (p : Nat) :
    let a := (rmap L).absS s
    (p ≠ 0) →
    (p ≤ NP) →
    (∀ c, ¬ dirtyOn (a.cpu c) p) →
    PSOK (ps a.g p) := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact ring_clean ha p

theorem write_bytes_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 436) →
    a.g "wtot" ((a.cpu c).l "p") = (a.cpu c).l "gt" + (a.cpu c).l "k" ∧
    ∀ j, j < (a.cpu c).l "k" →
      a.g "hist" (((a.cpu c).l "gt" + j) * 3 + (a.cpu c).l "p") =
        a.g "wbuf" ((a.cpu c).id * 8192 + ((a.cpu c).l "done" + j)) := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact write_bytes ha c

theorem peek_bytes_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 119) →
    (a.cpu c).l "r" ≤ (a.cpu c).l "k" ∧
    ∀ j, j < (a.cpu c).l "r" →
      a.g "rbuf" ((a.cpu c).id * 8192 + j) =
        a.g "hist" ((a.g "rtot" ((a.cpu c).l "p") + (a.cpu c).l "off" + j) * 3 + (a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact peek_bytes ha c

theorem commit_bytes_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 193) →
    a.g "rtot" ((a.cpu c).l "p") = (a.cpu c).l "gt" ∧
    (a.cpu c).l "m" = (a.cpu c).l "pos" - (a.cpu c).l "done" ∧
    ∀ j, j < (a.cpu c).l "m" →
      a.g "ubuf" ((a.cpu c).id * 8192 + ((a.cpu c).l "done" + j)) =
        a.g "hist" (((a.cpu c).l "gt" + j) * 3 + (a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact commit_bytes ha c

theorem efault_keeps_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 171) →
    a.g "rtot" ((a.cpu c).l "p") + ((a.cpu c).l "pos" - (a.cpu c).l "done") ≤
      a.g "wtot" ((a.cpu c).l "p") ∧
    ∀ j, j < (a.cpu c).l "pos" - (a.cpu c).l "done" →
      a.g "ubuf" ((a.cpu c).id * 8192 + ((a.cpu c).l "done" + j)) =
        a.g "hist" ((a.g "rtot" ((a.cpu c).l "p") + j) * 3 + (a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact efault_keeps ha c

theorem read_bytes_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 611) →
    (a.cpu c).l "got" ≤ (a.cpu c).l "n" ∧ (a.cpu c).l "got" ≤ a.g "rtot" ((a.cpu c).l "p") ∧
    ∀ j, j < (a.cpu c).l "got" →
      a.g "rbuf" ((a.cpu c).id * 8192 + j) =
        a.g "hist" ((a.g "rtot" ((a.cpu c).l "p") - (a.cpu c).l "got" + j) * 3 + (a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact read_bytes ha c

theorem write_atomic_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 436) →
    ((a.cpu c).l "n" ≤ 4096) →
    (a.cpu c).l "done" = 0 ∧ (a.cpu c).l "k" = (a.cpu c).l "n" := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact write_atomic ha c

/-! ## Waits, end of file and polling -/

theorem no_lost_wakeup_reader_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    (slpR (a.cpu c).pc = true) →
    (a.g "rseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (a.g "rcnt" ((a.cpu c).l "p") ≠ 0 ∨ a.g "writers" ((a.cpu c).l "p") = 0) →
    ∃ x, oweR (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact no_lost_wakeup_reader ha c

theorem no_lost_wakeup_writer_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    (slpW (a.cpu c).pc = true) →
    (a.g "wseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (¬ WB (Wc a.g (a.cpu c)) ((a.cpu c).l "need") ((a.cpu c).l "n")) →
    ∃ x, oweW (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact no_lost_wakeup_writer ha c

theorem no_lost_wakeup_fault_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    (slpF (a.cpu c).pc = true) →
    (a.g "wseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (¬ FB (Wc a.g (a.cpu c)) ((a.cpu c).l "n")) →
    ∃ x, oweW (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact no_lost_wakeup_fault ha c

theorem eof_exact_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 125 ∨ (a.cpu c).pc = 623) →
    a.g "rcnt" ((a.cpu c).l "p") = 0 ∧
    ((a.cpu c).pc = 125 → (a.cpu c).l "first" = 0 ∨ a.g "writers" ((a.cpu c).l "p") = 0) ∧
    ((a.cpu c).pc = 623 → a.g "writers" ((a.cpu c).l "p") = 0) ∧
    (a.g "writers" ((a.cpu c).l "p") = 0 →
      (∀ c', (view (a.cpu c')).w ≠ (a.cpu c).l "p") ∧ a.g "boxw" 0 ≠ (a.cpu c).l "p") := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  simp only [RMap.projS, view_proj]
  exact eof_exact ha c

theorem read_waits_right_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    (inR [(129, 131), (135, 136), (627, 629), (633, 635)] (a.cpu c).pc = true) →
    a.g "rcnt" ((a.cpu c).l "p") = 0 ∧ a.g "writers" ((a.cpu c).l "p") ≠ 0 := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact read_waits_right ha c

theorem epipe_exact_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 341 ∨ (a.cpu c).pc = 255) →
    a.g "readers" ((a.cpu c).l "p") = 0 ∧
    (∀ c', (view (a.cpu c')).r ≠ (a.cpu c).l "p") ∧ a.g "boxr" 0 ≠ (a.cpu c).l "p" := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  simp only [RMap.projS, view_proj]
  exact epipe_exact ha c

theorem poll_read_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 527 → (a.cpu c).l "rc" = a.g "rcnt" ((a.cpu c).l "p") ∧
      (a.cpu c).l "wr" = a.g "writers" ((a.cpu c).l "p")) ∧
    ((a.cpu c).pc = 535 → (a.cpu c).l "ev" =
      (if (a.cpu c).l "rc" ≠ 0 then 1 else 0) + (if (a.cpu c).l "wr" = 0 then 16 else 0)) := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact poll_read ha c

theorem poll_write_c (h : Reach (progC L) (init n) s) (c : Fin n) :
    let a := (rmap L).absS s
    ((a.cpu c).pc = 553 → (a.cpu c).l "ln" = a.g "len" ((a.cpu c).l "p") ∧
      (a.cpu c).l "rc" = a.g "rcnt" ((a.cpu c).l "p") ∧
      (a.cpu c).l "rd" = a.g "readers" ((a.cpu c).l "p")) ∧
    ((a.cpu c).pc = 561 → (a.cpu c).l "ev" =
      (if (a.cpu c).l "ln" < 4096 ∧ (a.cpu c).l "rc" < 16 then 4 else 0) +
        (if (a.cpu c).l "rd" = 0 then 8 else 0)) := by
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact poll_write ha c

/-! ## Guarantees of a step -/

theorem step_refines {a : Sys n} (he : (rmap L).absS s = (rmap L).projS a) (k : Fin n) (v : Nat) :
    (rmap L).absS (step (progC L) s k v) = (rmap L).projS a ∨
    (rmap L).absS (step (progC L) s k v) = (rmap L).projS (step prog a k v) := by
  rcases sim_step (rmap L) (sim_ok L) s k v with hs | hm
  · exact Or.inl (hs.trans he)
  · right
    rw [hm, he, ← projS_step (rmap L) (respects_ok L)]

theorem oweR_paid_c (h : Reach (progC L) (init n) s) (k : Fin n) (P v : Nat) :
    let a := (rmap L).absS s
    let b := (rmap L).absS (step (progC L) s k v)
    oweR (a.cpu k) P → oweR (b.cpu k) P ∨ b.g "rseq" P = a.g "rseq" P + 1 := by
  obtain ⟨a, ha, he⟩ := refines h
  rcases step_refines he k v with hs | hs <;> rw [he, hs]
  · exact fun ho => Or.inl ho
  · exact oweR_paid ha k P v

theorem oweW_paid_c (h : Reach (progC L) (init n) s) (k : Fin n) (P v : Nat) :
    let a := (rmap L).absS s
    let b := (rmap L).absS (step (progC L) s k v)
    oweW (a.cpu k) P → oweW (b.cpu k) P ∨ b.g "wseq" P = a.g "wseq" P + 1 := by
  obtain ⟨a, ha, he⟩ := refines h
  rcases step_refines he k v with hs | hs <;> rw [he, hs]
  · exact fun ho => Or.inl ho
  · exact oweW_paid ha k P v

theorem hist_stable_c (h : Reach (progC L) (init n) s) (k : Fin n) (v p x : Nat) (hp : p ≤ NP)
    (hx : x < s.g "wtot" p) :
    (step (progC L) s k v).g "hist" (x * 3 + p) = s.g "hist" (x * 3 + p) ∧
    s.g "wtot" p ≤ (step (progC L) s k v).g "wtot" p := by
  obtain ⟨a, ha, he⟩ := refines h
  have hw : (rmap L).keepW "wtot" = true := by simp only [rmap]; decide
  have hh : (rmap L).keepW "hist" = true := by simp only [rmap]; decide
  rw [refines_word (rmap L) he hw] at hx
  rw [refines_word (rmap L) he hh, refines_word (rmap L) he hw]
  rcases step_refines he k v with hs | hs <;>
    rw [refines_word (rmap L) hs hh, refines_word (rmap L) hs hw]
  · exact ⟨rfl, Nat.le_refl _⟩
  · exact hist_stable ha k v p x hp hx

theorem peek_takes_nothing_c (h : Reach (progC L) (init n) s) (k : Fin n) (v : Nat)
    (hr : inR [(84, 162)] ((rmap L).abs (s.cpu k)).pc = true) (w : String) (i : Nat)
    (hw : pipeW w = true) : (step (progC L) s k v).g w i = s.g w i := by
  obtain ⟨a, ha, he⟩ := refines h
  have hk : (rmap L).keepW w = true := by
    change visible.keepW w = true
    simp [pipeW] at hw
    rcases hw with h | h | h | h | h | h | h | h | h | h <;> subst w <;> decide
  rw [refines_word (rmap L) he hk]
  rcases step_refines he k v with hs | hs <;> rw [refines_word (rmap L) hs hk]
  change inR _ ((rmap L).φ (s.cpu k).pc) = true at hr
  rw [refines_pc (rmap L) he k] at hr
  cases hi : prog[(a.cpu k).pc]? with
  | none => rw [step_none hi]
  | some ins =>
    have hi' := List.all_eq_true.1 (respects_ok L) ins (List.mem_of_getElem? hi)
    rw [step_plain hi (readsKept_plain hi')]
    exact peek_takes_nothing hi hr _ _ _ _ _ hw

/-! ## The bound counts pipe instructions

A private step of the hand-off lock can leave the projection
unchanged. Count the steps that change the mapped pc. No bound
on the lock's own work is assumed here. -/

inductive InSection (L : Lock) (k : Fin n) : Sys n → Nat → Prop
  | stop {s : Sys n} : holding ((rmap L).abs (s.cpu k)) → InSection L k s 0
  | next {s : Sys n} {v m} : holding ((rmap L).abs (s.cpu k)) →
      InSection L k (step (progC L) s k v) m →
      InSection L k s (m + if ((rmap L).abs ((step (progC L) s k v).cpu k)).pc =
        ((rmap L).abs (s.cpu k)).pc then 0 else 1)

theorem InSection.held {k : Fin n} {m : Nat} (h : InSection L k s m) :
    holding (((rmap L).absS s).cpu k) := by cases h <;> assumption

theorem section_rank_c {k : Fin n} {m : Nat} (h : Reach (progC L) (init n) s)
    (hs : InSection L k s m) : m ≤ prank ((rmap L).absS s).g (((rmap L).absS s).cpu k) := by
  induction hs with
  | stop => exact Nat.zero_le _
  | @next s v m hk rest ih =>
    have hn := rest.held
    have hb := ih (Reach.next k v h)
    obtain ⟨a, ha, he⟩ := refines h
    change holding (((rmap L).absS s).cpu k) at hk
    change m + (if (((rmap L).absS (step (progC L) s k v)).cpu k).pc =
      (((rmap L).absS s).cpu k).pc then 0 else 1) ≤ _
    rw [he] at hk ⊢
    rcases step_refines he k v with ht | ht <;> rw [ht] at hn hb ⊢
    · simpa using hb
    · have hd : prank ((rmap L).projS (step prog a k v)).g (((rmap L).projS (step prog a k v)).cpu k) <
          prank ((rmap L).projS a).g (((rmap L).projS a).cpu k) := rank_dec ha k v hk hn
      split <;> omega

theorem section_bounded_c (h : Reach (progC L) (init n) s) {k : Fin n} {m : Nat}
    (hs : InSection L k s m) : m ≤ PIPE_MAX := by
  apply Nat.le_trans (section_rank_c h hs)
  obtain ⟨a, ha, he⟩ := refines h
  rw [he]
  exact rank_le ha k

/-! ## x86-TSO -/

theorem buffer_table : prog.all (Buffered.allowed visible) = true := by
  rw [prog_eq]; decide +kernel

theorem refines_tso {T : SysT n} (h : ReachT (progC L) (initT n) T) :
    ∃ A, ReachT prog (initT n) A ∧ Buffered.Rel (rmap L) T A := by
  apply Buffered.refines (respects_ok L) _ (sim_ok L) (L.contract.phi_zero L.ok _) h
  have e : Buffered.allowed (rmap L) = Buffered.allowed visible := by
    funext ins; cases ins <;> rfl
  rw [e]
  exact buffer_table

/-- All the pipe guarantees on the drained view, with the lock's
private state and buffers hidden. This says nothing about SC
reachability of the lock's private words. -/
theorem pipe_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) :
    ∃ a, Reach prog (init n) a ∧ (rmap L).absS T.view = (rmap L).projS a := by
  obtain ⟨A, ha, he⟩ := refines_tso h
  exact ⟨A.view, pipe_tso ha, he.view_eq⟩

theorem unprot_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) {w : String}
    (hk : visible.keepW w = true) (hw : ¬ protW w) (i : Nat) : T.view.g w i = T.g w i := by
  obtain ⟨A, ha, he⟩ := refines_tso h
  exact (refines_word (rmap L) he.view_eq hk i).trans
    ((unprot_tso ha hw i).trans (refines_word (rmap L) he.state hk i).symm)

theorem pending_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hk : visible.keepW e.1 = true) :
    let a := (rmap L).absS T.toSC
    (holding (a.cpu j) ∧ cell ((a.cpu j).l "l") e.1 e.2.1) ∨
    (bufP e.1 ∧ e.2.1 / 8192 = (a.cpu j).id) ∨
    (∃ P, cell P e.1 e.2.1 ∧ ¬ holding (a.cpu j) ∧ a.g "plive" P = 1 ∧ a.g "boxr" 0 ≠ P ∧
      a.g "boxw" 0 ≠ P ∧ ∀ c, c ≠ j → ¬ (view (a.cpu c)).stake P) := by
  obtain ⟨A, ha, hr⟩ := refines_tso h
  rw [hr.state]
  simp only [RMap.projS, view_proj]
  exact pending_tso ha j e (by rw [← hr.fifo]; exact List.mem_filter.2 ⟨he, hk⟩)

theorem touch_live_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (c : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[((rmap L).abs (T.cpu c)).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ lockPipe (e.eval (T.cpu c)) ≠ 0 ∧
      T.g "plive" (lockPipe (e.eval (T.cpu c))) = 1 := by
  obtain ⟨e, hp, hn, hl⟩ := touch_live_of_projection (pipe_tso_c h) c hins hr hw
  exact ⟨e, hp, hn, by rw [← unprot_tso_c h (w := "plive") (by decide) (nprot (Or.inl rfl))]; exact hl⟩

theorem free_alone_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (c : Fin n) :
    let a := (rmap L).absS T.toSC
    let b := (rmap L).absS T.view
    ((a.cpu c).pc = 476 ∨ (a.cpu c).pc = 508) →
    (a.cpu c).l "p" ≠ 0 ∧ a.g "plive" ((a.cpu c).l "p") = 1 ∧
    a.g "closed" ((a.cpu c).l "p") = 2 ∧
    b.g "readers" ((a.cpu c).l "p") = 0 ∧ b.g "writers" ((a.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (a.cpu c')).stake ((a.cpu c).l "p")) ∧
    a.g "boxr" 0 ≠ (a.cpu c).l "p" ∧ a.g "boxw" 0 ≠ (a.cpu c).l "p" := by
  obtain ⟨A, ha, hr⟩ := refines_tso h
  rw [hr.state, hr.view_eq]
  simp only [RMap.projS, view_proj]
  exact free_alone_tso ha c

theorem no_lost_wakeup_reader_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (c : Fin n) :
    let a := (rmap L).absS T.toSC
    let b := (rmap L).absS T.view
    (slpR (a.cpu c).pc = true) →
    (a.g "rseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (b.g "rcnt" ((a.cpu c).l "p") ≠ 0 ∨ b.g "writers" ((a.cpu c).l "p") = 0) →
    ∃ x, oweR (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨A, ha, hr⟩ := refines_tso h
  rw [hr.state, hr.view_eq]
  exact no_lost_wakeup_reader_tso ha c

theorem no_lost_wakeup_writer_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (c : Fin n) :
    let a := (rmap L).absS T.toSC
    let b := (rmap L).absS T.view
    (slpW (a.cpu c).pc = true) →
    (a.g "wseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (¬ WB (Wc b.g (a.cpu c)) ((a.cpu c).l "need") ((a.cpu c).l "n")) →
    ∃ x, oweW (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨A, ha, hr⟩ := refines_tso h
  rw [hr.state, hr.view_eq]
  exact no_lost_wakeup_writer_tso ha c

theorem no_lost_wakeup_fault_tso_c {T : SysT n} (h : ReachT (progC L) (initT n) T) (c : Fin n) :
    let a := (rmap L).absS T.toSC
    let b := (rmap L).absS T.view
    (slpF (a.cpu c).pc = true) →
    (a.g "wseq" ((a.cpu c).l "p") = (a.cpu c).l "sq") →
    (¬ FB (Wc b.g (a.cpu c)) ((a.cpu c).l "n")) →
    ∃ x, oweW (a.cpu x) ((a.cpu c).l "p") := by
  obtain ⟨A, ha, hr⟩ := refines_tso h
  rw [hr.state, hr.view_eq]
  exact no_lost_wakeup_fault_tso ha c

/-- info: 'Files.Pipe2.sim_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sim_ok
/-- info: 'Files.Pipe2.touch_live_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live_c
/-- info: 'Files.Pipe2.commit_bytes_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms commit_bytes_c
/-- info: 'Files.Pipe2.no_lost_wakeup_reader_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_reader_c
/-- info: 'Files.Pipe2.section_bounded_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded_c
/-- info: 'Files.Pipe2.pipe_tso_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pipe_tso_c

end Files.Pipe2
