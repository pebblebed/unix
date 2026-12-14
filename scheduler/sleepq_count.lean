-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_tso
import scheduler.sleepq_cap
import scheduler.sleepq_same

/-!
# scheduler/sleepq_count.lean

The count of a requeue to the same channel, in the concurrent
program (scheduler/sleepq.lean's `prog`, pcs 225 to 235; PEB-1145).
scheduler/sleepq_same.lean's `count_same` is the count run alone on
a memory that does not change, and assumes the lock's list is a
chain. Here, of every reachable state of the program, for any number
of CPUs up to NTH:

* `bucket_stable`: while a CPU holds a lock, no step of another CPU
  writes the lock's head or the link or the channel of a thread on
  its list. This is what `count_same` assumed: the lists are the
  invariant's (`Inv.lists`), a writer of a list's word holds its
  lock (sleepq_tso.lean, `head_owns`, `node_owns`), and one CPU
  holds a lock (`Inv.excl`).
* `count_quiet`: a step of a CPU inside the count (pcs 225 to 235)
  leaves all of memory as it was: its instructions are loads,
  assignments to locals, branches and jumps, and none stores.
* `count_moved`: at the instruction that adds `moved` to `done`
  (pc 235) the counting CPU holds the lock of its channel, and
  `moved` is the number of threads on that lock's list whose
  channel is `c`, both words, capped at `nmove`: the list as it is
  in that state, any chain from the lock's head.
* `count_added`: so that instruction's step adds exactly that to
  `done`.
* `count_same_held`: at the count's first instruction (pc 225)
  `count_same`'s hypothesis holds of the state, so its run exists
  there, of at most 8 * (the list's length) + 4 instructions, the
  list at most THREADS_MAX long (sleepq_cap.lean, `queue_capped`);
  its sum is `count_added`'s by `bucket_stable`.

What is counted. A thread is counted when it is on the list and
both words of its channel are `c`'s, and for nothing else about it.
So a thread whose kick is in flight (marked, the kicker not yet at
the lock) is counted if its channel still matches: it is still
queued on `c`, and the kick takes it off only under the lock the
count holds. That is what the fix intended (PEB-1127), and what
Linux's requeue to the same key returns: the waiters it finds
queued on the key, whatever is about to wake them.

The invariant is the loop's, beside the family's (`Inv`), which it
uses and does not change: the list is `pre ++ suf`, `nc` is at
`suf`'s head, and `moved` is the capped count of `pre` (`CountAt`,
a clause a pc). A step of another CPU keeps it by `bucket_stable`;
the counting CPU's ten steps keep it by their text; no instruction
outside the count enters it but its first (`enter_tbl`).

Under x86-TSO (PEB-1152), `count_buf_empty` covers the whole count,
including its four plain loads. `count_bucket_tso` gives agreement
between memory and the drained view on the held list's head, links
and channel words. `count_moved_tso` gives the capped count in that
view, `count_added_tso` the TSO step's sum, and `count_same_held_tso`
the run alone on the drained view at entry.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

/-! ## Another CPU's step leaves a held lock's list alone -/

/-- **The chain is stable under the held lock.** While CPU `k` holds
lock `q` (and is not a mover whose thread's index lags), a step of
another CPU writes neither the lock's head nor the link or the
channel of a thread on its list. -/
theorem bucket_stable {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) {j k : Fin n} (hjk : j ≠ k) (v : Nat) {q : Nat}
    (hown : ownsQ (s.cpu k) q) (hlag : (view (s.cpu k)).lag = 0) :
    (step prog s j v).g "head" q = s.g "head" q ∧
    ∀ τ, τ ∈ L q → (step prog s j v).g "nxt" τ = s.g "nxt" τ ∧
      (step prog s j v).g "wca" τ = s.g "wca" τ ∧ (step prog s j v).g "wcb" τ = s.g "wcb" τ := by
  rcases hins : prog[(s.cpu j).pc]? with _ | ins
  · simp [step, hins]
  · have node : ∀ (w : String) (τ : Nat), isNode w = true → τ ∈ L q →
        (step prog s j v).g w τ = s.g w τ := fun w τ hw hτ => by
      refine step_g_frame prog s j v hins (fun r hrf hrx => ?_)
      obtain ⟨y, hy, hidx⟩ := write_node hins hrf (by rw [← hrx.1]; exact hw)
      have hev : r.eval (s.cpu j) = (s.cpu j).l y := by unfold Ref.eval; rw [hidx]; rfl
      have hq : s.g "sqi" ((s.cpu j).l y) = q := by
        rw [← hev, ← hrx.2]; exact sqi_of_held h hc k hown hτ hlag
      exact not_writer h hjk hy hq hown
    refine ⟨?_, fun τ hτ => ⟨node "nxt" τ rfl hτ, node "wca" τ rfl hτ, node "wcb" τ rfl hτ⟩⟩
    refine step_g_frame prog s j v hins (fun r hrf hrx => ?_)
    obtain ⟨y, hy, hidx⟩ := write_ht hins hrf (Or.inl hrx.1.symm)
    have hev : r.eval (s.cpu j) = (s.cpu j).l y := by unfold Ref.eval; rw [hidx]; rfl
    have h1 := head_owns h j hy
    rw [← hev, ← hrx.2] at h1
    exact hjk (h.excl hc h1 hown)

/-! ## The loop's invariant -/

/-- A CPU in the count, past its read of the head. -/
def counting (c : Cpu) : Prop := 226 ≤ c.pc ∧ c.pc ≤ 235

instance (c : Cpu) : Decidable (counting c) := by unfold counting; infer_instance

/-- The threads of `xs` on the CPU's channel `c`, both words. -/
def cnt (g : Store) (c : Cpu) (xs : List Nat) : Nat :=
  xs.countP (matchesChannel g (c.l "c.a") (c.l "c.b"))

/-- What the count has done, a clause a pc: `pre` the threads
passed, `suf` those to come. -/
structure CountAt (g : Store) (c : Cpu) (pre suf : List Nat) : Prop where
  start : c.pc = 226 → pre = []
  top : c.pc = 227 → c.l "moved" = min (c.l "nmove") (cnt g c pre)
  body : 228 ≤ c.pc ∧ c.pc ≤ 231 → suf ≠ [] ∧ c.l "moved" < c.l "nmove" ∧ c.l "moved" = cnt g c pre
  wa : c.pc = 229 ∨ c.pc = 230 → c.l "wa" = g "wca" (c.l "nc")
  wb : c.pc = 230 → c.l "wb" = g "wcb" (c.l "nc")
  hit : c.pc = 231 ∨ c.pc = 232 → matchesChannel g (c.l "c.a") (c.l "c.b") (c.l "nc") = true
  bump : c.pc = 232 → suf ≠ [] ∧ c.l "moved" ≤ c.l "nmove" ∧ c.l "moved" = cnt g c pre + 1
  link : c.pc = 233 → suf ≠ [] ∧ c.l "moved" ≤ c.l "nmove" ∧
    c.l "moved" = cnt g c pre + (matchesChannel g (c.l "c.a") (c.l "c.b") (c.l "nc")).toNat
  back : c.pc = 234 → c.l "moved" ≤ c.l "nmove" ∧ c.l "moved" = cnt g c pre
  done : c.pc = 235 → c.l "moved" = min (c.l "nmove") (cnt g c pre) ∧
    (suf = [] ∨ c.l "nmove" ≤ c.l "moved")

/-- The count's invariant: whatever chain hangs from the head of the
CPU's lock, the count has passed a prefix of it. -/
def CountOK (g : Store) (c : Cpu) : Prop :=
  counting c → ∀ l, Chain (Nxt g) (g "head" (c.l "i")) l →
    ∃ pre suf, l = pre ++ suf ∧ c.l "nc" = suf.headD 0 ∧ CountAt g c pre suf

theorem nxt_fun (g : Store) : ∀ a b b', Nxt g a b → Nxt g a b' → b = b' :=
  fun _ _ _ h1 h2 => h1.symm.trans h2

theorem chain_head {g : Store} {h : Nat} {l : List Nat} (hc : Chain (Nxt g) h l) : h = l.headD 0 := by
  cases hc with
  | nil => rfl
  | cons _ _ _ => rfl

/-- The counting CPU holds its channel's lock, and is no mover. -/
theorem counting_owns {c : Cpu} (hl : LocOK c) (hp : 225 ≤ c.pc ∧ c.pc ≤ 235) :
    ownsQ c (c.l "i") ∧ (view c).lag = 0 :=
  ⟨mover_owns hl ⟨by omega, by omega⟩ (Or.inl rfl), lag0 (by unfold sqiLag; omega)⟩

/-- The clauses in a memory that agrees on the list's channels. -/
theorem CountAt.congr {g g' : Store} {c : Cpu} {pre suf : List Nat} (h : CountAt g c pre suf)
    (hnc : c.l "nc" = suf.headD 0)
    (hw : ∀ τ, τ ∈ pre ++ suf → g' "wca" τ = g "wca" τ ∧ g' "wcb" τ = g "wcb" τ) :
    CountAt g' c pre suf := by
  have hM : ∀ τ, τ ∈ pre ++ suf → matchesChannel g' (c.l "c.a") (c.l "c.b") τ =
      matchesChannel g (c.l "c.a") (c.l "c.b") τ := fun τ hτ => by
    unfold matchesChannel; rw [(hw τ hτ).1, (hw τ hτ).2]
  have hcnt : cnt g' c pre = cnt g c pre := by
    unfold cnt
    exact List.countP_congr fun τ hτ => by rw [hM τ (List.mem_append_left _ hτ)]
  have hmem : suf ≠ [] → c.l "nc" ∈ pre ++ suf := fun hs => by
    rw [hnc]
    cases suf with
    | nil => exact absurd rfl hs
    | cons a t => simp
  refine ⟨h.start, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
    fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [hcnt]; exact h.top hp
  · rw [hcnt]; exact h.body hp
  · rw [(hw _ (hmem (h.body (by omega)).1)).1]; exact h.wa hp
  · rw [(hw _ (hmem (h.body (by omega)).1)).2]; exact h.wb hp
  · have hs : suf ≠ [] := by
      rcases hp with hp | hp
      · exact (h.body (by omega)).1
      · exact (h.bump hp).1
    rw [hM _ (hmem hs)]; exact h.hit hp
  · rw [hcnt]; exact h.bump hp
  · rw [hcnt, hM _ (hmem (h.link hp).1)]; exact h.link hp
  · rw [hcnt]; exact h.back hp
  · rw [hcnt]; exact h.done hp

/-- **Another CPU's step keeps the count's invariant.** -/
theorem count_other {s : Sys n} (h : Inv s) {j k : Fin n} (hjk : j ≠ k) (v : Nat)
    (hk : CountOK s.g (s.cpu k)) : CountOK (step prog s j v).g (s.cpu k) := by
  intro hcnt l hl
  obtain ⟨L, hc, -⟩ := h.lists
  obtain ⟨hown, hlag⟩ := counting_owns (h.loc k) (by unfold counting at hcnt; omega)
  obtain ⟨hhead, hnode⟩ := bucket_stable h hc hjk v hown hlag
  have hr := owns_range (h.loc k) hown
  have hch := hc.ls.chain _ hr.1 hr.2
  have hch' : Chain (Nxt (step prog s j v).g) ((step prog s j v).g "head" ((s.cpu k).l "i"))
      (L ((s.cpu k).l "i")) := by
    rw [hhead]
    exact hch.congr_on fun a ha b => by unfold Nxt; rw [(hnode a ha).1]
  have e : l = L ((s.cpu k).l "i") := Chain.unique (nxt_fun _) hl hch'
  obtain ⟨pre, suf, hsplit, hnc, hat⟩ := hk hcnt _ hch
  refine ⟨pre, suf, e.trans hsplit, hnc, hat.congr hnc fun τ hτ => ?_⟩
  exact (hnode τ (hsplit ▸ hτ)).2

/-! ## The counting CPU's own steps -/

/-- No instruction outside the count's first ten steps into it. -/
def enterOK : Bool :=
  (List.range prog.length).all fun pc =>
    (225 ≤ pc && pc ≤ 234) ||
    (match prog[pc]? with
     | none => true
     | some ins => (ins.nextPcs pc).all fun q => !(226 ≤ q && q ≤ 235))

set_option maxRecDepth 100000 in
theorem enter_tbl : enterOK = true := by decide +kernel

theorem i225 : prog[225]? = some (.load "nc" (Ref.at "head" (.var "i"))) := by rw [prog_eq]; rfl
theorem i226 : prog[226]? = some (.assign "moved" (.lit 0)) := by rw [prog_eq]; rfl
theorem i227 : prog[227]? = some (.br (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0))
    (.lt (.var "moved") (.var "nmove"))) 235) := by rw [prog_eq]; rfl
theorem i228 : prog[228]? = some (.load "wa" (Ref.at "wca" (.var "nc"))) := by rw [prog_eq]; rfl
theorem i229 : prog[229]? = some (.load "wb" (Ref.at "wcb" (.var "nc"))) := by rw [prog_eq]; rfl
theorem i230 : prog[230]? = some (.br (.and (.eq (.var "wa") (.var "c.a"))
    (.eq (.var "wb") (.var "c.b"))) 233) := by rw [prog_eq]; rfl
theorem i231 : prog[231]? = some (.assign "moved" (.add (.var "moved") (.lit 1))) := by
  rw [prog_eq]; rfl
theorem i232 : prog[232]? = some (.jmp 233) := by rw [prog_eq]; rfl
theorem i233 : prog[233]? = some (.load "nc" (Ref.at "nxt" (.var "nc"))) := by rw [prog_eq]; rfl
theorem i234 : prog[234]? = some (.jmp 227) := by rw [prog_eq]; rfl
theorem i235 : prog[235]? = some (.assign "done" (.add (.var "done") (.var "moved"))) := by
  rw [prog_eq]; rfl

/-- A step of an instruction that writes no shared word: memory as it
was, and the CPU the instruction's. -/
theorem step_g_cpu {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr} {p : Nat} (hp : (s.cpu k).pc = p)
    (hins : prog[p]? = some ins) (hs : ∀ a b, ins ≠ .switch a b) (hx : ∀ t q, ins ≠ .ctxinit t q)
    (hw : ins.wref? = none := by rfl) :
    (step prog s k v).g = s.g ∧
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  unfold step
  rw [hp, hins]
  cases ins with
  | switch a b => exact absurd rfl (hs a b)
  | ctxinit t q => exact absurd rfl (hx t q)
  | store _ _ => cases hw
  | fetchAdd _ _ _ => cases hw
  | cas _ _ _ _ => cases hw
  | xchg _ _ _ => cases hw
  | _ => exact ⟨rfl, upd_same _ _ _⟩

theorem toNat_of {b : Bool} : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl

set_option maxRecDepth 100000 in
theorem prog_len : prog.length = 363 := by rw [prog_eq]; decide

/-- **The count stores nothing shared.** A step of a CPU inside the
count (pcs 225 to 235) leaves all of memory as it was. -/
theorem count_quiet (s : Sys n) (k : Fin n) (v : Nat)
    (hp : 225 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 235) : (step prog s k v).g = s.g := by
  have hd : (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 227 ∨ (s.cpu k).pc = 228 ∨
      (s.cpu k).pc = 229 ∨ (s.cpu k).pc = 230 ∨ (s.cpu k).pc = 231 ∨ (s.cpu k).pc = 232 ∨
      (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 234 ∨ (s.cpu k).pc = 235 := by omega
  rcases hd with h | h | h | h | h | h | h | h | h | h | h
  · exact (step_g_cpu (v := v) h i225 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i226 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i227 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i228 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i229 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i230 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i231 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i232 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i233 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i234 (fun _ _ => by simp) (fun _ _ => by simp)).1
  · exact (step_g_cpu (v := v) h i235 (fun _ _ => by simp) (fun _ _ => by simp)).1

/-! The clauses at one pc, from that pc's. -/

theorem CountAt.at226 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 226) (h : pre = []) :
    CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | (exfalso; omega)

theorem CountAt.at227 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 227)
    (h : c.l "moved" = min (c.l "nmove") (cnt g c pre)) : CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | (exfalso; omega)

theorem CountAt.atBody {g : Store} {c : Cpu} {pre suf : List Nat} (hp : 228 ≤ c.pc ∧ c.pc ≤ 231)
    (h : suf ≠ [] ∧ c.l "moved" < c.l "nmove" ∧ c.l "moved" = cnt g c pre)
    (hwa : c.pc = 229 ∨ c.pc = 230 → c.l "wa" = g "wca" (c.l "nc"))
    (hwb : c.pc = 230 → c.l "wb" = g "wcb" (c.l "nc"))
    (hhit : c.pc = 231 → matchesChannel g (c.l "c.a") (c.l "c.b") (c.l "nc") = true) :
    CountAt g c pre suf := by
  constructor <;> intro hq <;>
    first | exact h | exact hwa hq | exact hwb hq | exact hhit (by omega) | (exfalso; omega)

theorem CountAt.at232 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 232)
    (h : suf ≠ [] ∧ c.l "moved" ≤ c.l "nmove" ∧ c.l "moved" = cnt g c pre + 1)
    (hhit : matchesChannel g (c.l "c.a") (c.l "c.b") (c.l "nc") = true) : CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | exact hhit | (exfalso; omega)

theorem CountAt.at233 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 233)
    (h : suf ≠ [] ∧ c.l "moved" ≤ c.l "nmove" ∧
      c.l "moved" = cnt g c pre + (matchesChannel g (c.l "c.a") (c.l "c.b") (c.l "nc")).toNat) :
    CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | (exfalso; omega)

theorem CountAt.at234 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 234)
    (h : c.l "moved" ≤ c.l "nmove" ∧ c.l "moved" = cnt g c pre) : CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | (exfalso; omega)

theorem CountAt.at235 {g : Store} {c : Cpu} {pre suf : List Nat} (hp : c.pc = 235)
    (h : c.l "moved" = min (c.l "nmove") (cnt g c pre) ∧ (suf = [] ∨ c.l "nmove" ≤ c.l "moved")) :
    CountAt g c pre suf := by
  constructor <;> intro hq <;> first | exact h | (exfalso; omega)

/-- A step of the counting CPU, by what it makes of one split of the
list. -/
theorem CountOK.move {g : Store} {c c' : Cpu} (hi : c'.l "i" = c.l "i") (hc : counting c)
    (hk : CountOK g c)
    (H : ∀ l pre suf, Chain (Nxt g) (g "head" (c.l "i")) l → l = pre ++ suf → c.l "nc" = suf.headD 0 →
      CountAt g c pre suf → ∃ pre' suf', l = pre' ++ suf' ∧ c'.l "nc" = suf'.headD 0 ∧
        CountAt g c' pre' suf') : CountOK g c' := fun _ l hl => by
  rw [hi] at hl
  obtain ⟨pre, suf, a, b, d⟩ := hk hc l hl
  exact H l pre suf hl a b d

/-- **The counting CPU's step keeps the count's invariant.** -/
theorem count_own {s : Sys n} (k : Fin n) (v : Nat) (hk : CountOK s.g (s.cpu k)) :
    CountOK (step prog s k v).g ((step prog s k v).cpu k) := by
  by_cases hin : 225 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 234
  · have hd : (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 227 ∨ (s.cpu k).pc = 228 ∨
        (s.cpu k).pc = 229 ∨ (s.cpu k).pc = 230 ∨ (s.cpu k).pc = 231 ∨ (s.cpu k).pc = 232 ∨
        (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 234 := by omega
    rcases hd with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 225: the head is read
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i225 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      intro _ l hl
      refine ⟨[], l, rfl, ?_, CountAt.at226 (by simp [execInstr, hp]) rfl⟩
      simpa [execInstr, Ref.eval, Ref.at, Expr.eval, upd] using chain_head hl
    · -- 226: moved is zeroed
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i226 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr, upd]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      have hpre := hat.start hp
      refine ⟨pre, suf, hsplit, by simpa [execInstr, upd] using hnc,
        CountAt.at227 (by simp [execInstr, hp]) ?_⟩
      simp [execInstr, upd, cnt, Expr.eval, hpre]
    · -- 227: the loop's test
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i227 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      have htop := hat.top hp
      have hz : suf.headD 0 = 0 → suf = [] := fun h0 => by
        cases suf with
        | nil => rfl
        | cons a t =>
          exact absurd h0 (Chain.mem_ne_zero hl (hsplit ▸ List.mem_append_right _ List.mem_cons_self))
      refine ⟨pre, suf, hsplit, by simpa [execInstr] using hnc, ?_⟩
      by_cases hb : (s.cpu k).l "nc" ≠ 0 ∧ (s.cpu k).l "moved" < (s.cpu k).l "nmove"
      · have hc : Cond.eval (s.cpu k) (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0))
            (.lt (.var "moved") (.var "nmove"))) = true := by
          rw [cond_and_true, cond_ne_true, cond_lt_true]; exact hb
        have hs : suf ≠ [] := fun e => hb.1 (by rw [hnc, e]; rfl)
        have hm : (s.cpu k).l "moved" = cnt s.g (s.cpu k) pre := by have := hb.2; omega
        refine CountAt.atBody (by simp [execInstr, hp, hc]) ?_ (fun hq => ?_) (fun hq => ?_)
          (fun hq => ?_)
        · simpa [execInstr, cnt] using (⟨hs, hb.2, hm⟩ : suf ≠ [] ∧ _ ∧ _)
        · simp [execInstr, hp, hc] at hq
        · simp [execInstr, hp, hc] at hq
        · simp [execInstr, hp, hc] at hq
      · have hc : Cond.eval (s.cpu k) (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0))
            (.lt (.var "moved") (.var "nmove"))) = false := by
          have : ¬ (Cond.eval (s.cpu k) (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0))
              (.lt (.var "moved") (.var "nmove"))) = true) := by
            rw [cond_and_true, cond_ne_true, cond_lt_true]; exact hb
          simpa using this
        have hx : suf = [] ∨ (s.cpu k).l "nmove" ≤ (s.cpu k).l "moved" := by
          by_cases h0 : (s.cpu k).l "nc" = 0
          · exact Or.inl (hz (hnc ▸ h0))
          · exact Or.inr (Nat.le_of_not_lt fun h1 => hb ⟨h0, h1⟩)
        refine CountAt.at235 (by simp [execInstr, hp, hc]) ?_
        simpa [execInstr, cnt] using (⟨htop, hx⟩ : _ ∧ _)
    · -- 228: the first word of the channel
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i228 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr, upd]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      refine ⟨pre, suf, hsplit, by simpa [execInstr, upd] using hnc,
        CountAt.atBody (by simp [execInstr, hp]) ?_ (fun _ => ?_) (fun hq => ?_) (fun hq => ?_)⟩
      · simpa [execInstr, upd, cnt] using hat.body (by omega)
      · simp [execInstr, upd, Ref.eval, Ref.at, Expr.eval]
      · simp [execInstr, hp] at hq
      · simp [execInstr, hp] at hq
    · -- 229: the second
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i229 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr, upd]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      refine ⟨pre, suf, hsplit, by simpa [execInstr, upd] using hnc,
        CountAt.atBody (by simp [execInstr, hp]) ?_ (fun _ => ?_) (fun _ => ?_) (fun hq => ?_)⟩
      · simpa [execInstr, upd, cnt] using hat.body (by omega)
      · simpa [execInstr, upd] using hat.wa (Or.inl hp)
      · simp [execInstr, upd, Ref.eval, Ref.at, Expr.eval]
      · simp [execInstr, hp] at hq
    · -- 230: the test of the channel
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i230 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      obtain ⟨hs, hlt, hm⟩ := hat.body (by omega)
      have hwa := hat.wa (Or.inr hp)
      have hwb := hat.wb hp
      refine ⟨pre, suf, hsplit, by simpa [execInstr] using hnc, ?_⟩
      cases hM : matchesChannel s.g ((s.cpu k).l "c.a") ((s.cpu k).l "c.b") ((s.cpu k).l "nc") with
      | true =>
        have hc : Cond.eval (s.cpu k) (.and (.eq (.var "wa") (.var "c.a"))
            (.eq (.var "wb") (.var "c.b"))) = true := by
          simpa [Cond.eval, Expr.eval, matchesChannel, hwa, hwb] using hM
        refine CountAt.atBody (by simp [execInstr, hp, hc]) ?_ (fun hq => ?_) (fun hq => ?_)
          (fun _ => ?_)
        · simpa [execInstr, cnt] using (⟨hs, hlt, hm⟩ : suf ≠ [] ∧ _ ∧ _)
        · simp [execInstr, hp, hc] at hq
        · simp [execInstr, hp, hc] at hq
        · simpa [execInstr] using hM
      | false =>
        have hc : Cond.eval (s.cpu k) (.and (.eq (.var "wa") (.var "c.a"))
            (.eq (.var "wb") (.var "c.b"))) = false := by
          have : ¬ (Cond.eval (s.cpu k) (.and (.eq (.var "wa") (.var "c.a"))
              (.eq (.var "wb") (.var "c.b"))) = true) := by
            intro ht
            simp [Cond.eval, Expr.eval, hwa, hwb] at ht
            simp [matchesChannel, ht.1, ht.2] at hM
          simpa using this
        refine CountAt.at233 (by simp [execInstr, hp, hc]) ?_
        have hle : (s.cpu k).l "moved" ≤ (s.cpu k).l "nmove" := by omega
        simpa [execInstr, cnt, hM] using (⟨hs, hle, hm⟩ : suf ≠ [] ∧ _ ∧ _)
    · -- 231: one more
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i231 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr, upd]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      obtain ⟨hs, hlt, hm⟩ := hat.body (by omega)
      have hM := hat.hit (Or.inl hp)
      have hle : (s.cpu k).l "moved" + 1 ≤ (s.cpu k).l "nmove" := by omega
      have hm1 : (s.cpu k).l "moved" + 1 = cnt s.g (s.cpu k) pre + 1 := by omega
      refine ⟨pre, suf, hsplit, by simpa [execInstr, upd] using hnc,
        CountAt.at232 (by simp [execInstr, hp]) ?_ (by simpa [execInstr, upd] using hM)⟩
      simpa [execInstr, upd, cnt, Expr.eval] using (⟨hs, hle, hm1⟩ : suf ≠ [] ∧ _ ∧ _)
    · -- 232: to the link
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i232 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      obtain ⟨hs, hle, hm⟩ := hat.bump hp
      have hM := hat.hit (Or.inr hp)
      refine ⟨pre, suf, hsplit, by simpa [execInstr] using hnc,
        CountAt.at233 (by simp [execInstr]) ?_⟩
      simpa [execInstr, cnt, hM] using (⟨hs, hle, hm⟩ : suf ≠ [] ∧ _ ∧ _)
    · -- 233: the next thread
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i233 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr, upd]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      obtain ⟨hs, hle, hm⟩ := hat.link hp
      cases suf with
      | nil => exact absurd rfl hs
      | cons a t =>
        have ha : (s.cpu k).l "nc" = a := hnc
        have hnx := (chain_next_of (hsplit ▸ hl)).1
        have hm2 : (s.cpu k).l "moved" = cnt s.g (s.cpu k) (pre ++ [a]) := by
          rw [hm, ha]; unfold cnt
          rw [List.countP_append, List.countP_singleton, toNat_of]
        refine ⟨pre ++ [a], t, by rw [hsplit]; simp, ?_, CountAt.at234 (by simp [execInstr, hp]) ?_⟩
        · simpa [execInstr, Ref.eval, Ref.at, Expr.eval, upd, ha] using hnx
        · have := (⟨hle, hm2⟩ : _ ∧ _)
          simpa [execInstr, upd, cnt] using this
    · -- 234: round again
      obtain ⟨eg, ec⟩ := step_g_cpu (v := v) hp i234 (fun _ _ => by simp) (fun _ _ => by simp)
      rw [eg, ec]
      refine CountOK.move (by simp [execInstr]) (by unfold counting; omega) hk
        (fun l pre suf hl hsplit hnc hat => ?_)
      obtain ⟨hle, hm⟩ := hat.back hp
      have htop : (s.cpu k).l "moved" = min ((s.cpu k).l "nmove") (cnt s.g (s.cpu k) pre) := by omega
      refine ⟨pre, suf, hsplit, by simpa [execInstr] using hnc, CountAt.at227 (by simp [execInstr]) ?_⟩
      simpa [execInstr, cnt] using htop
  · -- outside the count's first ten: the step does not enter it
    intro hcnt
    exfalso
    rcases hins : prog[(s.cpu k).pc]? with _ | ins
    · have e : step prog s k v = s := by simp only [step, hins]
      rw [e] at hcnt
      have hlt : ¬ (s.cpu k).pc < prog.length := fun hlt => by
        rw [List.getElem?_eq_getElem hlt] at hins; cases hins
      have := prog_len
      unfold counting at hcnt; omega
    · have hlt : (s.cpu k).pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
      have hrow := List.all_eq_true.1 enter_tbl _ (List.mem_range.2 hlt)
      simp only [hins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrow
      rcases hrow with hrow | hrow
      · exact hin hrow
      · have hmem := step_pc_mem (prog := prog) s k v hins (fun a b hh => no_switch (hh ▸ hins))
        have := List.all_eq_true.1 hrow _ hmem
        unfold counting at hcnt
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
        omega

/-- The count's invariant in every reachable state. -/
theorem count_reach {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) :
    ∀ k, CountOK s.g (s.cpu k) := by
  have key : Inv s ∧ ∀ k, CountOK s.g (s.cpu k) := by
    refine Reach.inv (P := fun s => Inv s ∧ ∀ k, CountOK s.g (s.cpu k)) ⟨inv_init hn, fun k hc => ?_⟩
      (fun s j v hs => ⟨inv_step s j v hs.1, fun k => ?_⟩) h
    · unfold counting at hc; simp [init] at hc
    · by_cases e : k = j
      · subst e; exact count_own k v (hs.2 k)
      · rw [step_cpu_ne (prog := prog) s j k v e]
        exact count_other hs.1 (fun e' => e e'.symm) v (hs.2 k)
  exact key.2

/-! ## What the count adds -/

/-- **The count, in the concurrent program.** At the instruction that
adds `moved` to `done`, the CPU holds the lock of its channel `c`,
and `moved` is the number of threads on that lock's list whose
channel is `c`, capped at `nmove`. -/
theorem count_moved {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 235) {l : List Nat}
    (hl : Chain (Nxt s.g) (s.g "head" ((s.cpu c).l "i")) l) :
    ownsQ (s.cpu c) ((s.cpu c).l "i") ∧ (s.cpu c).l "i" = (s.cpu c).l "c.a" % 2 + 1 ∧
    (s.cpu c).l "moved" = min ((s.cpu c).l "nmove")
      (l.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b"))) := by
  have hi := inv_reach hn h
  refine ⟨(counting_owns (hi.loc c) (by omega)).1, (hi.loc c).rI (by omega), ?_⟩
  obtain ⟨pre, suf, hsplit, -, hat⟩ := count_reach hn h c (by unfold counting; omega) l hl
  obtain ⟨hm, hx⟩ := hat.done hp
  unfold cnt at hm
  rcases hx with e | hge
  · rw [hsplit, e, List.append_nil]; exact hm
  · have hle : pre.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b")) ≤
        l.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b")) := by
      rw [hsplit, List.countP_append]; omega
    omega

/-- **What the step adds.** The step of that instruction adds to
`done` the number of threads on the locked list whose channel is
`c`, capped at `nmove`. -/
theorem count_added {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n) (v : Nat)
    (hp : (s.cpu c).pc = 235) {l : List Nat}
    (hl : Chain (Nxt s.g) (s.g "head" ((s.cpu c).l "i")) l) :
    ((step prog s c v).cpu c).l "done" = (s.cpu c).l "done" + min ((s.cpu c).l "nmove")
      (l.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b"))) := by
  obtain ⟨-, ec⟩ := step_g_cpu (v := v) hp i235 (fun _ _ => by simp) (fun _ _ => by simp)
  rw [ec, ← (count_moved hn h c hp hl).2.2]
  simp [execInstr, Expr.eval, upd]

/-- **`count_same`'s hypothesis, discharged.** At the count's first
instruction the lock's list is a chain from its head, at most
THREADS_MAX long, so the count run alone from there exists and is
within its bound; `bucket_stable` keeps the chain while the CPU
counts, and `count_added` is its sum in the program. -/
theorem count_same_held {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 225) :
    ∃ xs o, Chain (Nxt s.g) (s.g "head" ((s.cpu c).l "i")) xs ∧ xs.length ≤ Threads.THREADS_MAX ∧
      Run.Ev (s.cpu c).id countSame s.g (s.cpu c).l o ∧ o.g = s.g ∧ o.n ≤ 8 * xs.length + 4 ∧
      o.l "done" = (s.cpu c).l "done" + min ((s.cpu c).l "nmove")
        (xs.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b"))) := by
  have hi := inv_reach hn h
  obtain ⟨L, hc, -⟩ := hi.lists
  have hr := owns_range (hi.loc c) (counting_owns (hi.loc c) (by omega)).1
  have hch := hc.ls.chain _ hr.1 hr.2
  obtain ⟨o, ho, hg, -, hn', hd⟩ := count_same (s.cpu c).id s.g (s.cpu c).l hch
  exact ⟨_, o, hch, queue_capped hn h hr hch, ho, hg, hn', hd⟩

/-! ## The same-channel count under x86-TSO -/

section tso
variable {T : SysT n}

/-- The counting CPU has nothing pending from the head load through
the add, including the channel loads (228, 229) and the link (233). -/
theorem count_buf_empty (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 225 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 235) : T.buf c = [] := by
  apply sleepq_buffers_tso hn h c
  simp only [Wsq, decide_eq_false_iff_not]
  omega

/-- Replay one other CPU's pending stores in the lagging SC state.
Any memory predicate preserved by its steps survives the drain. -/
private theorem drain_preserves {j : Fin n} {P : Store → Prop} {g : Store} {a z : Cpu} {b : Buf}
    (run : Model.Run prog (fun pc => Wsq pc = true) g a b z)
    (k : Fin n) (u : Cpu) (hne : k ≠ j)
    (keep : ∀ s : Sys n, Reach prog (init n) s → s.cpu k = u → P s.g →
      ∀ v, P (step prog s j v).g) :
    ∀ s : Sys n, Reach prog (init n) s → s.cpu k = u → s.cpu j = a → s.g = g →
      P g → P (bufDrain g b) := by
  induction run with
  | done => exact fun _ _ _ _ _ h => h
  | loc v ins _ hins hl _ ih =>
    intro s hr hk hj hg h
    subst hj; subst hg
    have hs := step_local (prog := prog) s j v hins hl
    exact ih _ (.next j v hr) ((step_cpu_ne s j k v hne).trans hk)
      (by rw [hs]; simp) (by rw [hs]) h
  | st r e _ hins _ ih =>
    intro s hr hk hj hg h
    subst hj; subst hg
    have hs := step_store (prog := prog) s j 0 hins
    rw [bufDrain_cons]
    exact ih _ (.next j 0 hr) ((step_cpu_ne s j k 0 hne).trans hk)
      (by rw [hs]; simp) (by rw [hs]) (by simpa only [hs] using keep s hr hk h 0)

/-- During the count, memory and the drained view agree on the head,
links and channel words of the held list, even with other CPUs' stores
pending. -/
theorem count_bucket_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 225 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 235) {l : List Nat}
    (hl : Chain (Nxt T.g) (T.g "head" ((T.cpu c).l "i")) l) :
    T.view.g "head" ((T.cpu c).l "i") = T.g "head" ((T.cpu c).l "i") ∧
    ∀ τ ∈ l, T.view.g "nxt" τ = T.g "nxt" τ ∧ T.view.g "wca" τ = T.g "wca" τ ∧
      T.view.g "wcb" τ = T.g "wcb" τ := by
  let q := (T.cpu c).l "i"
  let P := fun g : Store => g "head" q = T.g "head" q ∧
    ∀ τ ∈ l, g "nxt" τ = T.g "nxt" τ ∧ g "wca" τ = T.g "wca" τ ∧ g "wcb" τ = T.g "wcb" τ
  have base : P T.g := ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨s, hs⟩ := lag_tso windows (stable hn) h
  have hb := count_buf_empty hn h c hp
  have hc : s.cpu c = T.cpu c := ((hs.cpu c).resolve_right fun x => x.1 hb).2
  have one : ∀ j, P (bufDrain T.g (T.buf j)) := by
    intro j
    by_cases e : c = j
    · rw [← e, hb]; exact base
    refine drain_preserves (hs.cpu j).run c (T.cpu c) e ?_ s hs.reach hc rfl hs.g base
    intro t hr ht hag v
    have hi := inv_reach hn hr
    obtain ⟨L, hL, -⟩ := hi.lists
    obtain ⟨ho, hz⟩ := counting_owns (hi.loc c) (by rw [ht]; exact hp)
    have hq : ownsQ (t.cpu c) q := by rw [ht] at ho ⊢; exact ho
    have hrq := owns_range (hi.loc c) hq
    have he : l = L q := by
      refine Chain.unique (nxt_fun _) ?_ (hL.ls.chain q hrq.1 hrq.2)
      rw [hag.1]
      exact hl.congr_on fun a ha b => by unfold Nxt; rw [(hag.2 a ha).1]
    obtain ⟨head, node⟩ := bucket_stable hi hL (Ne.symm e) v hq hz
    refine ⟨head.trans hag.1, fun τ hτ => ?_⟩
    obtain ⟨x, y, z⟩ := node τ (he ▸ hτ)
    obtain ⟨x', y', z'⟩ := hag.2 τ hτ
    exact ⟨x.trans x', y.trans y', z.trans z'⟩
  have all : ∀ (js : List (Fin n)) (g : Store), P g →
      P (js.foldl (fun m j => bufDrain m (T.buf j)) g) := by
    intro js
    induction js with
    | nil => exact fun _ hg => hg
    | cons j js ih =>
      intro g hg
      apply ih
      have eq := bufDrain_agree (T.buf j) g T.g
      refine ⟨(eq _ _ hg.1).trans (one j).1, fun τ hτ => ?_⟩
      obtain ⟨x, y, z⟩ := hg.2 τ hτ
      obtain ⟨x', y', z'⟩ := (one j).2 τ hτ
      exact ⟨(eq _ _ x).trans x', (eq _ _ y).trans y', (eq _ _ z).trans z'⟩
  exact all (List.finRange n) T.g base

/-- At the add, the count is of the held bucket in drained memory. -/
theorem count_moved_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 235) {l : List Nat}
    (hl : Chain (Nxt T.view.g) (T.view.g "head" ((T.cpu c).l "i")) l) :
    ownsQ (T.cpu c) ((T.cpu c).l "i") ∧ (T.cpu c).l "i" = (T.cpu c).l "c.a" % 2 + 1 ∧
    (T.cpu c).l "moved" = min ((T.cpu c).l "nmove")
      (l.countP (matchesChannel T.view.g ((T.cpu c).l "c.a") ((T.cpu c).l "c.b"))) :=
  count_moved hn (sleepq_tso hn h) c hp hl

/-- The TSO instruction adds that count to the wake share. -/
theorem count_added_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n) (v : Nat)
    (hp : (T.cpu c).pc = 235) {l : List Nat}
    (hl : Chain (Nxt T.view.g) (T.view.g "head" ((T.cpu c).l "i")) l) :
    ((stepT prog T c v).cpu c).l "done" = (T.cpu c).l "done" + min ((T.cpu c).l "nmove")
      (l.countP (matchesChannel T.view.g ((T.cpu c).l "c.a") ((T.cpu c).l "c.b"))) := by
  rw [← (count_moved_tso hn h c hp hl).2.2]
  simp only [stepT, hp, i235, execT, upd_same, Expr.eval]

/-- At entry the count run alone on the drained view has its bound. -/
theorem count_same_held_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 225) :
    ∃ xs o, Chain (Nxt T.view.g) (T.view.g "head" ((T.cpu c).l "i")) xs ∧
      xs.length ≤ Threads.THREADS_MAX ∧ Run.Ev (T.cpu c).id countSame T.view.g (T.cpu c).l o ∧
      o.g = T.view.g ∧ o.n ≤ 8 * xs.length + 4 ∧
      o.l "done" = (T.cpu c).l "done" + min ((T.cpu c).l "nmove")
        (xs.countP (matchesChannel T.view.g ((T.cpu c).l "c.a") ((T.cpu c).l "c.b"))) :=
  count_same_held hn (sleepq_tso hn h) c hp

end tso

/-- info: 'Scheduler.Sleepq.bucket_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bucket_stable
/-- info: 'Scheduler.Sleepq.count_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_moved
/-- info: 'Scheduler.Sleepq.count_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_quiet
/-- info: 'Scheduler.Sleepq.count_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_added
/-- info: 'Scheduler.Sleepq.count_same_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_same_held
/-- info: 'Scheduler.Sleepq.count_buf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_buf_empty
/-- info: '_private.scheduler.sleepq_count.0.Scheduler.Sleepq.drain_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms drain_preserves
/-- info: 'Scheduler.Sleepq.count_bucket_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_bucket_tso
/-- info: 'Scheduler.Sleepq.count_moved_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_moved_tso
/-- info: 'Scheduler.Sleepq.count_added_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_added_tso
/-- info: 'Scheduler.Sleepq.count_same_held_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_same_held_tso

end Scheduler.Sleepq
