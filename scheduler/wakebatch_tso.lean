-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.wakebatch
import model.Wait

/-!
# scheduler/wakebatch_tso.lean

The batched wake list's twin of scheduler/wakelist_tso.lean (PLAN.md,
X12b): that module's statements and proofs over scheduler/
wakebatch.lean's program, whose drain is in batches, in
`Scheduler.WakeBatch`. The push's pcs are that module's; the drain is
18 to 36 here, its link reads at 25 and 27. What follows is that
module's account with the names and the pcs this program's; what the
drain does is scheduler/wakebatch.lean's to say.

The wake list under x86-TSO (PLAN.md, "Memory model", the third kind
of module: a word whose reader waits out one named stale value).
scheduler/wakebatch.lean proves its theorems under the sequentially
consistent semantics. The program has three plain stores. The push's
PENDING (13) is drained by the exchange after it. The push's link
(15) and the drain's RUNNABLE (29) are not drained by anything near:
the pusher goes on to its next operation and the drainer round its
loop, each with the store still in its buffer.

The drain's loop is what neither earlier theorem takes. With a
thread's RUNNABLE pending the drainer loads the next thread's link
(25, 27), a word that thread's pusher stores plainly; and a waker's
compare-and-swap of the first thread's state can fail on the old
value after that pusher's store. The drainer then holds PENDING in
`nxt` in an order no interleaving has. model/Wait.lean's theorem is
for this: a drainer that has read only PENDING has not read.

What the theorem asks, and what answers it here:

* The spin (`spin`). The sites are the two loads of the link, the
  stale value PENDING. `Sp c c'`: `c` is at a load of the link and
  `c'` is in the spin (26 to 28) holding PENDING, or `c` has read the
  link (26) and `c'`, having read the same at the second load, is one
  jump behind (28); the two agree on every local but `nxt`.
* The stable set (`stable`). A drainer's is the links of the threads
  on its private chain that no longer read PENDING: the chain it
  walks, as far as it is written. A load of the link is of such a
  word or reads PENDING. The set only shrinks along the drainer's own
  steps (the chain loses its head at 29). No other CPU stores to a
  word of it: a pusher's PENDING is to a thread on no chain (`memP`),
  and its link is to a word that reads PENDING. It grows when a
  pusher writes a link, which `Stable.other` allows.
* No store is made early (`Tolerant.none`): the link's store lags
  like the others. So memory itself is SC memory (`wakebatch_mem_tso`).
* Every pc is in a window: a drainer never drains its buffer inside
  the loop, and the checks are `decide` on the program text.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `wakebatch_view`: there is an SC-reachable state with `T`'s memory
  as it is when every buffer has drained and with `T`'s CPUs, but
  that a drainer in its spin holding PENDING is there at the load.
  The theorems of wakebatch.lean read a drainer's pc only through the
  root of its chain, which the spin does not move, so they hold of
  `T.view` as they stand: `chains_separate_tso`,
  `waking_in_flight_tso`, `drain_pops_head_tso`,
  `pending_has_linker_tso`.
* `spin_waits_tso`: what the spin waits for under TSO. A chain node
  whose link reads PENDING in memory has exactly one CPU about to
  write it, or the store is in some CPU's buffer: the spin is bounded
  by one CPU's instruction and one buffer's flush.
* `wakebatch_mem_tso`: memory itself, with the buffers as they are, is
  the memory of an SC-reachable state in which a CPU with nothing
  pending is as in `T`, up to the spin.

What it does not cover: the C11 orders the emitted code uses and the
weaker architectures (PLAN.md, "Memory model"); one thread per CPU;
that a buffer is flushed in bounded time, which is the hardware's;
the drain inside the scheduler loop (scheduler/whole.lean), whose
`switch` is outside this theorem as it is outside model/Lag.lean's;
and a stub's buffer. A pusher here is a CPU with a store buffer of
its own, and a stub shares its CPU's with the code under it. That
machine, one buffer a CPU under wakebatch_irq.lean's discipline, is
scheduler/wakebatch_tso_irq.lean's, which carries these theorems to
it by model/TSOIrq.lean and assumes nothing of the hardware at an
interrupt (this paragraph once took it from the hardware that an
interrupt's delivery and return drain the buffer; that is retired).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.WakeBatch
open Model Model.Wait

variable {n : Nat}

/-! ## The shape -/

/-- Every pc is in a window. -/
def Wp (_ : Nat) : Bool := true
/-- No store is early, and no local is constrained. -/
def none' (_ : Nat) : Bool := false

theorem shape : Shape prog (fun pc => none' pc = true) (Win Wp none' "") :=
  Shape.of_check (by decide) (by decide) (by decide)

theorem win (c : Cpu) : Win Wp none' "" c := ⟨rfl, fun h => by cases h⟩

/-! ## The program text -/

/-- The loads are the two of the link. -/
theorem loads : allPcs prog (fun pc ins => match ins with
    | .load x r => (pc == 25 || pc == 27) && x == "nxt" && decide (r = nextOf (.var "cur"))
    | _ => true) = true := by decide

/-- A chain root is entered only from the drain. -/
theorem roots : allPcs prog (fun pc ins =>
    (decide (18 ≤ pc) && decide (pc ≤ 33)) ||
      (ins.nextPcs pc).all fun p => !(decide (19 ≤ p) && decide (p ≤ 33))) = true := by decide

/-- The writes of a link are the push's two stores. -/
theorem linkWrites : allPcs prog (fun pc ins => match ins.wref? with
    | some r => r.name != "next" || ((pc == 13 || pc == 15) && decide (r = nextOf (.var "t")))
    | none => true) = true := by decide

/-- The link's second store is entered only from the exchange. -/
theorem linkEntry : allPcs prog (fun pc ins =>
    pc == 14 || (ins.nextPcs pc).all fun p => p != 15) = true := by decide

theorem i20 : prog[25]? = some (.load "nxt" (nextOf (.var "cur"))) := by rw [prog_eq]; rfl
theorem i21 : prog[26]? =
    some (.br (.eq (.var "nxt") (.sym "WAKE_LINK_PENDING" PENDING)) 29) := by rw [prog_eq]; rfl
theorem i22 : prog[27]? = some (.load "nxt" (nextOf (.var "cur"))) := by rw [prog_eq]; rfl
theorem i23 : prog[28]? = some (.jmp 26) := by rw [prog_eq]; rfl

theorem load_at {pc : Nat} {x : String} {r : Ref} (h : prog[pc]? = some (Instr.load x r)) :
    (pc = 25 ∨ pc = 27) ∧ x = "nxt" ∧ r = nextOf (.var "cur") := by
  have := allPcs_at loads h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem cpu_ext {c c' : Cpu} (h1 : c.pc = c'.pc) (h2 : c.id = c'.id) (h3 : ∀ y, c.l y = c'.l y) :
    c = c' := by
  cases c; cases c'
  simp only [Cpu.mk.injEq] at *
  exact ⟨h1, h2, funext h3⟩

theorem droot_cur {c : Cpu} (h : (24 ≤ c.pc ∧ c.pc ≤ 29) ∨ c.pc = 32) :
    droot c = c.l "cur" := by
  have h1 : ¬ (c.pc = 19 ∨ c.pc = 22) := by omega
  have h2 : c.pc = 21 ∨ (23 ≤ c.pc ∧ c.pc ≤ 29) ∨ (31 ≤ c.pc ∧ c.pc ≤ 33) := by omega
  simp [droot, h1, h2]

theorem droot_zero {c : Cpu} (h : ¬ (19 ≤ c.pc ∧ c.pc ≤ 33)) : droot c = 0 := by
  have h1 : ¬ (c.pc = 19 ∨ c.pc = 22) := by omega
  have h2 : ¬ (c.pc = 21 ∨ (23 ≤ c.pc ∧ c.pc ≤ 29) ∨ (31 ≤ c.pc ∧ c.pc ≤ 33)) := by omega
  have h3 : c.pc ≠ 30 := by omega
  simp [droot, h1, h2, h3]

/-! ## The spin -/

/-- The loads that wait. -/
def Site (pc : Nat) : Prop := pc = 25 ∨ pc = 27

/-- The SC drainer `c` against the TSO drainer `c'`: `c` at a load of
the link and `c'` in the spin with PENDING, or `c` just past the load
and `c'` one jump behind with the same link. -/
def Sp (c c' : Cpu) : Prop :=
  c'.id = c.id ∧ (∀ y, y ≠ "nxt" → c'.l y = c.l y) ∧
  (((c.pc = 25 ∨ c.pc = 27) ∧
      (c'.pc = 27 ∨ ((c'.pc = 26 ∨ c'.pc = 28) ∧ c'.l "nxt" = PENDING))) ∨
   (c.pc = 26 ∧ c'.pc = 28 ∧ c'.l "nxt" = c.l "nxt"))

theorem Sp.pc {c c' : Cpu} (h : Sp c c') :
    25 ≤ c.pc ∧ c.pc ≤ 27 ∧ 26 ≤ c'.pc ∧ c'.pc ≤ 28 := by
  obtain ⟨-, -, h⟩ := h; omega

theorem spin : Spin prog PENDING Site Sp where
  stale := by
    intro c x r hins hsite
    obtain ⟨-, rfl, rfl⟩ := load_at hins
    refine ⟨rfl, fun y hy => by simp [upd_apply, hy], Or.inl ⟨hsite, ?_⟩⟩
    rcases hsite with h | h <;> simp [h, upd_apply]
  step := by
    intro c c' ins' g v hsp hins
    obtain ⟨hid, hl, hpc⟩ := hsp
    have hcur : c'.l "cur" = c.l "cur" := hl "cur" (by decide)
    rcases hpc with ⟨hc, hc'⟩ | ⟨hc, hc', hn⟩
    · rcases hc' with h22 | ⟨h2123, hn⟩
      · -- the second load
        rw [h22, i22] at hins; cases hins
        refine ⟨rfl, ?_⟩
        by_cases hP : g "next" (c.l "cur") = PENDING
        · refine Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, upd_apply, hy, hl y hy],
            Or.inl ⟨hc, Or.inr ⟨by simp [execInstr, h22], ?_⟩⟩⟩)
          simp [execInstr, upd_apply, nextOf, Expr.eval, hcur, hP]
        · refine Or.inr ⟨"nxt", nextOf (.var "cur"), "nxt", nextOf (.var "cur"), ?_, rfl, rfl,
            by simp [nextOf, Expr.eval, hcur], by simpa [nextOf, Expr.eval] using hP, ?_⟩
          · rcases hc with h | h
            · rw [h]; exact i20
            · rw [h]; exact i22
          · rcases hc with h | h
            · refine Or.inr ⟨hid, fun y hy => by simp [execInstr, upd_apply, hy, hl y hy],
                Or.inr ⟨by simp [execInstr, h], by simp [execInstr, h22], ?_⟩⟩
              simp [execInstr, upd_apply, nextOf, Expr.eval, hcur]
            · refine Or.inl (cpu_ext (by simp [execInstr, h, h22]) (by simp [execInstr, hid])
                (fun y => ?_))
              by_cases hy : y = "nxt"
              · simp [execInstr, upd_apply, hy, nextOf, Expr.eval, hcur]
              · simp [execInstr, upd_apply, hy, hl y hy]
      · rcases h2123 with h21 | h23
        · -- the test, on PENDING: round again
          rw [h21, i21] at hins; cases hins
          refine ⟨rfl, Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, hl y hy],
            Or.inl ⟨hc, Or.inl ?_⟩⟩)⟩
          simp [execInstr, Cond.eval, Expr.eval, hn, h21]
        · -- the jump back
          rw [h23, i23] at hins; cases hins
          exact ⟨rfl, Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, hl y hy],
            Or.inl ⟨hc, Or.inr ⟨by simp [execInstr], by simp [execInstr, hn]⟩⟩⟩)⟩
    · -- the SC side has read the link: the jump brings the two together
      rw [hc', i23] at hins; cases hins
      refine ⟨rfl, Or.inl (Or.inl (cpu_ext (by simp [execInstr, hc]) (by simp [execInstr, hid])
        (fun y => ?_)))⟩
      by_cases hy : y = "nxt"
      · simp [execInstr, hy, hn]
      · simp [execInstr, hl y hy]

/-! ## The stable set -/

/-- What drainer `k` may load with a store pending: the links, no
longer PENDING, of the threads on its private chain. -/
def Stab (s : Sys n) (k : Fin n) (w : String) (a : Nat) : Prop :=
  w = "next" ∧ s.g "next" a ≠ PENDING ∧ ∃ L, Chain (Succ s) (droot (s.cpu k)) L ∧ a ∈ L

/-- `Succ` across a step of `k` that neither writes a link nor makes
or ends a linker. -/
theorem succ_keep {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store}
    (hnext : ∀ a, g' "next" a = s.g "next" a)
    (h15 : (s.cpu k).pc ≠ 15) (h15' : c'.pc ≠ 15) (a b : Nat) :
    Succ { s with g := g', cpu := upd s.cpu k c' } a b ↔ Succ s a b :=
  Succ_congr_at a (hnext a) (fun b => by simp [linkTo, linking, h15, h15']) b

/-- A local step of `k` that keeps its chain's root, or leaves the
drain, adds nothing to its stable set. -/
theorem stab_local {s : Sys n} (k : Fin n) (c' : Cpu) (h15 : (s.cpu k).pc ≠ 15)
    (h15' : c'.pc ≠ 15) (hroot : droot c' = droot (s.cpu k) ∨ droot c' = 0) {w : String}
    {a : Nat} : Stab { s with cpu := upd s.cpu k c' } k w a → Stab s k w a := by
  rintro ⟨rfl, hne, L, hch, ha⟩
  simp only [upd_same] at hch
  have hch2 : Chain (Succ s) (droot c') L :=
    hch.congr_on (fun x _ b => succ_keep (fun _ => rfl) h15 h15' x b)
  rcases hroot with e | e
  · exact ⟨rfl, hne, L, e ▸ hch2, ha⟩
  · rw [e] at hch2
    rw [hch2.zero] at ha
    simp at ha

theorem stable : Stable (n := n) prog PENDING Site (Win Wp none' "") Stab where
  load := by
    intro s hr k x r hins _
    obtain ⟨hp, rfl, rfl⟩ := load_at hins
    have hi := inv_reach hr
    obtain ⟨L, hL⟩ := hi.lists
    have hcur : (s.cpu k).l "cur" ≠ 0 := (hi.cpus k).2.2.1 (by omega)
    have hroot : droot (s.cpu k) = (s.cpu k).l "cur" := droot_cur (by omega)
    by_cases hP : s.g "next" ((s.cpu k).l "cur") = PENDING
    · exact Or.inr ⟨hp, by simpa [nextOf, Expr.eval] using hP⟩
    · refine Or.inl ⟨rfl, by simpa [nextOf, Expr.eval] using hP, L.LD k, hL.chD k, ?_⟩
      have := (hL.chD k).head_mem (by rw [hroot]; exact hcur)
      rw [hroot] at this
      simpa [nextOf, Expr.eval] using this
  own := by
    intro s hr k v ins hins _ hdr w a hst
    have hi := inv_reach hr
    have hk := hi.cpus k
    have hnc := shape.noCtx _ _ hins
    by_cases hin : 18 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33
    · rcases (by omega : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
          (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 24 ∨
          (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨
          (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨
          (s.cpu k).pc = 33) with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
      · -- 18: the remainder's exchange drains
        have : prog[18]? = some (.xchg "rst" restOf (.sym "THREAD_NONE" 0)) := by
          rw [prog_eq]; rfl
        rw [hp, this] at hins; cases hins
        simp [Instr.drains] at hdr
      · -- 19
        by_cases hc : (s.cpu k).l "rst" = 0
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 20 } } := by
            step_simp hp; simp [hc]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inr (by simp [droot])) hst
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by
            step_simp hp; simp [hc]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
      · -- 20: the list's exchange drains
        have : prog[20]? = some (.xchg "cur" (headOf .cpu) (.sym "THREAD_NONE" 0)) := by
          rw [prog_eq]; rfl
        rw [hp, this] at hins; cases hins
        simp [Instr.drains] at hdr
      · -- 21
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 23 } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 22
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 23, l := upd (s.cpu k).l "cur" ((s.cpu k).l "rst") } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 23
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 24, l := upd (s.cpu k).l "cnt" (0) } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 24
        by_cases hc : (s.cpu k).l "cur" ≠ 0 ∧ (s.cpu k).l "cnt" < BATCH
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 25 } } := by
            step_simp hp; simp [hc.1, hc.2]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 33 } } := by
            have hc' : (s.cpu k).l "cur" = 0 ∨ ¬ (s.cpu k).l "cnt" < BATCH := by
              by_cases a : (s.cpu k).l "cur" = 0
              · exact Or.inl a
              · exact Or.inr (fun b => hc ⟨a, b⟩)
            step_simp hp
            rcases hc' with a | b
            · simp [a]
            · by_cases a : (s.cpu k).l "cur" = 0 <;> simp [a, b]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
      · -- 25
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 26, l := upd (s.cpu k).l "nxt" (s.g "next" ((s.cpu k).l "cur")) } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 26
        by_cases hpn : (s.cpu k).l "nxt" = PENDING
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 27 } } := by
            step_simp hp; simp [hpn]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
        · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 29 } } := by
            step_simp hp; simp [hpn]
          rw [e] at hst
          exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
      · -- 27
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 28, l := upd (s.cpu k).l "nxt" (s.g "next" ((s.cpu k).l "cur")) } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 28
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 26 } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp])) hst
      · -- 29: the chain loses its head
        have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "cur") RUNNABLE, cpu := upd s.cpu k { s.cpu k with pc := 30 } } := by
          step_simp hp
        rw [e] at hst
        obtain ⟨rfl, hne, L, hch, ha⟩ := hst
        simp only [upd_same] at hch
        have hroot' : droot { s.cpu k with pc := 30 } = (s.cpu k).l "nxt" := by simp [droot]
        have hroot : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hp]
        rw [hroot'] at hch
        have hch2 : Chain (Succ s) ((s.cpu k).l "nxt") L :=
          hch.congr_on (fun x _ b => succ_keep (fun _ => by simp [Store.set_def])
            (by omega) (by simp) x b)
        have hnx := hk.2.2.2.2.1 hp
        refine ⟨rfl, by simpa [Store.set_def] using hne, (s.cpu k).l "cur" :: L, ?_,
          List.mem_cons_of_mem _ ha⟩
        rw [hroot]
        exact Chain.cons (hk.2.2.1 (by omega)) (Or.inl ⟨by rw [hnx.2]; exact hnx.1, hnx.2⟩) hch2
      · -- 30
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 31, l := upd (s.cpu k).l "cur" ((s.cpu k).l "nxt") } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 31
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 32, l := upd (s.cpu k).l "cnt" ((s.cpu k).l "cnt" + 1) } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 32
        have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 24 } } := by
          step_simp hp
        rw [e] at hst
        exact stab_local k _ (by omega) (by simp) (Or.inl (by simp [droot, hp, upd_apply])) hst
      · -- 33: the remainder's store is an exchange, and drains
        have : prog[33]? = some (.xchg "_" restOf (.var "cur")) := by
          rw [prog_eq]; rfl
        rw [hp, this] at hins; cases hins
        simp [Instr.drains] at hdr
    · -- outside the drain the next state has no chain
      obtain ⟨-, -, L, hch, ha⟩ := hst
      have hpc' := step_pc_mem (prog := prog) s k v hins hnc.1
      have hno := allPcs_at roots hins
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at hno
      rcases hno with hno | hno
      · exact absurd hno hin
      · have := hno _ hpc'
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
        have h0 : droot ((step prog s k v).cpu k) = 0 := droot_zero (by omega)
        rw [h0] at hch
        rw [hch.zero] at ha
        simp at ha
  other := by
    intro s hr k j v hjk w a hst
    obtain ⟨rfl, hne, L, hch, ha⟩ := hst
    have hi := inv_reach hr
    obtain ⟨L0, hL0⟩ := hi.lists
    have hLe : L = L0.LD j := Chain.unique_of_inv hi hch (hL0.chD j)
    have hmem : ∀ x, x ∈ L → L0.mem x := fun x hx => Or.inr ⟨j, hLe ▸ hx⟩
    have hk := hi.cpus k
    rcases hins : prog[(s.cpu k).pc]? with _ | ins
    · have : step prog s k v = s := by unfold step; rw [hins]
      rw [this]; exact ⟨rfl, hne, L, hch, ha⟩
    · have hnc := shape.noCtx _ _ hins
      have hcj : (step prog s k v).cpu j = s.cpu j := step_cpu_ne s k j v hjk
      refine ⟨rfl, ?_, L, ?_, ha⟩
      all_goals first | rw [hcj] | skip
      all_goals
        by_cases h13 : (s.cpu k).pc = 13
        · -- the PENDING store: to a thread on no chain
          have e : step prog s k v = { s with g := s.g.set "next" ((s.cpu k).l "t") PENDING, cpu := upd s.cpu k { s.cpu k with pc := 14 } } := by
            step_simp h13
          have hkp : preparing (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr (Or.inl h13)⟩
          have hnm : ∀ x, x ∈ L → x ≠ (s.cpu k).l "t" :=
            fun x hx e' => hL0.memP _ k (e' ▸ hmem x hx) hkp
          rw [e]
          first
            | (have := hnm a ha; simpa [Store.set_def, this] using hne)
            | (refine hch.congr_on (fun x hx b => (Succ_congr_at x ?_ (fun b => ?_) b).symm)
               · have := hnm x hx; simp [Store.set_def, this]
               · simp [linkTo, linking, h13])
        · by_cases h14 : (s.cpu k).pc = 14
          · -- the exchange: the new linker's thread is on no chain
            have e : step prog s k v = { s with g := s.g.set "head" ((s.cpu k).l "d") ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "prev" (s.g "head" ((s.cpu k).l "d")) } } := by
              step_simp h14
            have hkp : preparing (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr (Or.inr h14)⟩
            have hnm : ∀ x, x ∈ L → x ≠ (s.cpu k).l "t" :=
              fun x hx e' => hL0.memP _ k (e' ▸ hmem x hx) hkp
            rw [e]
            first
              | (simpa [Store.set_def] using hne)
              | (refine hch.congr_on (fun x hx b => (Succ_congr_at x ?_ (fun b => ?_) b).symm)
                 · simp [Store.set_def]
                 · have := hnm x hx
                   simp [linkTo, linking, h14, this, Ne.symm this])
          · by_cases h15 : (s.cpu k).pc = 15
            · -- the link's store: `Succ` is what the linker said
              have e : step prog s k v = { s with g := s.g.set "next" ((s.cpu k).l "t") ((s.cpu k).l "prev"), cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by
                step_simp h15
              have hkl : linking (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, h15⟩
              have hk15 := hk.2.2.2.2.2.2 h15
              have hprev : (s.cpu k).l "prev" ≠ PENDING := by have := PENDING_gt; omega
              rw [e]
              first
                | (have : a ≠ (s.cpu k).l "t" := fun e' => hne (e' ▸ hk15.1)
                   simpa [Store.set_def, this] using hne)
                | (refine hch.congr_on (fun x _ b => ?_)
                   by_cases hxt : x = (s.cpu k).l "t"
                   · subst hxt
                     constructor
                     · rintro (⟨hn, _⟩ | ⟨_, c, hc⟩)
                       · exact absurd hk15.1 hn
                       · have hck : c = k := hi.pushU c k _ (Or.inr hc.1) (Or.inr hkl)
                         subst hck
                         exact Or.inl ⟨by simp [Store.set_def, hprev],
                           by simp [Store.set_def, hc.2]⟩
                     · rintro (⟨_, e'⟩ | ⟨hn, c, hc⟩)
                       · simp [Store.set_def] at e'; subst e'
                         exact Or.inr ⟨hk15.1, k, ⟨hkl, rfl⟩⟩
                       · simp [Store.set_def] at hn; exact absurd hn hprev
                   · refine (Succ_congr_at x (by simp [Store.set_def, hxt]) (fun b => ?_) b).symm
                     simp [linkTo, linking, h15, Ne.symm hxt])
            · -- any other step: no link is written, no linker comes or goes
              have hstep := step_exec prog s k v hins hnc.1 hnc.2
              have hnext : ∀ x, (execInstr s.g (s.cpu k) v ins).1 "next" x = s.g "next" x := by
                intro x
                refine exec_g_frame ins s.g _ v (fun r hwr hh => ?_)
                have := allPcs_at linkWrites hins
                rw [hwr] at this
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
                  decide_eq_true_eq] at this
                rcases this with h1 | h1
                · exact h1 hh.1.symm
                · omega
              have hpc15 : (execInstr s.g (s.cpu k) v ins).2.pc ≠ 15 := by
                have := allPcs_at linkEntry hins
                simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
                  ne_eq] at this
                rcases this with h1 | h1
                · exact absurd h1 h14
                · exact h1 _ (exec_pc_mem _ _ _ _)
              rw [hstep]
              first
                | (simp only; rw [hnext]; exact hne)
                | exact hch.congr_on (fun x _ b => (succ_keep hnext h15 hpc15 x b).symm)
  apart := by
    intro s hr i j hij ins r hins hwr hst
    obtain ⟨hname, hne, L, hch, ha⟩ := hst
    have hi := inv_reach hr
    obtain ⟨L0, hL0⟩ := hi.lists
    have hLe : L = L0.LD j := Chain.unique_of_inv hi hch (hL0.chD j)
    have := allPcs_at linkWrites hins
    rw [hwr] at this
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at this
    rcases this with h1 | ⟨hp, rfl⟩
    · exact h1 hname
    · simp only [nextOf, Ref.eval_at, Expr.eval] at hne ha
      rcases hp with hp | hp
      · exact hL0.memP _ i (Or.inr ⟨j, hLe ▸ ha⟩) ⟨rfl, Or.inr (Or.inl hp)⟩
      · exact hne ((hi.cpus i).2.2.2.2.2.2 hp).1

/-! ## The theorems -/

section tso
variable {T : SysT n}

theorem tolerant : Tolerant (n := n) prog PENDING Site (fun pc => none' pc = true) Stab
    (fun _ _ _ _ => False) :=
  Tolerant.none (fun _ h => by cases h)

/-- Every TSO-reachable state has an SC-reachable state with its
memory as drained and its CPUs, up to the spin. -/
theorem wakebatch_view (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.view.g ∧ ∀ c, Rel Sp (s.cpu c) (T.cpu c) := by
  obtain ⟨s, hr, hg, -, hc⟩ := wait_view shape spin stable tolerant h
  exact ⟨s, hr, hg, hc⟩

/-- The spin does not move what the theorems read of a CPU. -/
theorem rel_roles {c c' : Cpu} (h : Rel Sp c c') :
    droot c' = droot c ∧ (∀ τ, preparing c' τ ↔ preparing c τ) ∧
      (∀ τ, linking c' τ ↔ linking c τ) ∧ (∀ τ b, linkTo c' τ b ↔ linkTo c τ b) := by
  rcases h with rfl | h
  · exact ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · have hp := h.pc
    have hcur : c'.l "cur" = c.l "cur" := h.2.1 "cur" (by decide)
    refine ⟨?_, fun τ => ?_, fun τ => ?_, fun τ b => ?_⟩
    · rw [droot_cur (by omega), droot_cur (by omega), hcur]
    · simp only [preparing]
      constructor <;> (intro h'; omega)
    · simp only [linking]
      constructor <;> (intro h'; omega)
    · simp only [linkTo, linking]
      constructor <;> (intro h'; omega)

/-- The SC state of `wakebatch_view` has the view's chains. -/
theorem view_succ {s : Sys n} (hg : s.g = T.view.g) (hc : ∀ c, Rel Sp (s.cpu c) (T.cpu c)) :
    Succ T.view = Succ s := by
  funext a b
  apply propext
  simp only [Succ, ← hg]
  have : (∃ c, linkTo (T.view.cpu c) a b) ↔ (∃ c, linkTo (s.cpu c) a b) :=
    ⟨fun ⟨c, h⟩ => ⟨c, ((rel_roles (hc c)).2.2.2 a b).1 h⟩,
     fun ⟨c, h⟩ => ⟨c, ((rel_roles (hc c)).2.2.2 a b).2 h⟩⟩
  rw [this]

/-- Lists and private chains have no duplicates and share no thread,
under TSO. -/
theorem chains_separate_tso (h : ReachT prog (initT n) T) :
    (∀ d L, Chain (Succ T.view) (T.view.g "head" d) L → L.Nodup) ∧
    (∀ c L, Chain (Succ T.view) (droot (T.cpu c)) L → L.Nodup) ∧
    (∀ d d' L L', Chain (Succ T.view) (T.view.g "head" d) L →
       Chain (Succ T.view) (T.view.g "head" d') L' → ∀ τ, τ ∈ L → τ ∈ L' → d = d') ∧
    (∀ c c' L L', Chain (Succ T.view) (droot (T.cpu c)) L →
       Chain (Succ T.view) (droot (T.cpu c')) L' → ∀ τ, τ ∈ L → τ ∈ L' → c = c') ∧
    (∀ d c L L', Chain (Succ T.view) (T.view.g "head" d) L →
       Chain (Succ T.view) (droot (T.cpu c)) L' → ∀ τ, τ ∈ L → τ ∉ L') := by
  obtain ⟨s, hr, hg, hc⟩ := wakebatch_view h
  have hd : ∀ c, droot (T.cpu c) = droot (s.cpu c) := fun c => (rel_roles (hc c)).1
  rw [view_succ hg hc, ← hg]
  simp only [hd]
  exact chains_separate hr

/-- A thread on some CPU's list, or on some CPU's private chain, in
the drained view. -/
theorem view_on {s : Sys n} (hg : s.g = T.view.g) (hc : ∀ c, Rel Sp (s.cpu c) (T.cpu c))
    (τ : Nat) : (onList T.view τ ↔ onList s τ) ∧ (onChain T.view τ ↔ onChain s τ) := by
  have hd : ∀ c, droot (T.view.cpu c) = droot (s.cpu c) := fun c => (rel_roles (hc c)).1
  simp only [onList, onChain, view_succ hg hc, ← hg, hd]
  exact ⟨trivial, trivial⟩

/-- WAKING is exactly "in flight", under TSO: won but not yet
published, or on a list, or on a private chain. -/
theorem waking_in_flight_tso (h : ReachT prog (initT n) T) (τ : Nat) :
    T.view.g "state" τ = WAKING ↔
      (∃ c, preparing (T.cpu c) τ) ∨ onList T.view τ ∨ onChain T.view τ := by
  obtain ⟨s, hr, hg, hc⟩ := wakebatch_view h
  have hp : (∃ c, preparing (T.cpu c) τ) ↔ (∃ c, preparing (s.cpu c) τ) :=
    ⟨fun ⟨c, h⟩ => ⟨c, ((rel_roles (hc c)).2.1 τ).1 h⟩,
     fun ⟨c, h⟩ => ⟨c, ((rel_roles (hc c)).2.1 τ).2 h⟩⟩
  rw [(view_on hg hc τ).1, (view_on hg hc τ).2, hp, ← hg]
  exact waking_in_flight hr τ

/-- The drain's RUNNABLE store is to the head of that CPU's private
chain, WAKING and on no list and no other chain, under TSO. -/
theorem drain_pops_head_tso (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 29) :
    (∃ L, Chain (Succ T.view) (droot (T.cpu c)) ((T.cpu c).l "cur" :: L)) ∧
    T.view.g "state" ((T.cpu c).l "cur") = WAKING ∧
    ¬ onList T.view ((T.cpu c).l "cur") ∧
    (∀ c' L, c' ≠ c → Chain (Succ T.view) (droot (T.cpu c')) L → (T.cpu c).l "cur" ∉ L) := by
  obtain ⟨s, hr, hg, hc⟩ := wakebatch_view h
  have hd : ∀ c, droot (T.cpu c) = droot (s.cpu c) := fun c => (rel_roles (hc c)).1
  have hsc : s.cpu c = T.cpu c := by
    rcases hc c with e | e
    · exact e
    · have := e.pc; omega
  rw [(view_on hg hc _).1, view_succ hg hc, ← hg]
  simp only [hd]
  rw [← hsc]
  exact drain_pops_head hr c (by rw [hsc]; exact hp)

/-- A chain node whose link reads PENDING once the buffers have
drained has exactly one CPU about to write it, under TSO. -/
theorem pending_has_linker_tso (h : ReachT prog (initT n) T) {r : Nat} {L : List Nat}
    (hch : Chain (Succ T.view) r L) (a : Nat) (ha : a ∈ L)
    (hpend : T.view.g "next" a = PENDING) :
    ∃ c, linking (T.cpu c) a ∧ ∀ c', linking (T.cpu c') a → c' = c := by
  obtain ⟨s, hr, hg, hc⟩ := wakebatch_view h
  rw [view_succ hg hc] at hch
  obtain ⟨c, hl, hu⟩ := pending_has_linker hr hch a ha (by rw [hg]; exact hpend)
  exact ⟨c, ((rel_roles (hc c)).2.2.1 a).2 hl,
    fun c' hl' => hu c' (((rel_roles (hc c')).2.2.1 a).1 hl')⟩

/-- What the drainer's spin waits for under TSO: a chain node whose
link reads PENDING in memory has exactly one CPU about to write it,
or the store is in a CPU's buffer. -/
theorem spin_waits_tso (h : ReachT prog (initT n) T) {r : Nat} {L : List Nat}
    (hch : Chain (Succ T.view) r L) (a : Nat) (ha : a ∈ L) (hpend : T.g "next" a = PENDING) :
    (∃ c, linking (T.cpu c) a ∧ ∀ c', linking (T.cpu c') a → c' = c) ∨
    (∃ c, ∃ e ∈ T.buf c, e.1 = "next" ∧ e.2.1 = a) := by
  by_cases hv : T.view.g "next" a = PENDING
  · exact Or.inl (pending_has_linker_tso h hch a ha hv)
  · refine Or.inr (Classical.byContradiction fun hno => hv ?_)
    rw [SysT.view_g, drainAll_at _ _ _ _ (fun j e he hh => hno ⟨j, e, he, hh⟩)]
    exact hpend

/-- Memory under TSO is the memory of an SC-reachable state, in which
a CPU with nothing pending is as in `T`, up to the spin. -/
theorem wakebatch_mem_tso (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.g ∧
      ∀ j, T.buf j = [] → Rel Sp (s.cpu j) (T.cpu j) := by
  obtain ⟨s, ah, lag, hs⟩ := wait_tso shape spin stable tolerant h
  refine ⟨s, hs.reach, hs.mem_eq (fun j => ?_), fun j hb => hs.sync j hb⟩
  rcases hah : ah j with _ | e
  · rfl
  · exact (hs.late j e hah).elim

end tso

/-- info: 'Scheduler.WakeBatch.wakebatch_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakebatch_view

/-- info: 'Scheduler.WakeBatch.chains_separate_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chains_separate_tso

/-- info: 'Scheduler.WakeBatch.waking_in_flight_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waking_in_flight_tso

/-- info: 'Scheduler.WakeBatch.drain_pops_head_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_pops_head_tso

/-- info: 'Scheduler.WakeBatch.pending_has_linker_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker_tso

/-- info: 'Scheduler.WakeBatch.spin_waits_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_waits_tso

end Scheduler.WakeBatch
