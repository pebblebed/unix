-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lw

/-!
# scheduler/whole4_lo.lean

Facts of the loop's own locals and own per-CPU words, with
lenders beside it (Linear PEB-1171), of every state the joined
system reaches (`more_jreach`). They are what
scheduler/whole4_lr.lean's header lists as the loop's to supply to
the relation R, proved here before R and apart from it: no lender
writes a local of the loop or one of its per-CPU words
(scheduler/whole4_lw.lean), so none needs the run queues.

  - THE WAKE'S THREAD is a worker's id: from the compare-and-swap
    to the enqueue or the push (pcs 25 to 39) `t` is 5 to 12, and
    so is the arrival's enqueue's `et` (35 to 73). A drain's cursor
    `wc` is not NONE where it takes a thread (90 to 94), nor then
    the drain's enqueue's `et` (95 to 133).
  - THE QUEUE INDEX is below 16 where a stretch takes its lock: at
    an enqueue's first pc (40, 100, 237) `eq` is the CPU's number
    or that plus 8; through the pick's rounds (149 to 191) `q` is
    below 16.
  - THE THREAD HELD IS A THREAD: `current[k]` is not 0 from the
    boot's store of it on, but between the block's two stores (274
    and 275); at a switch `next` is not 0; and through the finish
    (to 282) `prev[k]` and `next[k]` are not 0.
  - THE PASS THAT KEEPS ITS THREAD PICKED NONE: `next` is 0 from
    the test that found it so (193 to 205), and at 208 and 210 it
    is 0 unless `dosw` is 1. So a pass that leaves at 210 without
    switching has no thread in the pick's hand.
  - AT THE SWITCH THE WORDS ARE THE LOCALS: from their stores to
    the switch, `prev[k]` is `current[k]` (212 to 216) and
    `next[k]` is the local `next` (214 to 216). What R says of the
    seats by the words after the switch is what it said by
    `current[k]` and `next` before it.

## The pick's rounds

`q` is `me + 8` (the pinned queue), then `me`, then
`(me + off) % nc` for `off` 1, 2, ... where `nc` is a count of CPUs
chosen below 5, and may be 0. The rounds are bounded by `lim`,
which is 2 or `nc + 1`. With `nc = 0` the third assignment happens
at most once, with `off = 1`, and gives `me + 1` (the model's
remainder by 0 is the dividend); no pick follows it, but the bound
is stated of `q` at every pc of the rounds, so the proof carries
`off` against `rnd` to see that (clauses `offA` to `a191`). The
model's `nc` is looser than the kernel's: scheduler/loop.c takes it
from smp_online(), which arch/x86_64/hal/smp.c starts at 1 and
stores once with the count of CPUs that came up (trusted C, read,
not proved here), so the kernel never takes a remainder by 0. The
bound proved holds either way.

## What it rests on

`OwnWords` and `IdsOK` of the state (scheduler/whole4_lw.lean,
whole4_li.lean), saved contexts at the entry, and at most MAX_CPUS
CPUs (a CPU's number below 4). One decided table of the loop's
listing (`more_tbl`): off forty-one pcs taken one by one, an
instruction is plain, enters no clause's range from outside it,
assigns no local a clause in range reads, and writes no word a
clause in range reads.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The ranges -/

def rT24 (p : Nat) : Bool := p == 24
def rT25 (p : Nat) : Bool := 25 ≤ p && p ≤ 39
def rEq (p : Nat) : Bool := p == 38 || p == 40 || p == 98 || p == 100 || p == 235 || p == 237
def rQ (p : Nat) : Bool := 149 ≤ p && p ≤ 191
def rNc (p : Nat) : Bool := 143 ≤ p && p ≤ 191
def rLim (p : Nat) : Bool := 144 ≤ p && p ≤ 191
def r150 (p : Nat) : Bool := p == 150
def rOffA (p : Nat) : Bool := 151 ≤ p && p ≤ 185
def rLt (p : Nat) : Bool := 152 ≤ p && p ≤ 185
def r186 (p : Nat) : Bool := p == 186
def r187 (p : Nat) : Bool := p == 187 || p == 188
def r189 (p : Nat) : Bool := p == 189 || p == 190
def r191 (p : Nat) : Bool := p == 191
def rDs (p : Nat) : Bool := p == 208 || p == 210
def rD0 (p : Nat) : Bool := p == 205
def rNx (p : Nat) : Bool := p == 207 || p == 209 || (211 ≤ p && p ≤ 216)
def rCur (p : Nat) : Bool := (5 ≤ p && p ≤ 273) || (276 ≤ p && p ≤ 283)
def rPrev (p : Nat) : Bool := 212 ≤ p && p ≤ 282
def rNext (p : Nat) : Bool := 214 ≤ p && p ≤ 282
def rNK (p : Nat) : Bool := 193 ≤ p && p ≤ 205
def rPC (p : Nat) : Bool := 212 ≤ p && p ≤ 216
def rNL (p : Nat) : Bool := 214 ≤ p && p ≤ 216
def rEtA (p : Nat) : Bool := 35 ≤ p && p ≤ 73
def rWcN (p : Nat) : Bool := 90 ≤ p && p ≤ 94
def rEtB (p : Nat) : Bool := 95 ≤ p && p ≤ 133

/-- What one CPU's locals and words satisfy, by pc. -/
structure MoreCpu (g : Store) (c : Cpu) : Prop where
  t24 : rT24 c.pc = true → c.l "t" < 8
  t25 : rT25 c.pc = true → 5 ≤ c.l "t" ∧ c.l "t" ≤ 12
  eq : rEq c.pc = true → c.l "eq" = c.id ∨ c.l "eq" = c.id + 8
  q : rQ c.pc = true → c.l "q" < 16
  nc : rNc c.pc = true → c.l "nc" < 5
  lim : rLim c.pc = true → c.l "lim" = 2 ∨ c.l "lim" = c.l "nc" + 1
  o150 : r150 c.pc = true → c.l "off" = 1
  offA : rOffA c.pc = true → (c.l "rnd" = 0 ∧ c.l "off" = 1) ∨ (1 ≤ c.l "rnd" ∧ c.l "off" = c.l "rnd")
  lt : rLt c.pc = true → c.l "rnd" < c.l "lim"
  a186 : r186 c.pc = true → c.l "rnd" ≤ c.l "lim" ∧ ((c.l "rnd" = 1 ∧ c.l "off" = 1) ∨ (2 ≤ c.l "rnd" ∧ c.l "off" + 1 = c.l "rnd"))
  a187 : r187 c.pc = true → c.l "rnd" = 1 ∧ c.l "off" = 1 ∧ c.l "rnd" ≤ c.l "lim"
  a189 : r189 c.pc = true → c.l "rnd" ≤ c.l "lim" ∧ 2 ≤ c.l "rnd" ∧ c.l "off" + 1 = c.l "rnd"
  a191 : r191 c.pc = true → 1 ≤ c.l "rnd" ∧ c.l "off" = c.l "rnd" ∧ c.l "rnd" ≤ c.l "lim"
  ds : rDs c.pc = true → c.l "dosw" = 1 → c.l "next" ≠ 0
  d0 : rD0 c.pc = true → c.l "dosw" = 0
  nx : rNx c.pc = true → c.l "next" ≠ 0
  cur : rCur c.pc = true → g "current" c.id ≠ 0
  prev : rPrev c.pc = true → g "prev" c.id ≠ 0
  next : rNext c.pc = true → g "next" c.id ≠ 0
  nk : rNK c.pc = true → c.l "next" = 0
  dz : rDs c.pc = true → c.l "dosw" ≠ 1 → c.l "next" = 0
  pc : rPC c.pc = true → g "prev" c.id = g "current" c.id
  nl : rNL c.pc = true → g "next" c.id = c.l "next"
  etA : rEtA c.pc = true → 5 ≤ c.l "et" ∧ c.l "et" ≤ 12
  wcN : rWcN c.pc = true → c.l "wc" ≠ 0
  etB : rEtB c.pc = true → c.l "et" ≠ 0

def MoreInv (s : Sys n) : Prop := ∀ k, MoreCpu s.g (s.cpu k)

/-- It reads three words of the store, at the CPU's number. -/
theorem MoreCpu.of_g {g g' : Store} {c : Cpu} (h : MoreCpu g c)
    (e1 : g' "current" c.id = g "current" c.id) (e2 : g' "prev" c.id = g "prev" c.id)
    (e3 : g' "next" c.id = g "next" c.id) : MoreCpu g' c :=
  { h with cur := fun hr => by rw [e1]; exact h.cur hr
           prev := fun hr => by rw [e2]; exact h.prev hr
           next := fun hr => by rw [e3]; exact h.next hr
           pc := fun hr => by rw [e2, e1]; exact h.pc hr
           nl := fun hr => by rw [e3]; exact h.nl hr }

/-! ## The table -/

private def moreEdge : List Nat :=
  [4, 23, 24, 28, 34, 37, 39, 89, 94, 97, 99, 142, 143, 145, 148, 149, 150, 151, 185, 186, 187, 188, 189, 190, 191, 192, 204, 205, 206, 207, 209, 210, 211, 213, 216, 227, 230, 234, 236, 273, 275]

private def g1R : List (Nat → Bool) :=
  [rT24, rT25, rEq, rQ, rNc, rLim, r150, rOffA, rLt, r186, r187, r189, r191, rEtA, rWcN, rEtB]
private def g1L : List String := ["t", "eq", "q", "nc", "lim", "rnd", "off", "et", "wc"]
private def g2R : List (Nat → Bool) := [rDs, rD0, rNx, rNK]

private def moreChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (g1R ++ g2R ++ [rCur, rPrev, rNext, rPC, rNL]).all (fun r => !r q || r p) &&
    (!(g1R.any (fun r => r q)) || g1L.all (fun x => i.def? != some x)) &&
    (!(g2R.any (fun r => r q)) || (i.def? != some "dosw" && i.def? != some "next")) &&
    (!rCur q || i.keepsW "current") && (!rPrev q || i.keepsW "prev") &&
    (!rNext q || i.keepsW "next"))

private theorem more_tbl : allPcs prog 284 moreEdge.contains moreChk = true := by decide +kernel

/-! ## The step -/

private theorem choose_lt (v b : Nat) (hb : 0 < b) : (if v < b then v else 0) < b := by
  split <;> omega

/-- Closes one clause after one evaluated step; `hr` is the clause's
range at the new pc. -/
local macro "mclose " h:ident : tactic => `(tactic| first
  | exact absurd $h (by decide)
  | exact choose_lt _ _ (by decide)
  | exact of_decide_eq_true (by assumption)
  | (simp_all [upd_apply]; done)
  | (simp_all [upd_apply] <;> omega)
  | (split at $h:ident <;> first
      | exact absurd $h (by decide)
      | (simp_all [upd_apply]; done)
      | (simp_all [upd_apply] <;> omega)))

set_option maxHeartbeats 3200000 in
private theorem more_self (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n} (ids : IdsOK s)
    (own : OwnWords s) (h : MoreInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    MoreCpu (step prog s k v).g ((step prog s k v).cpu k) := by
  have hk := h k
  have ho := own k
  have hid4 : (s.cpu k).id < 4 := by
    rw [ids k]; have := k.isLt; unfold Scheduler.Loop.NCPU at hn; omega
  by_cases bound : (s.cpu k).pc < 284
  · by_cases h216 : (s.cpu k).pc = 216
    · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
        have := savedAt_step hs k v ((s.cpu k).l "next")
        simpa [step, hsw, Expr.eval] using this
      have hg : (step prog s k v).g = s.g := by simp only [step, hsw]
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by
        simp [step, hsw]
      have c1 := hk.cur (by rw [h216]; decide)
      have c2 := hk.prev (by rw [h216]; decide)
      have c3 := hk.next (by rw [h216]; decide)
      constructor
      case cur => intro _; rw [hg, hid]; exact c1
      case prev => intro _; rw [hg, hid]; exact c2
      case next => intro _; rw [hg, hid]; exact c3
      all_goals
        intro hr
        rcases hpc with e | e <;> rw [e] at hr <;>
          simp [rT24, rT25, rEq, rQ, rNc, rLim, r150, rOffA, rLt, r186, r187, r189, r191, rDs, rD0,
            rNx, rNK, rPC, rNL, rEtA, rWcN, rEtB, ENTRY] at hr
    by_cases ex : moreEdge.contains (s.cpu k).pc = true
    · simp only [moreEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
      have hme : meR (s.cpu k).pc = true → (s.cpu k).l "me" = (s.cpu k).id := ho.me
      have hself : selfR (s.cpu k).pc = true → (s.cpu k).l "self" = (s.cpu k).id + 1 := ho.self
      have hcur : curR (s.cpu k).pc = true → (s.cpu k).l "cur" = s.g "current" (s.cpu k).id :=
        ho.cur
      have hidl : idlR (s.cpu k).pc = true → (s.cpu k).l "idl" = (s.cpu k).id + 1 := ho.idl
      have hnn : nR (s.cpu k).pc = true → (s.cpu k).l "n" = s.g "next" (s.cpu k).id := ho.n
      obtain ⟨f_t24, f_t25, f_eq, f_q, f_nc, f_lim, f_o150, f_offA, f_lt, f_a186, f_a187, f_a189, f_a191, f_ds, f_d0, f_nx, f_cur, f_prev, f_next, f_nk, f_dz, f_pc, f_nl, f_etA, f_wcN, f_etB⟩ := hk
      rcases ex with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      all_goals first
        | exact absurd hp h216
        | (rw [hp] at hme hself hcur hidl hnn f_t24 f_t25 f_eq f_q f_nc f_lim f_o150 f_offA f_lt f_a186 f_a187 f_a189 f_a191 f_ds f_d0 f_nx f_cur f_prev f_next f_nk f_dz f_pc f_nl f_etA f_wcN f_etB
           simp only [meR, selfR, curR, idlR, nR, rT24, rT25, rEq, rQ, rNc, rLim, r150, rOffA, rLt, r186, r187, r189, r191, rDs, rD0, rNx, rCur, rPrev, rNext, rNK, rPC, rNL, rEtA, rWcN, rEtB, Bool.or_eq_true, Bool.and_eq_true,
             decide_eq_true_eq, beq_iff_eq] at hme hself hcur hidl hnn f_t24 f_t25 f_eq f_q f_nc f_lim f_o150 f_offA f_lt f_a186 f_a187 f_a189 f_a191 f_ds f_d0 f_nx f_cur f_prev f_next f_nk f_dz f_pc f_nl f_etA f_wcN f_etB
           step_simp hp prog_eq with [progL]
           try simp only [upd_same]
           first
           | (guard_hyp hp : (s.cpu k).pc = 189
              have e1 := hme (by first | omega | decide)
              have e2 := f_nc (by first | omega | decide)
              have e3 := f_lim (by first | omega | decide)
              have e4 := f_a189 (by first | omega | decide)
              have e5 := f_cur (by first | omega | decide)
              have e6 := f_q (by first | omega | decide)
              have hq : ((s.cpu k).l "me" + (s.cpu k).l "off") % (s.cpu k).l "nc" < 16 := by
                rcases Nat.eq_zero_or_pos ((s.cpu k).l "nc") with e0 | e0
                · rw [e0, Nat.mod_zero]; omega
                · have := Nat.mod_lt ((s.cpu k).l "me" + (s.cpu k).l "off") e0
                  omega
              clear hme hself hcur hidl hnn f_t24 f_t25 f_eq f_q f_nc f_lim f_o150 f_offA f_lt
                f_a186 f_a187 f_a189 f_a191 f_ds f_d0 f_nx f_cur f_prev f_next f_nk f_dz f_pc f_nl f_etA f_wcN f_etB
              constructor <;> intro hr <;> (try simp only [hp] at hr) <;>
                first
                | exact absurd hr (by decide)
                | (simp only [upd_same]; exact hq)
                | exact e5
                | (simp [upd_apply] <;> omega))
           | ((try split) <;> constructor <;> intro hr <;> (try simp only [hp] at hr) <;>
                mclose hr))
    · obtain ⟨i, hi, chk⟩ := allPcs_get more_tbl bound (by simpa using ex)
      simp only [moreChk, Bool.and_eq_true, List.all_eq_true] at chk
      obtain ⟨pl, hall⟩ := chk
      have hq := hall _ (step_pc_succs (v := v) hi pl)
      obtain ⟨⟨⟨⟨⟨hin, h1⟩, h2⟩, hc⟩, hp'⟩, hx⟩ := hq
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by rw [step_cpu hi pl, exec_id]
      have hl : ∀ y, i.def? ≠ some y →
          ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
        step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
      have hg : ∀ w, i.keepsW w = true → ∀ x, (step prog s k v).g w x = s.g w x := fun w hw x =>
        step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) x
      have back : ∀ r, r ∈ g1R ++ g2R ++ [rCur, rPrev, rNext, rPC, rNL] →
          r ((step prog s k v).cpu k).pc = true → r (s.cpu k).pc = true := fun r hr hq' => by
        have := hin r hr
        simpa [hq'] using this
      have l1 : ∀ r, r ∈ g1R → r ((step prog s k v).cpu k).pc = true → ∀ x, x ∈ g1L →
          ((step prog s k v).cpu k).l x = (s.cpu k).l x := fun r hr hq' x hx' => by
        have e : g1R.any (fun r => r ((step prog s k v).cpu k).pc) = true :=
          List.any_eq_true.2 ⟨r, hr, hq'⟩
        rw [e] at h1
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true, bne_iff_ne, ne_eq] at h1
        exact hl x (h1 x hx')
      have l2 : ∀ r, r ∈ g2R → r ((step prog s k v).cpu k).pc = true →
          ((step prog s k v).cpu k).l "dosw" = (s.cpu k).l "dosw" ∧
          ((step prog s k v).cpu k).l "next" = (s.cpu k).l "next" := fun r hr hq' => by
        have e : g2R.any (fun r => r ((step prog s k v).cpu k).pc) = true :=
          List.any_eq_true.2 ⟨r, hr, hq'⟩
        rw [e] at h2
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
        exact ⟨hl _ h2.1, hl _ h2.2⟩
      constructor
      · intro hr; rw [l1 rT24 (by simp [g1R]) hr "t" (by simp [g1L])]; exact hk.t24 (back rT24 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rT25 (by simp [g1R]) hr "t" (by simp [g1L])]; exact hk.t25 (back rT25 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rEq (by simp [g1R]) hr "eq" (by simp [g1L]), hid]; exact hk.eq (back rEq (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rQ (by simp [g1R]) hr "q" (by simp [g1L])]; exact hk.q (back rQ (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rNc (by simp [g1R]) hr "nc" (by simp [g1L])]; exact hk.nc (back rNc (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rLim (by simp [g1R]) hr "lim" (by simp [g1L]), l1 rLim (by simp [g1R]) hr "nc" (by simp [g1L])]; exact hk.lim (back rLim (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 r150 (by simp [g1R]) hr "off" (by simp [g1L])]; exact hk.o150 (back r150 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rOffA (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 rOffA (by simp [g1R]) hr "off" (by simp [g1L])]; exact hk.offA (back rOffA (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rLt (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 rLt (by simp [g1R]) hr "lim" (by simp [g1L])]; exact hk.lt (back rLt (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 r186 (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 r186 (by simp [g1R]) hr "lim" (by simp [g1L]), l1 r186 (by simp [g1R]) hr "off" (by simp [g1L])]; exact hk.a186 (back r186 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 r187 (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 r187 (by simp [g1R]) hr "off" (by simp [g1L]), l1 r187 (by simp [g1R]) hr "lim" (by simp [g1L])]; exact hk.a187 (back r187 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 r189 (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 r189 (by simp [g1R]) hr "lim" (by simp [g1L]), l1 r189 (by simp [g1R]) hr "off" (by simp [g1L])]; exact hk.a189 (back r189 (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 r191 (by simp [g1R]) hr "rnd" (by simp [g1L]), l1 r191 (by simp [g1R]) hr "off" (by simp [g1L]), l1 r191 (by simp [g1R]) hr "lim" (by simp [g1L])]; exact hk.a191 (back r191 (by simp [g1R, g2R]) hr)
      · intro hr; rw [(l2 rDs (by simp [g2R]) hr).1, (l2 rDs (by simp [g2R]) hr).2]; exact hk.ds (back rDs (by simp [g1R, g2R]) hr)
      · intro hr; rw [(l2 rD0 (by simp [g2R]) hr).1]; exact hk.d0 (back rD0 (by simp [g1R, g2R]) hr)
      · intro hr; rw [(l2 rNx (by simp [g2R]) hr).2]; exact hk.nx (back rNx (by simp [g1R, g2R]) hr)
      · intro hr
        rw [hr] at hc; rw [hid, hg _ (by simpa using hc)]
        exact hk.cur (back rCur (by simp [g1R, g2R]) hr)
      · intro hr
        rw [hr] at hp'; rw [hid, hg _ (by simpa using hp')]
        exact hk.prev (back rPrev (by simp [g1R, g2R]) hr)
      · intro hr
        rw [hr] at hx; rw [hid, hg _ (by simpa using hx)]
        exact hk.next (back rNext (by simp [g1R, g2R]) hr)
      · intro hr; rw [(l2 rNK (by simp [g2R]) hr).2]; exact hk.nk (back rNK (by simp [g1R, g2R]) hr)
      · intro hr; rw [(l2 rDs (by simp [g2R]) hr).1, (l2 rDs (by simp [g2R]) hr).2]; exact hk.dz (back rDs (by simp [g1R, g2R]) hr)
      · intro hr
        have r1 : rCur ((step prog s k v).cpu k).pc = true := by
          simp only [rPC, rCur, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢; omega
        have r2 : rPrev ((step prog s k v).cpu k).pc = true := by
          simp only [rPC, rPrev, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢; omega
        rw [r1] at hc; rw [r2] at hp'
        rw [hid, hg "prev" (by simpa using hp'), hg "current" (by simpa using hc)]
        exact hk.pc (back rPC (by simp [g1R, g2R]) hr)
      · intro hr
        have r1 : rNext ((step prog s k v).cpu k).pc = true := by
          simp only [rNL, rNext, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢; omega
        have r2 : rNx ((step prog s k v).cpu k).pc = true := by
          simp only [rNL, rNx, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr ⊢
          omega
        rw [r1] at hx
        rw [hid, hg _ (by simpa using hx), (l2 rNx (by simp [g2R]) r2).2]
        exact hk.nl (back rNL (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rEtA (by simp [g1R]) hr "et" (by simp [g1L])]; exact hk.etA (back rEtA (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rWcN (by simp [g1R]) hr "wc" (by simp [g1L])]; exact hk.wcN (back rWcN (by simp [g1R, g2R]) hr)
      · intro hr; rw [l1 rEtB (by simp [g1R]) hr "et" (by simp [g1L])]; exact hk.etB (back rEtB (by simp [g1R, g2R]) hr)
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact hk

/-- **A step of the loop keeps it.** -/
theorem moreInv_step (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n} (ids : IdsOK s)
    (own : OwnWords s) (h : MoreInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    MoreInv (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj; exact more_self hn ids own h hs j v
  · rw [step_cpu_other prog s k j v hj]
    have ne : (s.cpu j).id ≠ k.val := by
      rw [ids j]; exact fun e => hj (Fin.ext e)
    exact (h j).of_g (own_frame ids own k v rfl ne) (own_frame ids own k v rfl ne)
      (own_frame ids own k v rfl ne)

/-- **A lender's step keeps it**: it writes none of the three. -/
theorem moreInv_lstep {x : Joint n m} (h : MoreInv x.p) (j : Fin m) (v : Nat)
    (hl : LPath (x.ag j)) : MoreInv (lstep x j v).p := by
  obtain ⟨i, hi, chk⟩ := allPcs_get lender_own (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
  simp only [Bool.and_eq_true] at chk
  have keep : ∀ w, i.keepsW w = true → ∀ y, (lstep x j v).p.g w y = x.p.g w y := fun w hw y =>
    step_keepsW (s := x.sa) (fun ins h' => by
      have h'' : RunQueue3.prog[(x.ag j).pc]? = some ins := h'
      rw [hi] at h''; cases h''; exact hw) y
  intro k
  exact (h k).of_g (keep _ chk.1.1.1 _) (keep _ chk.1.1.2 _) (keep _ chk.1.2 _)

/-- **Of every state the joined system reaches**, at most MAX_CPUS
CPUs. -/
theorem more_jreach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    MoreInv x.p := by
  induction h with
  | init =>
    intro k
    constructor <;> intro hr <;>
      simp [jinit, init, rT24, rT25, rEq, rQ, rNc, rLim, r150, rOffA, rLt, r186, r187, r189, r191, rDs, rD0, rNx, rCur, rPrev, rNext, rNK, rPC, rNL, rEtA, rWcN, rEtB] at hr
  | step hr hs ih =>
    obtain ⟨ids, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v => exact moreInv_step hn ids (own_jreach hr) ih saved k v
    | lender j v _ => exact moreInv_lstep ih j v (lpath_reach hr j)
    | call j _ => exact ih

/-- info: 'Scheduler.Whole4.more_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms more_jreach

end Scheduler.Whole4
