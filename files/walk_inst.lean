-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_env
import files.mtabd_lin
import files.mtab_boot

/-!
# files/walk_inst.lean

Each answer a walk is given of the mount table is the table's at one
instant between the question's call and its return; so the walk
arrives where the path names in every world that agrees with the
table at each of the walk's readings.

files/walk_env.lean's theorem is of a world that answers as the walk
was answered. Here is what the answers are, of the same runs
(files/walk.lean's program beside an environment that changes the
records' words):

* `rooted_inst`: `mount_rooted_at(dir)`'s answer is `raOf` of memory
  as it was at an instant at which the CPU was in the reader, and
  stayed in it until the return. It reads one word that changes, the
  record's root, once.
* `covering_inst`: `mount_covering(v)`'s answer, `v` not NULL, is
  `cvOf` of memory at such an instant, when the records' `covered`
  words through the run are files/mtabd_lin.lean's `Hist` (at each
  instant at most one record covers a vnode; a step changes at most
  one record's word, from NULL or to NULL: what `run_hist` proves of
  files/mtabd.lean's program) and the table is a list (`Chain`: the
  list is linked at boot and nothing writes it). The scan reads each
  record's word once, in the list's order: a record read covering
  `v` is the one that covers it then (`Hist.uq`), and of a scan that
  found none, either an instant came at which nothing covered `v`,
  or the record that covered `v` at the first read still does at
  the last and is none of the list's (`Hist.between`, as
  `Hist.scan_none` has it, carried here as `Key` along the scan).
* A crossing's second look (`prov`, and `sees_mounts`'s two cases).
  In `mount_up` the look's answer, the record if its root is `dir`
  and NULL if not, is `raOf` of memory at the look's instant: the
  record in hand is `dir`'s `mnt`, which nothing writes. In
  `mount_down` it is `cvOf` of memory at an instant no later than
  the look: the record, when it covers `w` still (the one record
  that does, `Hist.uq`); NULL, at an instant since the reader's at
  which nothing covered `w` (`Hist.between`), when it does not.
* The word a crossing then loads: the instant is the load's.

`At`: the instants of a reading, as above. `Env.Agrees`: the world
answers a reading's question as a memory's table does.
`walk_arrives_mounts`: for every world that satisfies `Boot` and
agrees, for each reading of the walk, with the table at the
reading's instants, whenever the walk has ended its `r` and `w` are
`walkP`'s answer in that world. `walk_names` then says it is what
the path names there. `walk_arrives_tab_of_env`: a run of the
program alone (`Reach`: no step of the environment) is such a run
and the table it began with such a world, which is
files/mtab_boot.lean's `walk_arrives_tab` again.

Not here: that files/mtabd.lean's steps are this file's environment
with its `Hist`, and that under the mount lock a crossing's two
words are one table's: files/walk_run.lean, of the two programs in
one run.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

variable {n : Nat}

/-! ## A step of the program, by its instruction -/

theorem st_load {s : Sys n} {k : Fin n} {v : Nat} {x : String} {r : Ref}
    (hi : progL[(s.cpu k).pc]? = some (.load x r)) :
    (step progL s k v).g = s.g ∧ ((step progL s k v).cpu k).pc = (s.cpu k).pc + 1 ∧
    ((step progL s k v).cpu k).l = upd (s.cpu k).l x (s.g r.name (r.eval (s.cpu k))) := by
  rw [step_g hi rfl, step_cpu_self hi rfl]; exact ⟨rfl, rfl, rfl⟩

theorem st_assign {s : Sys n} {k : Fin n} {v : Nat} {x : String} {e : Expr}
    (hi : progL[(s.cpu k).pc]? = some (.assign x e)) :
    (step progL s k v).g = s.g ∧ ((step progL s k v).cpu k).pc = (s.cpu k).pc + 1 ∧
    ((step progL s k v).cpu k).l = upd (s.cpu k).l x (e.eval (s.cpu k)) := by
  rw [step_g hi rfl, step_cpu_self hi rfl]; exact ⟨rfl, rfl, rfl⟩

theorem st_br {s : Sys n} {k : Fin n} {v : Nat} {cd : Cond} {t : Nat}
    (hi : progL[(s.cpu k).pc]? = some (.br cd t)) :
    (step progL s k v).g = s.g ∧
    ((step progL s k v).cpu k).pc = (if cd.eval (s.cpu k) then (s.cpu k).pc + 1 else t) ∧
    ((step progL s k v).cpu k).l = (s.cpu k).l := by
  rw [step_g hi rfl, step_cpu_self hi rfl]; exact ⟨rfl, rfl, rfl⟩

theorem st_jmp {s : Sys n} {k : Fin n} {v : Nat} {t : Nat}
    (hi : progL[(s.cpu k).pc]? = some (.jmp t)) :
    (step progL s k v).g = s.g ∧ ((step progL s k v).cpu k).pc = t ∧
    ((step progL s k v).cpu k).l = (s.cpu k).l := by
  rw [step_g hi rfl, step_cpu_self hi rfl]; exact ⟨rfl, rfl, rfl⟩

/-! ## The run -/

/-- What nobody writes is as the run began. -/
theorem run_ro {S : Nat → Sys n} (hr : IsRunE S) {w : String} (hw : w ∈ F.ro) (h1 : w ≠ "mcov")
    (h2 : w ≠ "mroot") : ∀ t, (S t).g w = (S 0).g w
  | 0 => rfl
  | t + 1 => by
    rw [← run_ro hr hw h1 h2 t]
    rcases hr t with ⟨i, v, e⟩ | he
    · rw [e]; funext j; exact step_ro calm (S t) i v hw j
    · exact he.2 w (by simp [hw]) h1 h2

/-- A CPU is as it was, or the step was its own. -/
theorem run_cpu {S : Nat → Sys n} (hr : IsRunE S) (k : Fin n) (t : Nat) :
    (S (t + 1)).cpu k = (S t).cpu k ∨ ∃ v, S (t + 1) = step progL (S t) k v := by
  rcases hr t with ⟨i, v, e⟩ | he
  · by_cases h : i = k
    · subst h; exact .inr ⟨v, e⟩
    · left; rw [e]; exact step_cpu_ne (Ne.symm h)
  · left; rw [he.1]

/-- An instruction at `p`, outside a reader, does not land inside it
past its first instruction. -/
def entI (a len p : Nat) : Instr → Bool
  | .br _ t => !decide (a < t ∧ t < a + len) && !decide (a < p + 1 ∧ p + 1 < a + len)
  | .jmp t => !decide (a < t ∧ t < a + len)
  | _ => !decide (a < p + 1 ∧ p + 1 < a + len)

def entOK (a len : Nat) : Bool :=
  (List.range 492).all (fun p => decide (a ≤ p ∧ p < a + len) || ((progL[p]?).map (entI a len p)).getD true)

theorem ent215 : entOK 215 7 = true := by decide
theorem ent253 : entOK 253 7 = true := by decide
theorem ent315 : entOK 315 11 = true := by decide

/-- A reader is entered at its first instruction. -/
theorem ent_step {a len : Nat} (h : entOK a len = true) {s : Sys n} {k : Fin n} (v : Nat)
    (hout : ¬ (a ≤ (s.cpu k).pc ∧ (s.cpu k).pc < a + len))
    (hin : a ≤ ((step progL s k v).cpu k).pc ∧ ((step progL s k v).cpu k).pc < a + len) :
    ((step progL s k v).cpu k).pc = a := by
  cases hi : progL[(s.cpu k).pc]? with
  | none => rw [step_none hi] at hin; exact absurd hin hout
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hi)
    have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
    have hlen : progL.length = 492 := by decide
    have hlt : (s.cpu k).pc < 492 := by
      rcases Nat.lt_or_ge (s.cpu k).pc 492 with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by rw [hlen]; exact h')] at hi; cases hi
    have hk := List.all_eq_true.1 h _ (List.mem_range.2 hlt)
    simp only [hi, Option.map_some, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq] at hk
    have hk' : entI a len (s.cpu k).pc ins = true := hk.resolve_left hout
    rw [step_cpu_self hi hpl] at hin ⊢
    cases ins <;> simp only [entI, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk' <;>
      simp only [execInstr] at hin ⊢ <;> try omega
    case br cd t =>
      by_cases hc : cd.eval (s.cpu k) = true <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at hin ⊢ <;> omega
    all_goals simp [Instr.plain] at hpl

/-- CPU `k` is in the reader at `a` from `tc` to `t`. -/
def Ins (S : Nat → Sys n) (k : Fin n) (a len tc t : Nat) : Prop :=
  ∀ u, tc ≤ u → u ≤ t → a ≤ ((S u).cpu k).pc ∧ ((S u).cpu k).pc < a + len

theorem Ins.next {S : Nat → Sys n} {k : Fin n} {a len tc t : Nat} (h : Ins S k a len tc t)
    (h' : a ≤ ((S (t + 1)).cpu k).pc ∧ ((S (t + 1)).cpu k).pc < a + len) : Ins S k a len tc (t + 1) :=
  fun u h1 h2 => by
    rcases Nat.lt_or_ge u (t + 1) with hu | hu
    · exact h u h1 (by omega)
    · have e : u = t + 1 := by omega
      rw [e]; exact h'

theorem Ins.from {S : Nat → Sys n} {k : Fin n} {a len tc t τ : Nat} (h : Ins S k a len tc t)
    (hτ : tc ≤ τ) : Ins S k a len τ t :=
  fun u h1 h2 => h u (by omega) h2

/-! ## `mount_rooted_at` -/

/-- Where the reader at `a` is, at `t`, entered at `tc`. -/
structure RP (S : Nat → Sys n) (a tc t : Nat) (c : Cpu) : Prop where
  p1 : c.pc = a + 1 → c.l "m" = (S 0).g "vmnt" (c.l "dir")
  p2 : c.pc = a + 2 → c.l "m" = (S 0).g "vmnt" (c.l "dir") ∧ c.l "m" ≠ 0
  p3 : c.pc = a + 3 → c.l "m" = (S 0).g "vmnt" (c.l "dir") ∧ c.l "m" ≠ 0 ∧
    ∃ τ, tc ≤ τ ∧ τ ≤ t ∧ c.l "x" = (S τ).g "mroot" (c.l "m")
  p4 : c.pc = a + 4 → ∃ τ, tc ≤ τ ∧ τ ≤ t ∧ raOf (S τ).g (c.l "dir") = 0
  p5 : c.pc = a + 5 → c.l "m" = 0 ∧ ∃ τ, tc ≤ τ ∧ τ ≤ t ∧ raOf (S τ).g (c.l "dir") = 0
  p6 : c.pc = a + 6 → ∃ τ, tc ≤ τ ∧ τ ≤ t ∧ c.l "m" = raOf (S τ).g (c.l "dir")

theorem RP.mono {S : Nat → Sys n} {a tc t : Nat} {c : Cpu} (h : RP S a tc t c) : RP S a tc (t + 1) c :=
  ⟨h.p1, h.p2,
    fun e => let ⟨h1, h2, τ, h3, h4, h5⟩ := h.p3 e; ⟨h1, h2, τ, h3, by omega, h5⟩,
    fun e => let ⟨τ, h3, h4, h5⟩ := h.p4 e; ⟨τ, h3, by omega, h5⟩,
    fun e => let ⟨h1, τ, h3, h4, h5⟩ := h.p5 e; ⟨h1, τ, h3, by omega, h5⟩,
    fun e => let ⟨τ, h3, h4, h5⟩ := h.p6 e; ⟨τ, h3, by omega, h5⟩⟩

/-- The reader's seven instructions, at `a`. -/
structure RI (a : Nat) : Prop where
  i0 : progL[a]? = some (.load "m" (Ref.at "vmnt" (.var "dir")))
  i1 : progL[a + 1]? = some (.br (.ne (.var "m") (.sym "NULL" 0)) (a + 7))
  i2 : progL[a + 2]? = some (.load "x" (Ref.at "mroot" (.var "m")))
  i3 : progL[a + 3]? = some (.br (.ne (.var "x") (.var "dir")) (a + 6))
  i4 : progL[a + 4]? = some (.assign "m" (.sym "NULL" 0))
  i5 : progL[a + 5]? = some (.jmp (a + 6))
  i6 : progL[a + 6]? = some (.jmp (a + 7))

theorem ri215 : RI 215 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem ri253 : RI 253 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A step of the CPU inside the reader: inside still, or returned
with `raOf` of memory at an instant of the call. -/
theorem rooted_step {S : Nat → Sys n} (hr : IsRunE S) {k : Fin n} {a : Nat} (hi : RI a) {tc t : Nat}
    (htc : tc ≤ t) (hlo : a ≤ ((S t).cpu k).pc) (hhi : ((S t).cpu k).pc < a + 7)
    (h : RP S a tc t ((S t).cpu k)) {v : Nat} (e : S (t + 1) = step progL (S t) k v) :
    (a ≤ ((S (t + 1)).cpu k).pc ∧ ((S (t + 1)).cpu k).pc < a + 7 ∧ RP S a tc (t + 1) ((S (t + 1)).cpu k)) ∨
    (((S (t + 1)).cpu k).pc = a + 7 ∧
      ∃ τ, tc ≤ τ ∧ τ ≤ t ∧ ((S (t + 1)).cpu k).l "m" = raOf (S τ).g (((S (t + 1)).cpu k).l "dir")) := by
  have hvm : ∀ τ, (S τ).g "vmnt" = (S 0).g "vmnt" := run_ro hr (by simp [F]) (by decide) (by decide)
  have hq : ((S t).cpu k).pc = a ∨ ((S t).cpu k).pc = a + 1 ∨ ((S t).cpu k).pc = a + 2 ∨
      ((S t).cpu k).pc = a + 3 ∨ ((S t).cpu k).pc = a + 4 ∨ ((S t).cpu k).pc = a + 5 ∨
      ((S t).cpu k).pc = a + 6 := by omega
  rw [e]
  rcases hq with hp | hp | hp | hp | hp | hp | hp
  · obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact hi.i0)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']; simp [Expr.eval, hvm t]
  · obtain ⟨_, hpc', hl'⟩ := st_br (v := v) (by rw [hp]; exact hi.i1)
    have h1 := h.p1 hp
    by_cases hm : ((S t).cpu k).l "m" = 0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = a + 7 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm]
      refine .inr ⟨hpc2, t, htc, Nat.le_refl _, ?_⟩
      rw [hl', hm]
      simp [raOf, hvm t, ← h1, hm]
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = a + 2 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm, hp]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']; exact ⟨h1, hm⟩
  · obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact hi.i2)
    obtain ⟨h1, h2⟩ := h.p2 hp
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    exact ⟨by simpa [upd_apply, Expr.eval] using h1, by simpa [upd_apply, Expr.eval] using h2, t, htc, by omega,
      by simp [Expr.eval]⟩
  · obtain ⟨_, hpc', hl'⟩ := st_br (v := v) (by rw [hp]; exact hi.i3)
    obtain ⟨h1, h2, τ, h3, h4, h5⟩ := h.p3 hp
    by_cases hx : ((S t).cpu k).l "x" = ((S t).cpu k).l "dir"
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = a + 6 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hx]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']
      refine ⟨τ, h3, by omega, ?_⟩
      have h2' : (S 0).g "vmnt" (((S t).cpu k).l "dir") ≠ 0 := by rw [← h1]; exact h2
      have h5' : (S τ).g "mroot" ((S 0).g "vmnt" (((S t).cpu k).l "dir")) = ((S t).cpu k).l "dir" := by
        rw [← h1, ← h5]; exact hx
      simp [raOf, hvm τ, h2', h5', h1]
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = a + 4 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hx, hp]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']
      refine ⟨τ, h3, by omega, ?_⟩
      have h5' : (S τ).g "mroot" ((S 0).g "vmnt" (((S t).cpu k).l "dir")) ≠ ((S t).cpu k).l "dir" := by
        rw [← h1, ← h5]; exact hx
      simp [raOf, hvm τ, h5']
  · obtain ⟨_, hpc', hl'⟩ := st_assign (v := v) (by rw [hp]; exact hi.i4)
    obtain ⟨τ, h3, h4, h5⟩ := h.p4 hp
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    exact ⟨by simp [Expr.eval], τ, h3, by omega, by simpa [upd_apply] using h5⟩
  · obtain ⟨_, hpc', hl'⟩ := st_jmp (v := v) (by rw [hp]; exact hi.i5)
    obtain ⟨h1, τ, h3, h4, h5⟩ := h.p5 hp
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    exact ⟨τ, h3, by omega, by rw [h1, h5]⟩
  · obtain ⟨_, hpc', hl'⟩ := st_jmp (v := v) (by rw [hp]; exact hi.i6)
    obtain ⟨τ, h3, h4, h5⟩ := h.p6 hp
    refine .inr ⟨hpc', τ, h3, h4, ?_⟩
    rw [hl']; exact h5

/-- At every instant the CPU is in the reader, it has been since an
instant `tc`, and is where `RP` says. -/
theorem rooted_inv {S : Nat → Sys n} (hr : IsRunE S) {k : Fin n} (h0 : ((S 0).cpu k).pc = 0) {a : Nat}
    (ha : 0 < a) (hent : entOK a 7 = true) (hi : RI a) :
    ∀ t, a ≤ ((S t).cpu k).pc → ((S t).cpu k).pc < a + 7 →
      ∃ tc, tc ≤ t ∧ Ins S k a 7 tc t ∧ RP S a tc t ((S t).cpu k)
  | 0, hlo, _ => by omega
  | t + 1, hlo, hhi => by
    rcases run_cpu hr k t with hc | ⟨v, e⟩
    · rw [hc] at hlo hhi
      obtain ⟨tc, h1, h2, h3⟩ := rooted_inv hr h0 ha hent hi t hlo hhi
      exact ⟨tc, by omega, h2.next (by rw [hc]; exact ⟨hlo, hhi⟩), by rw [hc]; exact h3.mono⟩
    · by_cases hin : a ≤ ((S t).cpu k).pc ∧ ((S t).cpu k).pc < a + 7
      · obtain ⟨tc, h1, h2, h3⟩ := rooted_inv hr h0 ha hent hi t hin.1 hin.2
        rcases rooted_step hr hi h1 hin.1 hin.2 h3 e with ⟨_, _, h4⟩ | ⟨h4, _⟩
        · exact ⟨tc, by omega, h2.next ⟨hlo, hhi⟩, h4⟩
        · omega
      · have hpa : ((S (t + 1)).cpu k).pc = a := by
          rw [e] at hlo hhi ⊢; exact ent_step hent v hin ⟨hlo, hhi⟩
        refine ⟨t + 1, Nat.le_refl _, fun u h1 h2 => ?_, ?_⟩
        · have eu : u = t + 1 := by omega
          rw [eu]; exact ⟨hlo, hhi⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> omega

/-- `mount_rooted_at`'s answer is the table's at one instant of the
call: at the step that returns, `m` is `raOf` of memory at an instant
`τ` since which the CPU has been in the reader. -/
theorem rooted_inst {S : Nat → Sys n} (hr : IsRunE S) {k : Fin n} (h0 : ((S 0).cpu k).pc = 0) {a : Nat}
    (ha : 0 < a) (hent : entOK a 7 = true) (hi : RI a) {t : Nat}
    (hlo : a ≤ ((S t).cpu k).pc) (hhi : ((S t).cpu k).pc < a + 7)
    (hret : ((S (t + 1)).cpu k).pc = a + 7) :
    ∃ τ, τ ≤ t ∧ Ins S k a 7 τ t ∧
      ((S (t + 1)).cpu k).l "m" = raOf (S τ).g (((S (t + 1)).cpu k).l "dir") := by
  obtain ⟨tc, h1, h2, h3⟩ := rooted_inv hr h0 ha hent hi t hlo hhi
  rcases run_cpu hr k t with hc | ⟨v, e⟩
  · rw [hc] at hret; omega
  · rcases rooted_step hr hi h1 hlo hhi h3 e with ⟨_, h4, _⟩ | ⟨_, τ, h5, h6, h7⟩
    · omega
    · exact ⟨τ, h6, h2.from h5, h7⟩

/-! ## `mount_covering` -/

theorem cvFind_none {g : Store} {v : Nat} : ∀ {L : List Nat}, (∀ x, x ∈ L → g "mcov" x ≠ v) → cvFind g L v = 0
  | [], _ => rfl
  | x :: L, h => by
    have hx : g "mcov" x ≠ v := h x (List.mem_cons_self ..)
    simp only [cvFind, hx, ite_false]
    exact cvFind_none (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem cvFind_one {g : Store} {v m : Nat} (hc : g "mcov" m = v) (hu : ∀ x, g "mcov" x = v → x = m) :
    ∀ {L : List Nat}, m ∈ L → cvFind g L v = m
  | [], hm => by cases hm
  | x :: L, hm => by
    by_cases hx : g "mcov" x = v
    · simp only [cvFind, hx, ite_true]; exact hu x hx
    · simp only [cvFind, hx, ite_false]
      rcases List.mem_cons.1 hm with e | e
      · exact absurd (e ▸ hc) hx
      · exact cvFind_one hc hu e

theorem chain_nil {g : Store} : ∀ {L : List Nat}, Chain g 0 L → L = []
  | [], _ => rfl
  | _ :: _, hc => absurd hc.1.symm hc.2.1

theorem chain_cons {g : Store} {m : Nat} (hm : m ≠ 0) :
    ∀ {L : List Nat}, Chain g m L → ∃ L', L = m :: L' ∧ Chain g (g "mnext" m) L'
  | [], hc => absurd hc hm
  | x :: L, hc => by
    obtain ⟨h1, _, h3⟩ := hc
    subst h1
    exact ⟨L, rfl, h3⟩

/-- What the scan knows of the records `pre`, read up to `τ` and none
covering `v` when read: at an instant since `tc` nothing covered `v`,
or what covers `v` at `τ` is none of them. -/
def Key (S : Nat → Sys n) (v tc τ : Nat) (pre : List Nat) : Prop :=
  (∃ t', tc ≤ t' ∧ t' ≤ τ ∧ ∀ m, (S t').g "mcov" m ≠ v) ∨ (∃ c0, (S τ).g "mcov" c0 = v ∧ c0 ∉ pre)

theorem key_nil (S : Nat → Sys n) (v : Nat) {tc τ : Nat} (h : tc ≤ τ) : Key S v tc τ [] := by
  by_cases hc : ∃ c0, (S τ).g "mcov" c0 = v
  · obtain ⟨c0, h0⟩ := hc
    exact .inr ⟨c0, h0, by simp⟩
  · exact .inl ⟨τ, h, Nat.le_refl _, fun m hm => hc ⟨m, hm⟩⟩

theorem key_snoc {S : Nat → Sys n} (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m)) {v : Nat} (hv : v ≠ 0)
    {tc τ τ' : Nat} (hle : τ ≤ τ') {pre : List Nat} {x : Nat} (hk : Key S v tc τ pre)
    (hx : (S τ').g "mcov" x ≠ v) (htc : tc ≤ τ) : Key S v tc τ' (pre ++ [x]) := by
  rcases hk with ⟨t', h1, h2, h3⟩ | ⟨c0, h1, h2⟩
  · exact .inl ⟨t', h1, by omega, h3⟩
  · have hb : (∃ t, τ ≤ t ∧ t ≤ τ + (τ' - τ) ∧ ∀ m, (S t).g "mcov" m ≠ v) ∨
        (S (τ + (τ' - τ))).g "mcov" c0 = v := hH.between hv (τ' - τ) τ h1
    rw [show τ + (τ' - τ) = τ' by omega] at hb
    rcases hb with ⟨t', a1, a2, a3⟩ | hb
    · exact .inl ⟨t', by omega, a2, a3⟩
    · refine .inr ⟨c0, hb, ?_⟩
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨h2, fun e => hx (e ▸ hb)⟩

/-- In the scan with no word in hand: the records `pre` read, the
list from `m` still to read. -/
def NoC (S : Nat → Sys n) (tab : List Nat) (tc t m v : Nat) : Prop :=
  ∃ pre rest τ, tab = pre ++ rest ∧ Chain (S 0).g m rest ∧ tc ≤ τ ∧ τ ≤ t ∧ Key S v tc τ pre

/-- And with `m`'s word in hand, read at an instant since. -/
def WithC (S : Nat → Sys n) (tab : List Nat) (tc t m v c : Nat) : Prop :=
  ∃ pre rest τ, tab = pre ++ rest ∧ Chain (S 0).g m rest ∧ tc ≤ τ ∧ τ ≤ t ∧ Key S v tc τ pre ∧
    (m ≠ 0 → ∃ τ', τ ≤ τ' ∧ τ' ≤ t ∧ c = (S τ').g "mcov" m)

/-- And with `m` read and not covering `v`. -/
def Past (S : Nat → Sys n) (tab : List Nat) (tc t m v : Nat) : Prop :=
  ∃ pre rest τ, tab = pre ++ rest ∧ Chain (S 0).g m rest ∧ m ≠ 0 ∧ tc ≤ τ ∧ τ ≤ t ∧ Key S v tc τ (pre ++ [m])

theorem NoC.mono {S : Nat → Sys n} {tab : List Nat} {tc t m v : Nat} (h : NoC S tab tc t m v) :
    NoC S tab tc (t + 1) m v :=
  let ⟨pre, rest, τ, h1, h2, h3, h4, h5⟩ := h; ⟨pre, rest, τ, h1, h2, h3, by omega, h5⟩

theorem WithC.mono {S : Nat → Sys n} {tab : List Nat} {tc t m v c : Nat} (h : WithC S tab tc t m v c) :
    WithC S tab tc (t + 1) m v c :=
  let ⟨pre, rest, τ, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨pre, rest, τ, h1, h2, h3, by omega, h5, fun hm => let ⟨τ', a1, a2, a3⟩ := h6 hm; ⟨τ', a1, by omega, a3⟩⟩

theorem Past.mono {S : Nat → Sys n} {tab : List Nat} {tc t m v : Nat} (h : Past S tab tc t m v) :
    Past S tab tc (t + 1) m v :=
  let ⟨pre, rest, τ, h1, h2, h3, h4, h5, h6⟩ := h; ⟨pre, rest, τ, h1, h2, h3, h4, by omega, h6⟩

theorem NoC.withC0 {S : Nat → Sys n} {tab : List Nat} {tc t v c : Nat} (h : NoC S tab tc t 0 v) :
    WithC S tab tc t 0 v c :=
  let ⟨pre, rest, τ, h1, h2, h3, h4, h5⟩ := h; ⟨pre, rest, τ, h1, h2, h3, h4, h5, fun hm => absurd rfl hm⟩

/-- Where the reader is, at `t`, entered at `tc`. -/
structure CP (S : Nat → Sys n) (tab : List Nat) (tc t : Nat) (c : Cpu) : Prop where
  p317 : c.pc = 317 → NoC S tab tc t (c.l "m") (c.l "v")
  p318 : c.pc = 318 → NoC S tab tc t (c.l "m") (c.l "v") ∧ c.l "m" ≠ 0
  p319 : c.pc = 319 → WithC S tab tc t (c.l "m") (c.l "v") (c.l "c")
  p320 : c.pc = 320 → WithC S tab tc t (c.l "m") (c.l "v") (c.l "c")
  p321 : c.pc = 321 → Past S tab tc t (c.l "m") (c.l "v")
  p322 : c.pc = 322 → NoC S tab tc t (c.l "m") (c.l "v")
  p323 : c.pc = 323 → NoC S tab tc t (c.l "m") (c.l "v") ∧ c.l "m" ≠ 0
  p324 : c.pc = 324 → WithC S tab tc t (c.l "m") (c.l "v") (c.l "c")
  p325 : c.pc = 325 → WithC S tab tc t (c.l "m") (c.l "v") (c.l "c")

theorem CP.mono {S : Nat → Sys n} {tab : List Nat} {tc t : Nat} {c : Cpu} (h : CP S tab tc t c) :
    CP S tab tc (t + 1) c :=
  ⟨fun e => (h.p317 e).mono, fun e => ⟨(h.p318 e).1.mono, (h.p318 e).2⟩, fun e => (h.p319 e).mono,
    fun e => (h.p320 e).mono, fun e => (h.p321 e).mono, fun e => (h.p322 e).mono,
    fun e => ⟨(h.p323 e).1.mono, (h.p323 e).2⟩, fun e => (h.p324 e).mono, fun e => (h.p325 e).mono⟩

theorem c315 : progL[315]? = some (.assign "c" (.sym "NULL" 0)) := by decide
theorem c316 : progL[316]? = some (.load "m" (Ref.scalar "mounts")) := by decide
theorem c317 : progL[317]? = some (.br (.ne (.var "m") (.sym "NULL" 0)) 320) := by decide
theorem c318 : progL[318]? = some (.load "c" (Ref.at "mcov" (.var "m"))) := by decide
theorem c319 : progL[319]? = some (.jmp 320) := by decide
theorem c320 : progL[320]? =
    some (.br (.and (.ne (.var "m") (.sym "NULL" 0)) (.ne (.var "c") (.var "v"))) 326) := by decide
theorem c321 : progL[321]? = some (.load "m" (Ref.at "mnext" (.var "m"))) := by decide
theorem c322 : progL[322]? = some (.br (.ne (.var "m") (.sym "NULL" 0)) 325) := by decide
theorem c323 : progL[323]? = some (.load "c" (Ref.at "mcov" (.var "m"))) := by decide
theorem c324 : progL[324]? = some (.jmp 325) := by decide
theorem c325 : progL[325]? = some (.jmp 320) := by decide

/-- A step of the CPU inside the reader: inside still, or returned
with `cvFind` of memory at an instant of the call. -/
theorem covering_step {S : Nat → Sys n} (hr : IsRunE S) (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    {tab : List Nat} (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab) {k : Fin n} {tc t : Nat}
    (htc : tc ≤ t) (hlo : 315 ≤ ((S t).cpu k).pc) (hhi : ((S t).cpu k).pc < 326)
    (hv : ((S t).cpu k).l "v" ≠ 0)
    (h : CP S tab tc t ((S t).cpu k)) {v : Nat} (e : S (t + 1) = step progL (S t) k v) :
    (315 ≤ ((S (t + 1)).cpu k).pc ∧ ((S (t + 1)).cpu k).pc < 326 ∧
      CP S tab tc (t + 1) ((S (t + 1)).cpu k)) ∨
    (((S (t + 1)).cpu k).pc = 326 ∧
      ∃ τ, tc ≤ τ ∧ τ ≤ t ∧
        ((S (t + 1)).cpu k).l "m" = cvFind (S τ).g tab (((S (t + 1)).cpu k).l "v")) := by
  have hmn : ∀ τ, (S τ).g "mnext" = (S 0).g "mnext" := run_ro hr (by simp [F]) (by decide) (by decide)
  have hmo : ∀ τ, (S τ).g "mounts" = (S 0).g "mounts" := run_ro hr (by simp [F]) (by decide) (by decide)
  have hq : ((S t).cpu k).pc = 315 ∨ ((S t).cpu k).pc = 316 ∨ ((S t).cpu k).pc = 317 ∨
      ((S t).cpu k).pc = 318 ∨ ((S t).cpu k).pc = 319 ∨ ((S t).cpu k).pc = 320 ∨
      ((S t).cpu k).pc = 321 ∨ ((S t).cpu k).pc = 322 ∨ ((S t).cpu k).pc = 323 ∨
      ((S t).cpu k).pc = 324 ∨ ((S t).cpu k).pc = 325 := by omega
  rw [e]
  rcases hq with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- 315: c = NULL
    obtain ⟨_, hpc', hl'⟩ := st_assign (v := v) (by rw [hp]; exact c315)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> omega
  · -- 316: m = mounts
    obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact c316)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    refine ⟨[], tab, t, rfl, ?_, htc, by omega, key_nil S _ htc⟩
    simpa [upd_apply, Expr.eval, hmo t] using hch
  · -- 317: if (m != NULL)
    obtain ⟨_, hpc', hl'⟩ := st_br (v := v) (by rw [hp]; exact c317)
    have h1 := h.p317 hp
    by_cases hm : ((S t).cpu k).l "m" = 0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = 320 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']
      rw [hm] at h1 ⊢
      exact h1.mono.withC0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = 318 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm, hp]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']; exact ⟨h1.mono, hm⟩
  · -- 318: c = m->covered
    obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact c318)
    obtain ⟨⟨pre, rest, τ, a1, a2, a3, a4, a5⟩, _⟩ := h.p318 hp
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    refine ⟨pre, rest, τ, a1, by simpa [upd_apply, Expr.eval] using a2, a3, by omega, by simpa [upd_apply, Expr.eval] using a5,
      fun _ => ⟨t, a4, by omega, by simp [Expr.eval]⟩⟩
  · -- 319
    obtain ⟨_, hpc', hl'⟩ := st_jmp (v := v) (by rw [hp]; exact c319)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']; exact (h.p319 hp).mono
  · -- 320: while (m != NULL && c != v)
    obtain ⟨_, hpc', hl'⟩ := st_br (v := v) (by rw [hp]; exact c320)
    obtain ⟨pre, rest, τ, a1, a2, a3, a4, a5, a6⟩ := h.p320 hp
    by_cases hm : ((S t).cpu k).l "m" = 0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = 326 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm]
      rw [hm] at a2
      have hrest := chain_nil a2
      rw [hrest, List.append_nil] at a1
      rcases a5 with ⟨t', b1, b2, b3⟩ | ⟨c0, b1, b2⟩
      · refine .inr ⟨hpc2, t', b1, by omega, ?_⟩
        rw [hl', hm]; exact (cvFind_none (fun x _ => b3 x)).symm
      · refine .inr ⟨hpc2, τ, a3, a4, ?_⟩
        rw [hl', hm]
        refine (cvFind_none (fun x hx hxv => b2 ?_)).symm
        have : x = c0 := hH.uq τ x c0 (by show (S τ).g "mcov" x = (S τ).g "mcov" c0; rw [hxv, b1])
          (by show (S τ).g "mcov" x ≠ 0; rw [hxv]; exact hv)
        rw [← this, ← a1]; exact hx
    · obtain ⟨τ', d1, d2, d3⟩ := a6 hm
      by_cases hcv : ((S t).cpu k).l "c" = ((S t).cpu k).l "v"
      · have hpc2 : ((step progL (S t) k v).cpu k).pc = 326 := by
          rw [hpc']; simp [Cond.eval, Expr.eval, hcv]
        refine .inr ⟨hpc2, τ', by omega, d2, ?_⟩
        rw [hl']
        have hc : (S τ').g "mcov" (((S t).cpu k).l "m") = ((S t).cpu k).l "v" := by rw [← d3]; exact hcv
        obtain ⟨rest', r1, _⟩ := chain_cons hm a2
        refine (cvFind_one hc (fun x hx => ?_) (by rw [a1, r1]; simp)).symm
        exact hH.uq τ' x _ (by show (S τ').g "mcov" x = (S τ').g "mcov" _; rw [hx, hc])
          (by show (S τ').g "mcov" x ≠ 0; rw [hx]; exact hv)
      · have hpc2 : ((step progL (S t) k v).cpu k).pc = 321 := by
          rw [hpc']; simp [Cond.eval, Expr.eval, hm, hcv, hp]
        refine .inl ⟨by omega, by omega, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
        rw [hl']
        exact ⟨pre, rest, τ', a1, a2, hm, by omega, by omega,
          key_snoc hH hv d1 a5 (by rw [← d3]; exact hcv) a3⟩
  · -- 321: m = m->next
    obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact c321)
    obtain ⟨pre, rest, τ, a1, a2, a3, a4, a5, a6⟩ := h.p321 hp
    obtain ⟨rest', r1, r2⟩ := chain_cons a3 a2
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    refine ⟨pre ++ [((S t).cpu k).l "m"], rest', τ, by rw [a1, r1]; simp, ?_, a4, by omega,
      by simpa [upd_apply, Expr.eval] using a6⟩
    simpa [upd_apply, Expr.eval, hmn t] using r2
  · -- 322: if (m != NULL)
    obtain ⟨_, hpc', hl'⟩ := st_br (v := v) (by rw [hp]; exact c322)
    have h1 := h.p322 hp
    by_cases hm : ((S t).cpu k).l "m" = 0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = 325 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']
      rw [hm] at h1 ⊢
      exact h1.mono.withC0
    · have hpc2 : ((step progL (S t) k v).cpu k).pc = 323 := by
        rw [hpc']; simp [Cond.eval, Expr.eval, hm, hp]
      refine .inl ⟨by omega, by omega, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
      rw [hl']; exact ⟨h1.mono, hm⟩
  · -- 323: c = m->covered
    obtain ⟨_, hpc', hl'⟩ := st_load (v := v) (by rw [hp]; exact c323)
    obtain ⟨⟨pre, rest, τ, a1, a2, a3, a4, a5⟩, _⟩ := h.p323 hp
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']
    refine ⟨pre, rest, τ, a1, by simpa [upd_apply, Expr.eval] using a2, a3, by omega, by simpa [upd_apply, Expr.eval] using a5,
      fun _ => ⟨t, a4, by omega, by simp [Expr.eval]⟩⟩
  · -- 324
    obtain ⟨_, hpc', hl'⟩ := st_jmp (v := v) (by rw [hp]; exact c324)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']; exact (h.p324 hp).mono
  · -- 325
    obtain ⟨_, hpc', hl'⟩ := st_jmp (v := v) (by rw [hp]; exact c325)
    refine .inl ⟨by omega, by omega, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> first | omega | skip
    rw [hl']; exact (h.p325 hp).mono

/-- At every instant up to `T` at which the CPU is in the reader, it
has been since an instant `tc`, and is where `CP` says. -/
theorem covering_inv {S : Nat → Sys n} (hr : IsRunE S) (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    {tab : List Nat} (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab) {k : Fin n}
    (h0 : ((S 0).cpu k).pc = 0) {T : Nat}
    (hv : ∀ u, u ≤ T → 315 ≤ ((S u).cpu k).pc → ((S u).cpu k).pc < 326 → ((S u).cpu k).l "v" ≠ 0) :
    ∀ t, t ≤ T → 315 ≤ ((S t).cpu k).pc → ((S t).cpu k).pc < 326 →
      ∃ tc, tc ≤ t ∧ Ins S k 315 11 tc t ∧ CP S tab tc t ((S t).cpu k)
  | 0, _, hlo, _ => by omega
  | t + 1, hT, hlo, hhi => by
    rcases run_cpu hr k t with hc | ⟨v, e⟩
    · rw [hc] at hlo hhi
      obtain ⟨tc, h1, h2, h3⟩ := covering_inv hr hH hch h0 hv t (by omega) hlo hhi
      exact ⟨tc, by omega, h2.next (by rw [hc]; exact ⟨hlo, hhi⟩), by rw [hc]; exact h3.mono⟩
    · by_cases hin : 315 ≤ ((S t).cpu k).pc ∧ ((S t).cpu k).pc < 315 + 11
      · obtain ⟨tc, h1, h2, h3⟩ := covering_inv hr hH hch h0 hv t (by omega) hin.1 hin.2
        rcases covering_step hr hH hch h1 hin.1 hin.2 (hv t (by omega) hin.1 hin.2) h3 e with
          ⟨_, _, h4⟩ | ⟨h4, _⟩
        · exact ⟨tc, by omega, h2.next ⟨hlo, hhi⟩, h4⟩
        · omega
      · have hpa : ((S (t + 1)).cpu k).pc = 315 := by
          rw [e] at hlo hhi ⊢; exact ent_step ent315 v hin ⟨hlo, hhi⟩
        refine ⟨t + 1, Nat.le_refl _, fun u h1 h2 => ?_, ?_⟩
        · have eu : u = t + 1 := by omega
          rw [eu]; exact ⟨hlo, hhi⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq' <;> omega

/-- `mount_covering`'s answer is the table's at one instant of the
call: at the step that returns, `m` is `cvOf` of memory at an instant
`τ` since which the CPU has been in the reader. -/
theorem covering_inst {S : Nat → Sys n} (hr : IsRunE S) (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    {tab : List Nat} (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab) {k : Fin n}
    (h0 : ((S 0).cpu k).pc = 0) {t : Nat}
    (hv : ∀ u, u ≤ t → 315 ≤ ((S u).cpu k).pc → ((S u).cpu k).pc < 326 → ((S u).cpu k).l "v" ≠ 0)
    (hlo : 315 ≤ ((S t).cpu k).pc) (hhi : ((S t).cpu k).pc < 326)
    (hret : ((S (t + 1)).cpu k).pc = 326) :
    ∃ τ, τ ≤ t ∧ Ins S k 315 11 τ t ∧
      ((S (t + 1)).cpu k).l "m" = cvOf (S τ).g tab (((S (t + 1)).cpu k).l "v") := by
  obtain ⟨tc, h1, h2, h3⟩ := covering_inv hr hH hch h0 hv t (Nat.le_refl _) hlo hhi
  rcases run_cpu hr k t with hc | ⟨v, e⟩
  · rw [hc] at hret; omega
  · rcases covering_step hr hH hch h1 hlo hhi (hv t (Nat.le_refl _) hlo hhi) h3 e with
      ⟨_, h4, _⟩ | ⟨_, τ, h5, h6, h7⟩
    · omega
    · exact ⟨τ, h6, h2.from h5, h7⟩

/-! ## The readings' instants -/

/-- `t'` is an instant of the reading the walk makes at step `t`. For
a reader's NULL: an instant of the reader's call at which the table
answered NULL. For a crossing's second look at `mount_rooted_at`'s
record: the look's own instant. For its look at `mount_covering`'s:
an instant, no later than the look, at which the table's answer is
the look's (the record, if it covers `w` still; NULL at an instant
since the reader's if it does not). For the word a crossing then
loads: the load's. -/
def At (S : Nat → Sys n) (k : Fin n) (tab : List Nat) (t t' : Nat) : Rd → Prop
  | .ra d m => t' ≤ t ∧ (Ins S k 215 7 t' t ∨ (((S t).cpu k).pc = 233 ∧ t' = t)) ∧ m = raOf (S t').g d
  | .cv w m => t' ≤ t ∧ (Ins S k 315 11 t' t ∨ ((S t).cpu k).pc = 337) ∧ m = cvOf (S t').g tab w
  | .cov _ _ => t' = t
  | .root _ _ => t' = t

/-- The world answers a reading's question as memory `g`'s table
does. -/
def Env.Agrees (E : Env) (g : Store) (tab : List Nat) : Rd → Prop
  | .ra d _ => E.ra d = raOf g d
  | .cv w _ => E.cv w = cvOf g tab w
  | .cov m _ => E.g0 "mcov" m = g "mcov" m
  | .root m _ => E.g0 "mroot" m = g "mroot" m

theorem reading_cases {s s' : Sys n} {k : Fin n} {r : Rd} (h : reading s s' k = some r) :
    (r = .ra ((s'.cpu k).l "dir") 0 ∧
      215 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 222 ∧ (s'.cpu k).pc = 222 ∧ (s'.cpu k).l "m" = 0) ∨
    (r = .ra ((s.cpu k).l "dir")
        (if s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "dir" then (s.cpu k).l "m" else 0) ∧
      (s.cpu k).pc = 233) ∨
    (r = .cv ((s'.cpu k).l "w") 0 ∧
      315 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 326 ∧ (s'.cpu k).pc = 326 ∧ (s'.cpu k).l "m" = 0) ∨
    (r = .cv ((s.cpu k).l "w")
        (if s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "w" then (s.cpu k).l "m" else 0) ∧
      (s.cpu k).pc = 337) ∨
    r = .cov ((s.cpu k).l "m") (s.g "mcov" ((s.cpu k).l "m")) ∨
    r = .root ((s.cpu k).l "m") (s.g "mroot" ((s.cpu k).l "m")) := by
  unfold reading at h
  split at h
  · rename_i hc; exact .inl ⟨(Option.some.inj h).symm, hc⟩
  split at h
  · rename_i hc; exact .inr (.inl ⟨(Option.some.inj h).symm, hc.1⟩)
  split at h
  · rename_i hc; exact .inr (.inr (.inl ⟨(Option.some.inj h).symm, hc⟩))
  split at h
  · rename_i hc; exact .inr (.inr (.inr (.inl ⟨(Option.some.inj h).symm, hc.1⟩)))
  split at h
  · exact .inr (.inr (.inr (.inr (.inl (Option.some.inj h).symm))))
  split at h
  · exact .inr (.inr (.inr (.inr (.inr (Option.some.inj h).symm))))
  · cases h

/-! ## Where a record in hand came from

A crossing looks again at the record a reader answered. That its
look answers the reader's question for the table as it is then needs
what the record is: `mount_rooted_at`'s is `dir`'s `mnt`, which
nothing writes; `mount_covering`'s was the table's answer at an
instant of the reader's call. `Pv` carries both from the reader's
return to the look, over the lock's instructions, which assign
neither the record nor the vnode (`flow_ok`, decided of the
program: every way into those pcs). -/

/-- The local an instruction assigns. -/
def lw : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

theorem exec_l (g : Store) (c : Cpu) (v : Nat) (ins : Instr) (y : String) (h : lw ins ≠ some y) :
    (execInstr g c v ins).2.l y = c.l y := by
  cases ins <;> first | rfl | exact upd_ne _ _ _ _ (fun e => h (by subst e; rfl))

/-- Where an instruction at `p` can go. -/
def succs (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

theorem exec_pc (g : Store) (c : Cpu) (v : Nat) (ins : Instr) : (execInstr g c v ins).2.pc ∈ succs c.pc ins := by
  cases ins <;> simp only [execInstr, succs, List.mem_cons, List.not_mem_nil, or_false]
  case br cd t => by_cases h : cd.eval c = true <;> simp [h]

/-- The climb's pcs at which `m` is `mount_rooted_at`'s answer. -/
abbrev inU (p : Nat) : Prop := p = 222 ∨ (223 ≤ p ∧ p ≤ 233) ∨ p = 260 ∨ p = 262
/-- The pcs at which `m` is `mount_covering`'s. -/
abbrev inD (p : Nat) : Prop := 326 ≤ p ∧ p ≤ 337

/-- An instruction at `p` that goes to `q`: into those pcs only from
them, assigning neither local, or from a reader's return, or (the
climb's) from the assignment of NULL. -/
def FlowP (p : Nat) (ins : Instr) (q : Nat) : Prop :=
  (inU q → (inU p ∧ lw ins ≠ some "m" ∧ lw ins ≠ some "dir") ∨ (215 ≤ p ∧ p < 222 ∧ q = 222) ∨
    (253 ≤ p ∧ p < 260 ∧ q = 260) ∨ p = 261) ∧
  (inD q → (inD p ∧ lw ins ≠ some "m" ∧ lw ins ≠ some "w") ∨
    (315 ≤ p ∧ p < 326 ∧ q = 326 ∧ lw ins ≠ some "v" ∧ lw ins ≠ some "w"))

instance (p : Nat) (ins : Instr) (q : Nat) : Decidable (FlowP p ins q) := by unfold FlowP; infer_instance

theorem flow_ok : (List.range 492).all (fun p =>
    ((progL[p]?).map (fun ins => (succs p ins).all (fun q => decide (FlowP p ins q)))).getD true) = true := by
  decide +kernel

theorem i261 : progL[261]? = some (.assign "m" (.sym "NULL" 0)) := by decide

theorem raOf_vmnt {g : Store} {d : Nat} (h : raOf g d ≠ 0) : raOf g d = g "vmnt" d := by
  unfold raOf at h ⊢
  split
  · rfl
  · rename_i hn; simp only [hn, ↓reduceIte, ne_eq, not_true_eq_false] at h

/-- What the walk knows of the record in its hand. -/
structure Pv (S : Nat → Sys n) (tab : List Nat) (t : Nat) (c : Cpu) : Prop where
  up : inU c.pc → c.l "m" ≠ 0 → c.l "m" = (S 0).g "vmnt" (c.l "dir")
  dn : inD c.pc → c.l "w" ≠ 0 ∧ (c.l "m" ≠ 0 → ∃ τ, τ ≤ t ∧ c.l "m" = cvOf (S τ).g tab (c.l "w"))

theorem Pv.mono {S : Nat → Sys n} {tab : List Nat} {t : Nat} {c : Cpu} (h : Pv S tab t c) : Pv S tab (t + 1) c :=
  ⟨h.up, fun hd => ⟨(h.dn hd).1, fun hm => let ⟨τ, h1, h2⟩ := (h.dn hd).2 hm; ⟨τ, by omega, h2⟩⟩⟩

/-- At every instant up to `T`, given that inside `mount_covering`
its argument is what was looked up and not NULL (the walk's
invariant has it). -/
theorem prov {S : Nat → Sys n} (hr : IsRunE S) (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    {tab : List Nat} (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab) {k : Fin n}
    (h0 : ((S 0).cpu k).pc = 0) (T : Nat)
    (hv : ∀ u, u ≤ T → 315 ≤ ((S u).cpu k).pc → ((S u).cpu k).pc < 326 →
      ((S u).cpu k).l "v" ≠ 0 ∧ ((S u).cpu k).l "v" = ((S u).cpu k).l "w") :
    ∀ t, t ≤ T → Pv S tab t ((S t).cpu k)
  | 0, _ => ⟨fun h => by rw [h0] at h; omega, fun h => by rw [h0] at h; omega⟩
  | t + 1, ht => by
    have ih := prov hr hH hch h0 T hv t (by omega)
    have hvm : ∀ τ, (S τ).g "vmnt" = (S 0).g "vmnt" := run_ro hr (by simp [F]) (by decide) (by decide)
    rcases run_cpu hr k t with hc | ⟨v, e⟩
    · rw [hc]; exact ih.mono
    cases hi : progL[((S t).cpu k).pc]? with
    | none => rw [e, step_none hi]; exact ih.mono
    | some ins =>
      have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hi)
      have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
      have hlen : progL.length = 492 := by decide
      have hlt : ((S t).cpu k).pc < 492 := by
        rcases Nat.lt_or_ge ((S t).cpu k).pc 492 with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none (by rw [hlen]; exact h')] at hi; cases hi
      have hf := List.all_eq_true.1 flow_ok _ (List.mem_range.2 hlt)
      simp only [hi, Option.map_some, Option.getD_some] at hf
      have hc : (S (t + 1)).cpu k = (execInstr (S t).g ((S t).cpu k) v ins).2 := by
        rw [e]; exact step_cpu_self hi hpl
      have hF : FlowP ((S t).cpu k).pc ins ((S (t + 1)).cpu k).pc := by
        rw [hc]; exact of_decide_eq_true (List.all_eq_true.1 hf _ (exec_pc _ _ _ _))
      refine ⟨fun hU hm => ?_, fun hD => ?_⟩
      · rcases hF.1 hU with ⟨hp, km, kd⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | hp
        · rw [hc] at hm ⊢
          rw [exec_l _ _ _ _ "m" km] at hm ⊢
          rw [exec_l _ _ _ _ "dir" kd]
          exact ih.up hp hm
        · obtain ⟨τ, _, _, h7⟩ := rooted_inst hr h0 (by decide) ent215 ri215 a1 a2 a3
          rw [h7] at hm ⊢
          rw [raOf_vmnt hm, hvm τ]
        · obtain ⟨τ, _, _, h7⟩ := rooted_inst hr h0 (by decide) ent253 ri253 a1 a2 a3
          rw [h7] at hm ⊢
          rw [raOf_vmnt hm, hvm τ]
        · obtain ⟨_, _, hl'⟩ := st_assign (v := v) (by rw [hp]; exact i261)
          rw [e, hl'] at hm
          exact absurd (by simp [Expr.eval]) hm
      · rcases hF.2 hD with ⟨hp, km, kw⟩ | ⟨a1, a2, a3, kv, kw⟩
        · obtain ⟨w0, hrest⟩ := ih.dn hp
          rw [hc]
          rw [exec_l _ _ _ _ "m" km, exec_l _ _ _ _ "w" kw]
          exact ⟨w0, fun hm => let ⟨τ, h1, h2⟩ := hrest hm; ⟨τ, by omega, h2⟩⟩
        · obtain ⟨v0, vw⟩ := hv t (by omega) a1 a2
          have hv' : ∀ u, u ≤ t → 315 ≤ ((S u).cpu k).pc → ((S u).cpu k).pc < 326 → ((S u).cpu k).l "v" ≠ 0 :=
            fun u hu b1 b2 => (hv u (by omega) b1 b2).1
          obtain ⟨τ, b1, _, b3⟩ := covering_inst hr hH hch h0 hv' a1 a2 a3
          have ev : ((S (t + 1)).cpu k).l "v" = ((S t).cpu k).l "v" := by rw [hc]; exact exec_l _ _ _ _ "v" kv
          have ew : ((S (t + 1)).cpu k).l "w" = ((S t).cpu k).l "w" := by rw [hc]; exact exec_l _ _ _ _ "w" kw
          refine ⟨by rw [ew, ← vw]; exact v0, fun _ => ⟨τ, by omega, ?_⟩⟩
          rw [b3, ev, ew, vw]

/-- Inside `mount_covering` the invariant has the CPU in its window. -/
theorem win315_of_inv {E : Env} {K : Kc} {k : Fin n} {s : Sys n} (h : InvE E K k s)
    (hlo : 315 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 326) : Win E K 315 11 s.g (s.cpu k) := by
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases h.j with (⟨G, hJ⟩ | hin | hin | hin | hin | hin) | hw | hw | hw
  · have hJ' : Jg E K G s.g (s.cpu k) := jg_sub.1 hJ
    have hq : (s.cpu k).pc = 315 ∨ (s.cpu k).pc = 316 ∨ (s.cpu k).pc = 317 ∨ (s.cpu k).pc = 318 ∨
        (s.cpu k).pc = 319 ∨ (s.cpu k).pc = 320 ∨ (s.cpu k).pc = 321 ∨ (s.cpu k).pc = 322 ∨
        (s.cpu k).pc = 323 ∨ (s.cpu k).pc = 324 ∨ (s.cpu k).pc = 325 := by omega
    rcases hq with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact win_enter hJ' hp (by decide)
    all_goals (unfold Jg at hJ'; rw [hp] at hJ')
    · simp only [jp316] at hJ'
    · simp only [jp317] at hJ'
    · simp only [jp318] at hJ'
    · simp only [jp319] at hJ'
    · simp only [jp320] at hJ'
    · simp only [jp321] at hJ'
    · simp only [jp322] at hJ'
    · simp only [jp323] at hJ'
    · simp only [jp324] at hJ'
    · simp only [jp325] at hJ'
  iterate 5
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc
    have hc : ((subS E.g0 s).cpu k).pc = (s.cpu k).pc := rfl
    omega
  · obtain ⟨G, l1', a1, a2, _, _⟩ := hw; omega
  · obtain ⟨G, l1', a1, a2, _, _⟩ := hw; omega
  · exact hw

/-- There the argument is what was looked up, and not NULL. -/
theorem win_v {E : Env} {K : Kc} {g : Store} {c : Cpu} (h : Win E K 315 11 g c) :
    c.l "v" ≠ 0 ∧ c.l "v" = c.l "w" := by
  obtain ⟨G, l1, _, _, hJ, hfr⟩ := h
  simp only [jp315] at hJ
  rw [hfr "v" (by decide) (by decide) (by decide), hfr "w" (by decide) (by decide) (by decide)]
  exact ⟨by rw [hJ.2.2.2]; exact hJ.2.1, hJ.2.2.2⟩

/-- At a crossing's second look the record in hand is not NULL. -/
theorem look_m {E : Env} {K : Kc} {k : Fin n} {s : Sys n} (h : InvE E K k s)
    (hp : (s.cpu k).pc = 233 ∨ (s.cpu k).pc = 337) : (s.cpu k).l "m" ≠ 0 := by
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases h.j with (⟨G, hJ⟩ | hin | hin | hin | hin | hin) | hw | hw | hw
  · have hJ' : Jg E K G s.g (s.cpu k) := jg_sub.1 hJ
    unfold Jg at hJ'
    rcases hp with hp | hp <;> rw [hp] at hJ'
    · simp only [jp233] at hJ'; exact hJ'.1.2.1
    · simp only [jp337] at hJ'; exact hJ'.1.2.1
  iterate 5
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc
    have hc : ((subS E.g0 s).cpu k).pc = (s.cpu k).pc := rfl
    omega
  all_goals
    obtain ⟨G, l1', a1, a2, _, _⟩ := hw; omega

/-! ## The theorem -/

/-- A world that agrees with the table at each reading's instants
sees every reading the walk makes: of either walk (`par`: to the
parent). -/
theorem sees_mounts (par : Bool) (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : par = true ↔ ((S 0).cpu k).l "want_last" = 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r) :
    ∀ u, u < T → ∀ r, reading (S u) (S (u + 1)) k = some r → (envW g0 kids lt ra cv).Sees r := by
  have hsee : ∀ t, t ≤ T → ∀ u, u < t → ∀ r, reading (S u) (S (u + 1)) k = some r →
      (envW g0 kids lt ra cv).Sees r := by
    intro t
    induction t with
    | zero => intro _ u hu; omega
    | succ t ih =>
      intro ht u hu r hrd
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge u t with hlt | hge
      · exact ih' u hlt r hrd
      have eu : u = t := by omega
      subst eu
      have hinv : ∀ u', u' ≤ u → InvE (envW g0 kids lt ra cv) _ k (S u') := fun u' hu' =>
        inv_envZ par kids lt ra cv g0 S k text u' hr hg0 hpc hwl hS hl0 hlt hX htree hB
          (fun x hx => ih' x (by omega))
      have hA := hag u (by omega) r hrd
      have hv : ∀ u', u' ≤ u → 315 ≤ ((S u').cpu k).pc → ((S u').cpu k).pc < 326 →
          ((S u').cpu k).l "v" ≠ 0 ∧ ((S u').cpu k).l "v" = ((S u').cpu k).l "w" := fun u' hu' b1 b2 =>
        win_v (win315_of_inv (hinv u' hu') b1 b2)
      have hP := prov hr hH htab hpc u hv u (Nat.le_refl _)
      rcases reading_cases hrd with ⟨rfl, a1, a2, a3, a4⟩ | ⟨rfl, a1⟩ | ⟨rfl, a1, a2, a3, a4⟩ | ⟨rfl, a1⟩ | rfl | rfl
      · -- `mount_rooted_at` answered NULL
        obtain ⟨τ, b1, b2, b3⟩ := rooted_inst hr hpc (by decide) ent215 ri215 a1 a2 a3
        rw [a4] at b3
        exact (hA τ ⟨b1, .inl b2, b3⟩).trans b3.symm
      · -- the second look in `mount_up`: the table's answer now
        have hm0 := look_m (hinv u (Nat.le_refl _)) (.inl a1)
        have hmv := hP.up (by rw [a1]; decide) hm0
        have hvm : (S u).g "vmnt" = (S 0).g "vmnt" := run_ro hr (by simp [F]) (by decide) (by decide) u
        have b3 : (if (S u).g "mroot" (((S u).cpu k).l "m") = ((S u).cpu k).l "dir" then ((S u).cpu k).l "m" else 0) =
            raOf (S u).g (((S u).cpu k).l "dir") := by
          unfold raOf
          rw [hvm, ← hmv]
          simp [hm0]
        exact (hA u ⟨Nat.le_refl _, .inr ⟨a1, rfl⟩, b3⟩).trans b3.symm
      · -- `mount_covering` answered NULL
        have hv' : ∀ u', u' ≤ u → 315 ≤ ((S u').cpu k).pc → ((S u').cpu k).pc < 326 →
            ((S u').cpu k).l "v" ≠ 0 := fun u' hu' b1 b2 => (hv u' hu' b1 b2).1
        obtain ⟨τ, b1, b2, b3⟩ := covering_inst hr hH htab hpc hv' a1 a2 a3
        -- the argument is what was looked up
        have hvw : ((S (u + 1)).cpu k).l "v" = ((S (u + 1)).cpu k).l "w" := by
          have hwin := win315_of_inv (hinv u (Nat.le_refl _)) a1 a2
          rcases run_cpu hr k u with hc | ⟨v, e⟩
          · rw [hc] at a3; omega
          · rw [e] at a3 ⊢
            rcases (win_self w315 hwin v).2 with hs | ⟨G, l1, _, _, _, hJ, hfr⟩
            · obtain ⟨_, _, _, c2, _, _⟩ := hs; omega
            · simp only [jp315] at hJ
              rw [hfr "v" (by decide) (by decide) (by decide), hfr "w" (by decide) (by decide) (by decide)]
              exact hJ.2.2.2
        rw [hvw, a4] at b3
        exact (hA τ ⟨b1, .inl b2, b3⟩).trans b3.symm
      · -- the second look in `mount_down`: the record covers `w`
        -- still, and is the one record that does; or it does not,
        -- and since the reader's instant nothing has covered `w`
        have hm0 := look_m (hinv u (Nat.le_refl _)) (.inr a1)
        obtain ⟨hw0, hrest⟩ := hP.dn (by rw [a1]; decide)
        obtain ⟨τ, c1, c2⟩ := hrest hm0
        obtain ⟨hin, hcov⟩ := cvFind_mem (S τ).g _ tab c2.symm hm0
        by_cases hnow : (S u).g "mcov" (((S u).cpu k).l "m") = ((S u).cpu k).l "w"
        · have b3 : ((S u).cpu k).l "m" = cvOf (S u).g tab (((S u).cpu k).l "w") :=
            (cvFind_one hnow (fun x hx => hH.uq u x _ (hx.trans hnow.symm) (by
              show (S u).g "mcov" x ≠ 0
              rw [hx]; exact hw0)) hin).symm
          have hA' := hA u ⟨Nat.le_refl _, .inr a1, by simp only [hnow, ↓reduceIte]; exact b3⟩
          simp only [hnow, ↓reduceIte]
          exact hA'.trans b3.symm
        · have hd : τ + (u - τ) = u := by omega
          rcases hH.between hw0 (u - τ) τ hcov with ⟨t', d1, d2, d3⟩ | hstill
          · have b3 : 0 = cvOf (S t').g tab (((S u).cpu k).l "w") :=
              (cvFind_none (fun x _ => d3 x)).symm
            have hA' := hA t' ⟨by omega, .inr a1, by simp only [hnow, ↓reduceIte]; exact b3⟩
            simp only [hnow, ↓reduceIte]
            exact hA'.trans b3.symm
          · rw [hd] at hstill; exact absurd hstill hnow
      · exact hA u rfl
      · exact hA u rfl
  exact hsee T (Nat.le_refl _)

/-- vnode.c's walk beside mounts and unmounts arrives where the path
names in every world that agrees with the table at each of the
walk's readings. For a CPU `k` that starts at the walk's top with a
path whose text is `text`, over a tree whose directories' children
are the lists `kids`, a mount table whose records are the list `tab`
and links whose texts are `lt`, in a run in which the environment
changes the records' words, their `covered` words a `Hist`: for every
world over that tree (`g0`, `ra`, `cv`) that satisfies `Boot` and,
for each reading the walk makes before `T`, agrees with the table as
it was at the reading's instants, if the walk has ended at `T` its
`r` and `w` are `walkP`'s answer in that world. -/
theorem walk_arrives_mounts (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hH : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    Arrived (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
      (decide (((S 0).cpu k).l "follow" ≠ 0)) text) ((S T).cpu k).l :=
  walk_arrives_env kids lt ra cv g0 S k text T hr hg0 hpc hwl hS hl0 hlt hX htree hB
    (sees_mounts false kids tab lt ra cv g0 S k text T hr hH htab hg0 hpc (by simpa using hwl) hS hl0 hlt hX
      htree hB hag) hend

/-- info: 'Files.Walk.walk_arrives_mounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_mounts

/-! ## The run in which the table does not change -/

/-- A run of the program alone, as a run beside an environment that
does nothing. -/
theorem reach_run {s0 s : Sys n} (h : Reach prog s0 s) :
    ∃ (S : Nat → Sys n) (T : Nat), S 0 = s0 ∧ S T = s ∧
      (∀ t, t < T → ∃ i v, S (t + 1) = step progL (S t) i v) ∧ (∀ t, T ≤ t → S (t + 1) = S t) := by
  induction h with
  | refl => exact ⟨fun _ => s0, 0, rfl, rfl, fun t ht => by omega, fun _ _ => rfl⟩
  | @next s i v _ ih =>
    obtain ⟨S, T, h1, h2, h3, h4⟩ := ih
    refine ⟨fun t => if t ≤ T then S t else step progL s i v, T + 1, by simp [h1],
      by simp only [show ¬ (T + 1 ≤ T) by omega, ite_false, prog_eq],
      fun t ht => ?_, fun t ht => ?_⟩
    · rcases Nat.lt_or_ge t T with hlt | hge
      · have a1 : t + 1 ≤ T := hlt
        have a2 : t ≤ T := by omega
        simp only [a1, a2, ite_true]; exact h3 t hlt
      · have et : t = T := by omega
        subst et
        exact ⟨i, v, by simp only [show ¬ (t + 1 ≤ t) by omega, Nat.le_refl, ite_true, ite_false, h2]⟩
    · have a1 : ¬ t + 1 ≤ T := by omega
      have a2 : ¬ t ≤ T := by omega
      simp only [a1, a2, ite_false]

theorem raOf_congr {g g' : Store} (h1 : g' "vmnt" = g "vmnt") (h2 : g' "mroot" = g "mroot") (d : Nat) :
    raOf g' d = raOf g d := by
  unfold raOf; rw [h1, h2]

/-- The walk's theorem over any table files/mtabd.lean's program can
make, for a walk during which the table does not change
(files/mtab_boot.lean's `walk_arrives_tab`), from the theorem of the
run in which it changes: a run of the program alone has no step of
the environment, the table it began with is the table at every
instant, and its world agrees with itself. -/
theorem walk_arrives_tab_of_env (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (s0 : Sys n)
    (k : Fin n) (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hl0 : s0.g "islnk" 0 = 0)
    (hlt : ∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab) (hT : Mtabd.Tab s0.g)
    (hL : ∀ m, s0.g "mcov" m ≠ 0 → m ∈ tab) (hv0 : s0.g "vmnt" 0 = 0)
    (hroot : ∀ m, s0.g "mcov" m ≠ (s0.cpu k).l "root")
    (hpar : ∀ m, s0.g "mroot" m ≠ 0 → s0.g "iparent" (s0.g "mroot" m) = 0)
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 492) :
    ∃ A, Names (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
        (decide ((s0.cpu k).l "follow" ≠ 0)) text A ∧
      Arrived A (s.cpu k).l := by
  have hB : Boot (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") :=
    boot_tab s0.g _ lt tab _ hT hL hv0 hroot (fun m hm => by simp [Ifs.lkOf, Naming.DOTDOT, hpar m hm])
  refine ⟨_, walk_names hB _ _ _, ?_⟩
  obtain ⟨S, T, e0, eT, hstep, hstay⟩ := reach_run h
  subst e0 eT
  have hr : IsRunE S := fun t => by
    rcases Nat.lt_or_ge t T with hlt | hge
    · exact .inl (hstep t hlt)
    · exact .inr ⟨by rw [hstay t hge], fun _ _ _ _ => by rw [hstay t hge]⟩
  -- no record's word changes
  have hconst : ∀ {w : String}, w ∈ F.ro → ∀ t, (S t).g w = (S 0).g w := by
    intro w hw t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih]
      rcases Nat.lt_or_ge t T with hlt | hge
      · obtain ⟨i, v, e⟩ := hstep t hlt
        rw [e]; funext j; exact step_ro calm (S t) i v hw j
      · rw [hstay t hge]
  have hcov : ∀ t, (S t).g "mcov" = (S 0).g "mcov" := hconst (by simp [F])
  have hrt : ∀ t, (S t).g "mroot" = (S 0).g "mroot" := hconst (by simp [F])
  have hvm : ∀ t, (S t).g "vmnt" = (S 0).g "vmnt" := hconst (by simp [F])
  have hH : Mtabd.Hist (fun t m => (S t).g "mcov" m) :=
    ⟨fun t m1 m2 he hm => by
        simp only [hcov t] at he hm
        exact hT.uq m1 m2 he hm,
      fun t => ⟨0, fun m' _ => by simp only [hcov (t + 1), hcov t], .inl (by simp only [hcov (t + 1), hcov t])⟩⟩
  have key := walk_arrives_mounts kids tab lt (raOf (S 0).g) (cvOf (S 0).g tab) (S 0).g S k text T hr hH
    htab (fun _ _ _ => rfl) hpc hwl hS hl0 hlt hX htree hB
    (fun t _ r _ t' _ => by
      cases r with
      | ra d m => exact (raOf_congr (hvm t') (hrt t') d).symm
      | cv w m =>
        show cvOf (S 0).g tab w = cvOf (S t').g tab w
        simp only [cvOf]; exact (cvFind_congr (hcov t') w tab).symm
      | cov m x => show (S 0).g "mcov" m = (S t').g "mcov" m; rw [hcov t']
      | root m x => show (S 0).g "mroot" m = (S t').g "mroot" m; rw [hrt t'])
    hend
  exact key

/-- info: 'Files.Walk.walk_arrives_tab_of_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_tab_of_env

end Files.Walk
