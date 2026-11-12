-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_sec

/-!
# proc/proc_tree_exit.lean

The run of the leave's section, pcs 212 to 288: a thread comes off
its group's count and list (`proc_tree_thread_out`,
`proc_tree_thread_leave`); if it was the last, `proc_tree_exit`.

The exit's loop frees an orphaned zombie under the lock, a blind
write of `used`, so the loop is composed at its pcs one instruction
at a time, with the table's removal as a big step where it is
inlined, and `ExitOK` (proc/proc_tree_ops.lean) kept by each child's
visit. The run is bounded (`BODY_MAX`): the loop by the parent's
children, no more than the table holds, each with at most one
removal from the table; the leave's walk by the group's threads, no
more than there are thread records (`ThandOK.rng`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run
open VM.KvaRegion (Seg)

variable {n : Nat}

/-! ## One instruction at a time -/

section
variable {V : Fin n → View} {k : Fin n}

theorem Wp.next {j : Nat} {s s1 : Store × Cpu} {post : Store × Cpu → Prop}
    (h1 : Wp prog (G V k) j s (fun s' => s' = s1)) (h2 : ∃ m, Wp prog (G V k) m s1 post) :
    ∃ m, Wp prog (G V k) m s post := by
  obtain ⟨m, hm⟩ := h2
  obtain ⟨m', -, hw⟩ := Wp.cons (B := m) h1 ⟨m, Nat.le_refl _, hm⟩
  exact ⟨m', hw⟩

/-- Two runs, counted. -/
theorem Wp.append {G : Store → Cpu → Instr → Prop} :
    ∀ {j m : Nat} {s s1 : Store × Cpu} {post : Store × Cpu → Prop},
      Wp prog G j s (fun s' => s' = s1) → Wp prog G m s1 post → Wp prog G (j + m) s post
  | 0, _, _, _, _, h1, h2 => by
    have e := h1; simp only [Wp] at e; subst e; simpa using h2
  | j + 1, m, _, _, _, h1, h2 => by
    obtain ⟨ins, hi, hs, hg, hw⟩ := h1
    rw [Nat.add_right_comm]
    exact ⟨ins, hi, hs, hg, Wp.append hw h2⟩

/-- `Wp.next` with the count kept: `P` is what the whole run's count
must satisfy. -/
theorem Wp.nextB {j : Nat} {P : Nat → Prop} {s s1 : Store × Cpu} {post : Store × Cpu → Prop}
    (h1 : Wp prog (G V k) j s (fun s' => s' = s1))
    (h2 : ∃ m, P (j + m) ∧ Wp prog (G V k) m s1 post) : ∃ m, P m ∧ Wp prog (G V k) m s post := by
  obtain ⟨m, hp, hw⟩ := h2
  exact ⟨j + m, hp, Wp.append h1 hw⟩

theorem wp_assign {b id : Nat} {l : String → Nat} {g : Store} {x : String} {e : Expr} {v : Nat}
    (hi : prog[b]? = some (.assign x e)) (hv : e.eval ⟨b, id, l⟩ = v) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨b + 1, id, upd l x v⟩)) := by
  subst hv
  exact Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .assign x e) hi rfl (G.plain rfl _ _)

theorem wp_load {b id : Nat} {l : String → Nat} {g : Store} {x : String} {r : Ref} {w : String}
    {i : Nat} (hi : prog[b]? = some (.load x r)) (hn : r.name = w) (hw : lockWord w = true)
    (hidx : r.eval ⟨b, id, l⟩ = i) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨b + 1, id, upd l x (g w i)⟩)) := by
  subst hn hidx
  exact Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .load x r) hi rfl
    (G.plain (ins := .load x r) (show plainOK (.load x r) = true from hw) _ _)

theorem wp_store {b id : Nat} {l : String → Nat} {g : Store} {r : Ref} {e : Expr} {w : String}
    {i v : Nat} (hi : prog[b]? = some (.store r e)) (hn : r.name = w) (hw : lockWord w = true)
    (hidx : r.eval ⟨b, id, l⟩ = i) (hv : e.eval ⟨b, id, l⟩ = v) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g.set w i v, ⟨b + 1, id, l⟩)) := by
  subst hn hidx hv
  exact Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .store r e) hi rfl
    (G.plain (ins := .store r e) (show plainOK (.store r e) = true from hw) _ _)

theorem wp_jmp {b id t : Nat} {l : String → Nat} {g : Store} (hi : prog[b]? = some (.jmp t)) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨t, id, l⟩)) :=
  Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .jmp t) hi rfl (G.plain rfl _ _)

theorem wp_prim {b id : Nat} {l : String → Nat} {g : Store} {p : String}
    (hi : prog[b]? = some (.prim p)) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨b + 1, id, l⟩)) :=
  Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .prim p) hi rfl (G.plain rfl _ _)

theorem wp_br_true {b id t : Nat} {l : String → Nat} {g : Store} {c : Cond}
    (hi : prog[b]? = some (.br c t)) (hc : c.eval ⟨b, id, l⟩ = true) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨b + 1, id, l⟩)) := by
  have := Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .br c t) (G := G V k) hi rfl (G.plain rfl _ _)
  simpa [execInstr, hc] using this

theorem wp_br_false {b id t : Nat} {l : String → Nat} {g : Store} {c : Cond}
    (hi : prog[b]? = some (.br c t)) (hc : c.eval ⟨b, id, l⟩ = false) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩) (fun s' => s' = (g, ⟨t, id, l⟩)) := by
  have := Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .br c t) (G := G V k) hi rfl (G.plain rfl _ _)
  simpa [execInstr, hc] using this

theorem wp_xchg' {b id : Nat} {l : String → Nat} {g : Store} {x : String} {r : Ref} {e : Expr}
    {w : String} {i v : Nat} (hi : prog[b]? = some (.xchg x r e)) (hn : r.name = w)
    (hidx : r.eval ⟨b, id, l⟩ = i) (hv : e.eval ⟨b, id, l⟩ = v)
    (hG : G V k g ⟨b, id, l⟩ (.xchg x r e)) :
    Wp prog (G V k) 1 (g, ⟨b, id, l⟩)
      (fun s' => s' = (g.set w i v, ⟨b + 1, id, upd l x (g w i)⟩)) := by
  subst hn hidx hv
  exact wp_xchg hi hG

/-- A plain statement's big step where it is inlined. -/
theorem wp_ev {g : Store} {l : String → Nat} {b r : Nat} {s : Stmt} {o : Out} {e : Nat}
    (hev : Ev k s g l o) (hret : o.ret = false) (he : Emb prog (compileAt s b r) b)
    (hplain : (compileAt s b r).all plainOK = true) (hend : b + s.size = e) :
    Wp prog (G V k) o.n (g, ⟨b, k, l⟩) (fun s' => s' = (o.g, ⟨e, k, o.l⟩)) := by
  subst hend
  exact Wp.mono (by rintro s' rfl; simp [hret]) (hev.wp he (G.code hplain))

end

/-! ## The exit's loop, pcs 235 to 265 -/

theorem rm1_emb : Emb prog (compileAt Table.removeS 248 248) 248 := Emb.of_eq (by decide +kernel)

/-- The locals the loop writes. -/
def loopTemps : List String := ["c", "nx", "h", "cs", "z", "zn", "prev", "q", "_"]

theorem exit_loop {V V' : Fin n → View} {k : Fin n} (hV : ∀ j, j ≠ k → V' j = V j) {p ip : Nat} :
    ∀ (K2 : List Nat) (g : Store) (l : String → Nat) (T : List Nat),
      ExitOK g V' T p ip (l "c") K2 → l "ip" = ip → l "p" = p →
      ∃ m, m ≤ 1 + K2.length * (19 + 4 * Table.NPROC) ∧
        Wp prog (G V k) m (g, ⟨235, k, l⟩) (fun s' => ∃ g' l' T', s' = (g', ⟨266, k, l'⟩) ∧
        ExitOK g' V' T' p ip 0 [] ∧ ∀ x, x ∉ loopTemps → l' x = l x)
  | [], g, l, T, h, _, _ => by
    have hc0 : l "c" = 0 := h.rem.1.nil_inv
    refine ⟨1, by simp, Wp.mono ?_ (wp_br_false at_235 (by simp [Cond.eval, Expr.eval, hc0]))⟩
    rintro _ rfl
    exact ⟨g, l, T, rfl, hc0 ▸ h, fun _ _ => rfl⟩
  | c :: K2, g, l, T, h, hip, hp => by
    obtain ⟨hlc, hc0, nx, hnx, -⟩ := h.rem.1.cons_inv
    have hnx' : g "sib" c = nx := hnx
    rw [hlc] at h
    -- 235, 236: a child, and its next sibling
    refine Wp.nextB (wp_br_true at_235 (by simp [Cond.eval, Expr.eval, hlc, hc0])) ?_
    refine Wp.nextB (wp_load (w := "sib") (i := c) at_236 rfl rfl (by simp [Ref.eval, Ref.at, Expr.eval, hlc])) ?_
    by_cases hreg : ip ≠ 0 ∧ ip ≠ p
    · -- to init
      obtain ⟨hi0, hipp⟩ := hreg
      refine Wp.nextB (wp_br_true at_237 (by
        simp [Cond.eval, Expr.eval, upd_apply, hip, hp, hi0, hipp])) ?_
      refine Wp.nextB (wp_store (w := "par") (i := c) (v := ip) at_238 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hlc])
        (by simp [Expr.eval, upd_apply, hip])) ?_
      refine Wp.nextB (wp_load (w := "kids") (i := ip) at_239 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hip])) ?_
      refine Wp.nextB (wp_store (w := "sib") (i := c) (v := g "kids" ip) at_240 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hlc])
        (by simp [Expr.eval, upd_apply])) ?_
      refine Wp.nextB (wp_store (w := "kids") (i := ip) (v := c) at_241 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hip])
        (by simp [Expr.eval, upd_apply, hlc])) ?_
      -- 242: the child's process group told, if the exit orphans it
      refine Wp.nextB (wp_prim at_242) ?_
      refine Wp.nextB (wp_jmp at_243) ?_
      refine Wp.nextB (wp_assign (v := g "sib" c) at_264 (by simp [Expr.eval, upd_apply])) ?_
      refine Wp.nextB (wp_jmp at_265) ?_
      have h' := h.reparent hi0 hipp
      obtain ⟨m, hm, hw⟩ := exit_loop hV K2 _
        (upd (upd (upd l "nx" (g "sib" c)) "h" ((g.set "par" c ip) "kids" ip)) "c" (g "sib" c)) T
        (by simpa [upd_apply] using h') (by simp [upd_apply, hip]) (by simp [upd_apply, hp])
      refine ⟨m, by simp only [List.length_cons, Table.NPROC] at hm ⊢; omega, Wp.mono ?_ hw⟩
      rintro s' ⟨g', l', T', rfl, hE, hfr⟩
      refine ⟨g', l', T', rfl, hE, fun x hx => ?_⟩
      rw [hfr x hx]
      simp only [loopTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [upd_apply, hx.1, hx.2.1, hx.2.2.1]
    · -- no init to go to
      have hreg' : ip = 0 ∨ ip = p := by
        by_cases a : ip = 0
        · exact Or.inl a
        · by_cases b : ip = p
          · exact Or.inr b
          · exact absurd ⟨a, b⟩ hreg
      refine Wp.nextB (wp_br_false at_237 (by
        rcases hreg' with a | a <;> simp [Cond.eval, Expr.eval, upd_apply, hip, hp, a])) ?_
      refine Wp.nextB (wp_store (w := "par") (i := c) (v := 0) at_244 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hlc]) rfl) ?_
      refine Wp.nextB (wp_load (w := "st") (i := c) at_245 rfl rfl
        (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hlc])) ?_
      have est : (g.set "par" c 0) "st" c = g "st" c := by simp
      rw [est]
      by_cases hz : g "st" c = 2
      · -- a zombie: off the table and freed
        obtain ⟨TA, TB, rfl, hsT, hTne, hT0, -, hused, h'⟩ := h.orphan_zombie hreg' hz
        refine Wp.nextB (wp_br_true at_246 (by simp [Cond.eval, Expr.eval, upd_apply, hz])) ?_
        refine Wp.nextB (wp_assign (v := c) at_247 (by simp [Expr.eval, upd_apply, hlc])) ?_
        have hTA : TA.length + 1 ≤ 4 := by
          have := table_len h.tab; simp only [List.length_append, List.length_cons, Table.NPROC] at this; omega
        obtain ⟨l2, n2, hrm, hn2, hfr2⟩ := Table.remove_ev k (g.set "par" c 0)
          (upd (upd (upd l "nx" (g "sib" c)) "cs" (g "st" c)) "z" c) TA (by simp [upd_apply]) hc0
          hsT hTne hT0
        refine Wp.nextB (wp_ev (e := 262) hrm rfl rm1_emb (by decide +kernel) rfl) ?_
        show ∃ m, _ ∧ Wp prog (G V k) m (tableOff (g.set "par" c 0) c TA, ⟨262, k, l2⟩) _
        have hl2c : l2 "c" = c := by
          rw [hfr2 "c" (by decide) (by decide) (by decide)]; simp [upd_apply, hlc]
        have hl2n : l2 "nx" = g "sib" c := by
          rw [hfr2 "nx" (by decide) (by decide) (by decide)]; simp [upd_apply]
        have hgu : GU V k (tableOff (g.set "par" c 0) c TA) c := by
          refine ⟨hc0, by rw [tableOff_other _ _ _ _ _ (by decide) (by decide)]; exact hused,
            fun j hj e => ?_⟩
          have hne : (V' j).hand ≠ 0 := by rw [hV j hj, e]; exact hc0
          exact h.hand.off j hne (by rw [hV j hj, e]; simp)
        refine Wp.nextB (wp_xchg' (w := "used") (i := c) (v := 0) at_262 rfl
          (by simp [Ref.eval, Ref.at, Expr.eval, hl2c]) rfl
          (G.used rfl rfl (by simpa [Ref.eval, Ref.at, Expr.eval, hl2c] using hgu))) ?_
        refine Wp.nextB (wp_jmp at_263) ?_
        refine Wp.nextB (wp_assign (v := g "sib" c) at_264 (by simp [Expr.eval, upd_apply, hl2n])) ?_
        refine Wp.nextB (wp_jmp at_265) ?_
        obtain ⟨m, hm, hw⟩ := exit_loop hV K2 _
          (upd (upd l2 "_" ((tableOff (g.set "par" c 0) c TA) "used" c)) "c" (g "sib" c)) (TA ++ TB)
          (by simpa [upd_apply] using h')
          (by
            simp only [upd_apply]
            simp [hfr2 "ip" (by decide) (by decide) (by decide), upd_apply, hip])
          (by
            simp only [upd_apply]
            simp [hfr2 "p" (by decide) (by decide) (by decide), upd_apply, hp])
        refine ⟨m, by simp only [List.length_cons, Table.NPROC] at hm ⊢; omega, Wp.mono ?_ hw⟩
        rintro s' ⟨g', l', T', rfl, hE, hfr⟩
        refine ⟨g', l', T', rfl, hE, fun x hx => ?_⟩
        rw [hfr x hx]
        simp only [loopTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := hx
        simp [upd_apply, x1, x9, hfr2 x x6 x7 x8, x2, x4, x5]
      · -- alive: an orphan
        refine Wp.nextB (wp_br_false at_246 (by simp [Cond.eval, Expr.eval, upd_apply, hz])) ?_
        refine Wp.nextB (wp_assign (v := g "sib" c) at_264 (by simp [Expr.eval, upd_apply])) ?_
        refine Wp.nextB (wp_jmp at_265) ?_
        have h' := h.orphan_live hreg' hz
        obtain ⟨m, hm, hw⟩ := exit_loop hV K2 _
          (upd (upd (upd l "nx" (g "sib" c)) "cs" (g "st" c)) "c" (g "sib" c)) T
          (by simpa [upd_apply] using h') (by simp [upd_apply, hip]) (by simp [upd_apply, hp])
        refine ⟨m, by simp only [List.length_cons, Table.NPROC] at hm ⊢; omega, Wp.mono ?_ hw⟩
        rintro s' ⟨g', l', T', rfl, hE, hfr⟩
        refine ⟨g', l', T', rfl, hE, fun x hx => ?_⟩
        rw [hfr x hx]
        simp only [loopTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [upd_apply, hx.1, hx.2.1, hx.2.2.2.1]

/-! ## The whole section, pcs 212 to 288 -/

theorem Wp.det {prog : List Instr} {G : Store → Cpu → Instr → Prop} {Q : Store × Cpu → Prop} :
    ∀ {j : Nat} {s : Store × Cpu}, Wp prog G j s Q → ∃ s1, Q s1 ∧ Wp prog G j s (fun s' => s' = s1)
  | 0, s, h => ⟨s, h, rfl⟩
  | j + 1, _, h => by
    obtain ⟨ins, hi, hs, hg, hw⟩ := h
    obtain ⟨s1, hq, hw'⟩ := Wp.det hw
    exact ⟨s1, hq, ins, hi, hs, hg, hw'⟩

theorem Wp.nextQ {V : Fin n → View} {k : Fin n} {j : Nat} {s : Store × Cpu}
    {Q post : Store × Cpu → Prop} (h1 : Wp prog (G V k) j s Q)
    (h2 : ∀ s1, Q s1 → ∃ m, Wp prog (G V k) m s1 post) : ∃ m, Wp prog (G V k) m s post := by
  obtain ⟨s1, hq, hw⟩ := Wp.det h1
  exact Wp.next hw (h2 s1 hq)

theorem Wp.nextQB {V : Fin n → View} {k : Fin n} {j : Nat} {P : Nat → Prop} {s : Store × Cpu}
    {Q post : Store × Cpu → Prop} (h1 : Wp prog (G V k) j s Q)
    (h2 : ∀ s1, Q s1 → ∃ m, P (j + m) ∧ Wp prog (G V k) m s1 post) :
    ∃ m, P m ∧ Wp prog (G V k) m s post := by
  obtain ⟨s1, hq, hw⟩ := Wp.det h1
  exact Wp.nextB hw (h2 s1 hq)

/-- The count and the list: `proc_tree_thread_out`, then
`proc_tree_thread_leave`. -/
def leaveHead : Stmt :=
  .seq (.call "proc_tree_thread_out(p)" threadOutS) (.call "proc_tree_thread_leave(p, tj)" leaveS)

/-- The exit after its loop: the parent read, `initp` cleared if the
group was init, the group off the table if it has no parent. -/
def exitTail : Stmt :=
  .seq (.load "parent" (parOf (.var "p")))
    (.seq (.ite (.eq (.var "ip") (.var "p")) (.store initR Table.cNULL) .skip)
      (.ite (.eq (.var "parent") Table.cNULL) (tableRemove "p") .skip))

theorem head_emb : Emb prog (compileAt leaveHead 212 212) 212 := Emb.of_eq (by decide +kernel)
theorem tail_emb : Emb prog (compileAt exitTail 266 266) 266 := Emb.of_eq (by decide +kernel)

/-- The locals the section writes. -/
def leaveTemps : List String :=
  ["nt", "tn", "tprev", "tq", "ip", "c", "nx", "h", "cs", "z", "zn", "prev", "q", "_", "parent"]

theorem view_hand0 (v : View) (t : Nat) (h : v.hand = 0) :
    ({ v with run := 0, tdead := t, hand := 0 } : View) = { v with run := 0, tdead := t } := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := v
  simp only at h
  simp [h]

/-- The section's result from the tree in order under the leaver's
view, the group's record in hand or not. -/
theorem leave_post {V : Fin n → View} {k : Fin n} {g : Store} {T : List Nat} {th hd : Nat}
    (hT : TreeOK g (upd V k { V k with run := 0, tdead := th, hand := hd }) T)
    (hnb : ∀ c, (V c).boot = false) :
    Stable g (upd V k { V k with run := 0, tdead := th, grp := 0, hand := hd }) := by
  have h2 := hT.regrp k (by simp) 0
  rw [upd_upd] at h2
  simp only [upd_same] at h2
  exact ⟨⟨T, h2⟩, BootOK.none fun c =>
    (updV_keep V k { V k with run := 0, tdead := th, grp := 0, hand := hd } (·.boot) rfl c).trans
      (hnb c)⟩

theorem leave_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat}
    (hst : Stable g V) (hl : l "l" = 1) (hr : (V k).run = l "th") (h0 : l "th" ≠ 0)
    (hgk : (V k).gk = true) (hg : (V k).grp = l "p") (htd0 : (V k).tdead = 0)
    (hh0 : (V k).hand = 0) (htj : l "tj" = l "th") (hpar : l "parent" = l "p")
    (hpost : l "p" ≠ 0 → ∀ l' w, (∀ x, x ∉ leaveTemps → l' x = l x) →
      CpuOK (afterRel ⟨288, k, l'⟩ w) ∧
      view (afterRel ⟨288, k, l'⟩ w) =
        { V k with run := 0, tdead := l "th", grp := 0,
                   hand := if l' "parent" = 0 then l "p" else 0 }) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨212, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨A, B, hseg, hAne, hA0, hAn, hnthr, hpT, hst1, htab, hfam, hrec, htha, hthr⟩ :=
    hT.leave k hr h0 hgk hg htd0
  have hp0 : l "p" ≠ 0 := hT.tab.ch.mem_ne_zero hpT
  have hnb : ∀ c, (V c).boot = false := no_boot hB hT hpT
  have hrel : relPc 288 := by unfold relPc; omega
  -- the head: the count, then the list
  have e1 := threadOut_eval k g l
  have hs1 : Seg (Lnk (g.set "nthr" (l "p") (g "nthr" (l "p") - 1)) "gnext")
      ((g.set "nthr" (l "p") (g "nthr" (l "p") - 1)) "thr" (l "p")) A (l "th") := by
    have e : (g.set "nthr" (l "p") (g "nthr" (l "p") - 1)) "thr" (l "p") = g "thr" (l "p") := by simp
    rw [e]; exact lnk_seg_frame hseg fun a _ => by simp
  have hB : BODY_MAX = 340 := rfl
  have hN : Table.NPROC = 4 := rfl
  have hT4 : NTHR = 4 := rfl
  obtain ⟨l2, n2, hlv, hn2, hfr2⟩ := leave_ev k (g.set "nthr" (l "p") (g "nthr" (l "p") - 1))
    (upd (upd l "nt" (g "nthr" (l "p"))) "nt" (g "nthr" (l "p") - 1)) A
    (by simp [upd_apply, htj]) h0 (by simpa [upd_apply] using hs1) hAne hA0
  have hhead := Ev.seq (Ev.call (tx := "proc_tree_thread_out(p)") ⟨8, e1⟩) rfl
    (Ev.call (tx := "proc_tree_thread_leave(p, tj)") hlv)
  have hl2 : ∀ x, x ≠ "nt" → x ≠ "tn" → x ≠ "tprev" → x ≠ "tq" → l2 x = l x := fun x a b c d => by
    rw [hfr2 x b c d]; simp [upd_apply, a]
  have hl2nt : l2 "nt" = g "nthr" (l "p") - 1 := by
    rw [hfr2 "nt" (by decide) (by decide) (by decide)]; simp [upd_apply]
  refine Wp.nextB (wp_ev (e := 230) hhead rfl head_emb (by decide +kernel) rfl) ?_
  show ∃ m, _ ∧ Wp prog (G V k) m
    (leaveMem (g.set "nthr" (l "p") (g "nthr" (l "p") - 1)) (l "p") (l "th") A, ⟨230, k, l2⟩) _
  generalize hga : leaveMem (g.set "nthr" (l "p") (g "nthr" (l "p") - 1)) (l "p") (l "th") A = ga
    at htab hfam hrec htha hthr ⊢
  have gaO : ∀ x i, x ≠ "thr" → x ≠ "gnext" → x ≠ "nthr" → ga x i = g x i := fun x i a b c => by
    rw [← hga, leaveMem_other _ _ _ _ _ _ a b]; simp [c]
  by_cases hnt : g "nthr" (l "p") - 1 = 0
  · -- the last thread: the exit
    refine Wp.nextB (wp_br_true at_230 (by simp [Cond.eval, Expr.eval, hl2nt, hnt])) ?_
    have hl2p : l2 "p" = l "p" := hl2 "p" (by decide) (by decide) (by decide) (by decide)
    refine Wp.nextB (wp_store (w := "st") (i := l "p") (v := 2) at_231 rfl rfl
      (by simp [Ref.eval, Ref.at, Expr.eval, hl2p]) rfl) ?_
    refine Wp.nextB (wp_load (w := "initp") (i := 0) at_232 rfl rfl rfl) ?_
    refine Wp.nextB (wp_load (w := "kids") (i := l "p") at_233 rfl rfl
      (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hl2p])) ?_
    refine Wp.nextB (wp_store (w := "kids") (i := l "p") (v := 0) at_234 rfl rfl
      (by simp [Ref.eval, Ref.at, Expr.eval, upd_apply, hl2p]) rfl) ?_
    have hthr2 := hthr (ga.set "st" (l "p") 2) (fun x i hx => by simp [hx])
      (fun q hq => by simp [hq]; exact gaO "st" q (by decide) (by decide) (by decide))
      (by simp [hnt])
    obtain ⟨K, -, hE⟩ := ExitOK.start htab hfam hthr2 hrec htha hpT
    have ei : (ga.set "st" (l "p") 2) "initp" 0 = ga "initp" 0 := by simp
    have ek : (ga.set "st" (l "p") 2) "kids" (l "p") = ga "kids" (l "p") := by simp
    rw [ei, ek]
    have hKlen : K.length ≤ Table.NPROC :=
      VM.KvaRegion.nodup_length_le Table.NPROC K hE.rem.2.1 fun e he =>
        have := ((hE.rem.2.2 e).1 he).1
        ⟨Nat.pos_of_ne_zero (hE.tab.ch.mem_ne_zero this), hE.tab.rng e this⟩
    obtain ⟨m, hm, hw⟩ := exit_loop (V := V) (k := k)
      (V' := upd V k { V k with run := 0, tdead := l "th" }) (fun j hj => upd_ne _ _ _ _ hj) K
      ((ga.set "st" (l "p") 2).set "kids" (l "p") 0)
      (upd (upd l2 "ip" (ga "initp" 0)) "c" (ga "kids" (l "p"))) T
      (by simpa [upd_apply] using hE) (by simp [upd_apply]) (by simp [upd_apply, hl2p])
    rw [show 19 + 4 * Table.NPROC = 35 from rfl] at hm
    refine Wp.nextQB hw ?_
    rintro s1 ⟨g', l', T', rfl, hE', hfr'⟩
    -- the tail
    have hl'p : l' "p" = l "p" := by
      rw [hfr' "p" (by decide)]; simp [upd_apply, hl2p]
    have hl'ip : l' "ip" = ga "initp" 0 := by
      rw [hfr' "ip" (by decide)]; simp [upd_apply]
    have hp0' := hp0
    have e1 : Ev k (.load "parent" (parOf (.var "p"))) g' l'
        ⟨g', upd l' "parent" (g' "par" (l "p")), false, 1⟩ := ⟨1, by
      simp [evalS, atom, execInstr, parOf, Ref.eval, Ref.at, Expr.eval, cpuOf, hl'p]⟩
    have hite1 : ∃ gx n1, Ev k (.ite (.eq (.var "ip") (.var "p")) (.store initR Table.cNULL) .skip) g'
        (upd l' "parent" (g' "par" (l "p"))) ⟨gx, upd l' "parent" (g' "par" (l "p")), false, n1⟩ ∧
        (∀ x i, x ≠ "initp" → gx x i = g' x i) ∧
        gx "initp" 0 = (if ga "initp" 0 = l "p" then 0 else ga "initp" 0) ∧ n1 ≤ 3 := by
      by_cases e : ga "initp" 0 = l "p"
      · have hc : (Cond.eq (.var "ip") (.var "p")).eval
            (cpuOf k (upd l' "parent" (g' "par" (l "p")))) = true := by
          simp [Cond.eval, Expr.eval, cpuOf, upd_apply, hl'p, hl'ip, e]
        have hs : Ev k (.store initR Table.cNULL) g' (upd l' "parent" (g' "par" (l "p")))
            ⟨g'.set "initp" 0 0, upd l' "parent" (g' "par" (l "p")), false, 1⟩ := ⟨1, rfl⟩
        exact ⟨g'.set "initp" 0 0, _, Ev.ite_true (e := .skip) hc hs,
          fun x i hx => by simp [hx], by simp [e], by simp⟩
      · have hc : (Cond.eq (.var "ip") (.var "p")).eval
            (cpuOf k (upd l' "parent" (g' "par" (l "p")))) = false := by
          simp [Cond.eval, Expr.eval, cpuOf, upd_apply, hl'p, hl'ip, e]
        have hs : Ev k .skip g' (upd l' "parent" (g' "par" (l "p")))
            ⟨g', upd l' "parent" (g' "par" (l "p")), false, 0⟩ := ⟨1, rfl⟩
        exact ⟨g', _, Ev.ite_false (t := .store initR Table.cNULL) hc hs,
          fun _ _ _ => rfl, by simp [e, hE'.ipe], by simp⟩
    obtain ⟨gx, n1, hev1, hx, hi, hn1⟩ := hite1
    by_cases hpp : g' "par" (l "p") = 0
    · -- no parent: off the table
      obtain ⟨TA, TB, -, hsT, hTne, hT0, hTAl, hTree⟩ := hE'.finish_go hx hi hpp k
      obtain ⟨l8, n8, hrm, hn8, hfr8⟩ := Table.remove_ev k gx
        (upd (upd l' "parent" (g' "par" (l "p"))) "z" (l "p")) TA (by simp [upd_apply]) hp0 hsT
        hTne hT0
      have ha : Ev k (.assign "z" (.var "p")) gx (upd l' "parent" (g' "par" (l "p")))
          ⟨gx, upd (upd l' "parent" (g' "par" (l "p"))) "z" (l "p"), false, 1⟩ := ⟨1, by
        simp [evalS, atom, execInstr, Expr.eval, cpuOf, upd_apply, hl'p]⟩
      have hrm' : Ev k (tableRemove "p") gx (upd l' "parent" (g' "par" (l "p")))
          ⟨tableOff gx (l "p") TA, l8, false, 1 + n8⟩ :=
        Ev.seq ha rfl (Ev.call (tx := "proc_table_remove(z)") hrm)
      have hc2 : (Cond.eq (.var "parent") Table.cNULL).eval
          (cpuOf k (upd l' "parent" (g' "par" (l "p")))) = true := by
        simp [Cond.eval, Expr.eval, Table.cNULL, cpuOf, upd_apply, hpp]
      have hall := Ev.seq e1 rfl (Ev.seq hev1 rfl (Ev.ite_true (e := .skip) hc2 hrm'))
      refine Wp.nextB (wp_ev (e := 287) hall rfl tail_emb (by decide +kernel) (by decide)) ?_
      refine ⟨1, by dsimp only; (try simp only [Bool.false_eq_true, ite_false, ite_true]); omega, Wp.mono ?_ (wp_jmp at_287)⟩
      rintro s2 rfl
      have hl8 : ∀ x, x ∉ leaveTemps → l8 x = l x := fun x hx' => by
        simp only [leaveTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
        obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := hx'
        rw [hfr8 x x11 x12 x13]
        simp only [upd_apply, x10, x15, ite_false]
        rw [hfr' x (by simp [loopTemps, x6, x7, x8, x9, x10, x11, x12, x13, x14])]
        simp only [upd_apply, x5, x6, ite_false]
        exact hl2 x x1 x2 x3 x4
      have hl8par : l8 "parent" = 0 := by
        rw [hfr8 "parent" (by decide) (by decide) (by decide)]; simp [upd_apply, hpp]
      show Post V k (tableOff gx (l "p") TA, ⟨288, k, l8⟩)
      refine ⟨hrel, rfl, by show l8 "l" = 1; rw [hl8 "l" (by decide)]; exact hl, fun w => ?_⟩
      show CpuOK (afterRel ⟨288, k, l8⟩ w) ∧
        Stable (tableOff gx (l "p") TA) (upd V k (view (afterRel ⟨288, k, l8⟩ w)))
      obtain ⟨hok, hv⟩ := hpost hp0 l8 w hl8
      refine ⟨hok, ?_⟩
      have e0 : (if l8 "parent" = 0 then l "p" else 0) = l "p" := by simp [hl8par]
      rw [hv, e0]
      rw [upd_upd] at hTree
      simp only [upd_same] at hTree
      exact leave_post hTree hnb
    · -- a parent: a zombie for it
      have hTree := hE'.finish_stay hx hi hpp
      have hc2 : (Cond.eq (.var "parent") Table.cNULL).eval
          (cpuOf k (upd l' "parent" (g' "par" (l "p")))) = false := by
        simp [Cond.eval, Expr.eval, Table.cNULL, cpuOf, upd_apply, hpp]
      have hsk : Ev k .skip gx (upd l' "parent" (g' "par" (l "p")))
          ⟨gx, upd l' "parent" (g' "par" (l "p")), false, 0⟩ := ⟨1, rfl⟩
      have hall := Ev.seq e1 rfl (Ev.seq hev1 rfl (Ev.ite_false (t := tableRemove "p") hc2 hsk))
      refine Wp.nextB (wp_ev (e := 287) hall rfl tail_emb (by decide +kernel) (by decide)) ?_
      refine ⟨1, by dsimp only; (try simp only [Bool.false_eq_true, ite_false, ite_true]); omega, Wp.mono ?_ (wp_jmp at_287)⟩
      rintro s2 rfl
      have hl9 : ∀ x, x ∉ leaveTemps → upd l' "parent" (g' "par" (l "p")) x = l x := fun x hx' => by
        simp only [leaveTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
        obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := hx'
        simp only [upd_apply, x15, ite_false]
        rw [hfr' x (by simp [loopTemps, x6, x7, x8, x9, x10, x11, x12, x13, x14])]
        simp only [upd_apply, x5, x6, ite_false]
        exact hl2 x x1 x2 x3 x4
      show Post V k (gx, ⟨288, k, upd l' "parent" (g' "par" (l "p"))⟩)
      refine ⟨hrel, rfl, by
        show upd l' "parent" (g' "par" (l "p")) "l" = 1
        rw [hl9 "l" (by decide)]; exact hl, fun w => ?_⟩
      show CpuOK (afterRel ⟨288, k, upd l' "parent" (g' "par" (l "p"))⟩ w) ∧
        Stable gx (upd V k (view (afterRel ⟨288, k, upd l' "parent" (g' "par" (l "p"))⟩ w)))
      obtain ⟨hok, hv⟩ := hpost hp0 _ w hl9
      refine ⟨hok, ?_⟩
      have e0 : (if upd l' "parent" (g' "par" (l "p")) "parent" = 0 then l "p" else 0) = 0 := by
        simp [hpp]
      rw [hv, e0]
      have hTree' : TreeOK gx (upd V k { V k with run := 0, tdead := l "th", hand := 0 }) T' := by
        rw [view_hand0 (V k) (l "th") hh0]; exact hTree
      exact leave_post hTree' hnb
  · -- threads remain
    refine ⟨1, by dsimp only; (try simp only [Bool.false_eq_true, ite_false, ite_true]); omega, Wp.mono ?_ (wp_br_false at_230 (by simp [Cond.eval, Expr.eval, hl2nt, hnt]))⟩
    rintro s2 rfl
    have hl2' : ∀ x, x ∉ leaveTemps → l2 x = l x := fun x hx' => by
      simp only [leaveTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      exact hl2 x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2.1
    have hl2par : l2 "parent" ≠ 0 := by
      rw [hl2 "parent" (by decide) (by decide) (by decide) (by decide), hpar]; exact hp0
    show Post V k (ga, ⟨288, k, l2⟩)
    refine ⟨hrel, rfl, by show l2 "l" = 1; rw [hl2' "l" (by decide)]; exact hl, fun w => ?_⟩
    show CpuOK (afterRel ⟨288, k, l2⟩ w) ∧ Stable ga (upd V k (view (afterRel ⟨288, k, l2⟩ w)))
    obtain ⟨hok, hv⟩ := hpost hp0 l2 w hl2'
    refine ⟨hok, ?_⟩
    have e0 : (if l2 "parent" = 0 then l "p" else 0) = 0 := by simp [hl2par]
    rw [hv, e0]
    have hthr1 := hthr ga (fun _ _ _ => rfl)
      (fun q _ => gaO "st" q (by decide) (by decide) (by decide))
      (by rw [gaO "st" _ (by decide) (by decide) (by decide)]; simp [hst1, hnt])
    have hTree' : TreeOK ga (upd V k { V k with run := 0, tdead := l "th", hand := 0 }) T := by
      rw [view_hand0 (V k) (l "th") hh0]; exact ⟨htab, hfam, hthr1, hrec, htha⟩
    exact leave_post hTree' hnb

/-- info: 'Proc.Tree.leave_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leave_run

end Proc.Tree
