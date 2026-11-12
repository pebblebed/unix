-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_own
import files.vnode_gen

/-!
# files/walk_inv.lean

vnode.c's walk arrives where the path names.

Of files/walk.lean's program, every CPU walking forever, in any
interleaving: whenever a CPU's walk ends, its `r` and `w` are what
files/naming.lean's `walkP` says of the path it was given, so, by
`walk_names`, what the reference kernel's rules say the path names,
error for error (`walk_arrives`, `walk_arrives_names`).

Under what:

* `Fair`: the lookup's answers and the mount table's are functions
  (`lk`, `ra`, `cv`): the same question has the same answer through
  the walk. The filesystem's tree does not change (the initramfs is
  read-only) and nothing mounts after boot.
* `Boot`: files/naming.lean's hypothesis on the mount table.
* The path's text is a NUL-terminated string in memory no CPU
  writes, and each CPU's walk state is its own (`ws` distinct): the
  program writes neither (`calm`), so the first is a fact of the
  caller's buffer and the second of the stack.
* `want_last` is not zero: the walk to the last component. The
  walk to the parent (`vfs_lookup_parent`) is not stated here.

How: files/walk_j.lean's `Jp` at every pc outside the four readers
of the text (files/walk_own.lean's steps), and inside a reader that
the CPU runs it alone (files/alone.lean) from an entry at which `Jp`
held; at a reader's end its theorem (files/path_run.lean) is `Jp`
again (`exit_begin`, `exit_component`, `exit_stepKind`,
`exit_wantsDir`).
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join

variable {n : Nat}

/-- The program's statements print as vnode.c's `vfs_walk` and
`vfs_step` do: the bodies given to the calls, the two loads and the
errors' numbers are not text. -/
theorem same_text :
    (relink Vn.walkS).toC Vn.ctx "" "" = Vn.walkS.toC Vn.ctx "" "" ∧
    (relink Vn.walkS).locals = Vn.walkS.locals ∧
    (relink Vn.stepS).toC Vn.ctx "" "" = Vn.stepS.toC Vn.ctx "" "" ∧
    (relink Vn.stepS).locals = Vn.stepS.locals := by
  decide +kernel

/-- What a reader of the text reads and writes. -/
def F : Foot :=
  { ro := ["pbyte", "isdir", "mcov", "mroot"], pr := ["ws_p", "ws_comp", "ws_len", "ws_end"],
    jk := ["nmout", "nlout"], X := "ws" }

theorem calm : progL.all (calmI F) = true := by decide

theorem q_begin : beginL.all (quietI F) = true := by decide
theorem q_component : componentL.all (quietI F) = true := by decide
theorem q_stepKind : stepKindL.all (quietI F) = true := by decide
theorem q_wantsDir : wantsDirL.all (quietI F) = true := by decide

theorem e_begin : Emb progL 2 beginL := emb_of_ok (by decide)
theorem e_component : Emb progL 32 componentL := emb_of_ok (by decide)
theorem e_stepKind : Emb progL 114 stepKindL := emb_of_ok (by decide)
theorem e_wantsDir : Emb progL 224 wantsDirL := emb_of_ok (by decide)

theorem j_begin : jumpsIn beginL = true := by decide
theorem j_component : jumpsIn componentL = true := by decide
theorem j_stepKind : jumpsIn stepKindL = true := by decide
theorem j_wantsDir : jumpsIn wantsDirL = true := by decide

variable {E : Env} {K : Kc}

/-- CPU `k` is inside the reader `P` at `a`, entered where `Jp` held. -/
def In (E : Env) (K : Kc) (a : Nat) (P : List Instr) (s : Sys n) (k : Fin n) : Prop :=
  ∃ G g1 c1 m, Alone P a F s k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
    Jp E K G a c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X) ∧
    c1.l "ws" = K.X ∧ (run P m (g1, c1, [])).2.1.pc < P.length

/-- Where CPU `k` is in its walk. -/
def Jk (E : Env) (K : Kc) (s : Sys n) (k : Fin n) : Prop :=
  (∃ G, Jg E K G s.g (s.cpu k)) ∨ In E K 2 beginL s k ∨ In E K 32 componentL s k ∨
  In E K 114 stepKindL s k ∨ In E K 224 wantsDirL s k

structure Inv (E : Env) (K : Kc) (k : Fin n) (s : Sys n) : Prop where
  ro : RO E s.g
  x : (s.cpu k).l "ws" = K.X
  inj : ∀ j, j ≠ k → (s.cpu j).l "ws" ≠ K.X
  j : Jk E K s k

/-! ## A reader, entered, stepped, left -/

theorem ro_step (h : RO E s.g) (j : Fin n) (v : Nat) : RO E (step progL s j v).g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h2]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h3]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h4]; funext i; exact step_ro calm s j v (by simp [F]) i

theorem in_other {a : Nat} {P : List Instr} {s : Sys n} {k j : Fin n} (h : In E K a P s k) (hj : j ≠ k)
    (hx : (s.cpu k).l "ws" = K.X) (hne : (s.cpu j).l "ws" ≠ K.X) (v : Nat) :
    In E K a P (step progL s j v) k := by
  obtain ⟨G, g1, c1, m, hal, h1, h2, h3, h4, h5⟩ := h
  exact ⟨G, g1, c1, m, hal.other calm hj (by show (s.cpu j).l "ws" ≠ (s.cpu k).l "ws"; rw [hx]; exact hne) v,
    h1, h2, h3, h4, h5⟩

theorem in_enter {a : Nat} {P : List Instr} {s : Sys n} {k : Fin n} {G : Gh} (hJ : Jg E K G s.g (s.cpu k))
    (hpc : (s.cpu k).pc = a) (hro : RO E s.g) (hx : (s.cpu k).l "ws" = K.X) (hP : 0 < P.length) :
    In E K a P s k :=
  ⟨G, s.g, { s.cpu k with pc := 0 }, 0, Alone.enter P F hpc, rfl, hro, by rw [← hpc]; exact hJ, hx,
    by simpa [run] using hP⟩

/-- A step inside a reader: still inside, or at its end. -/
theorem in_self {a : Nat} {P : List Instr} {s : Sys n} {k : Fin n} (he : Emb progL a P)
    (hq : P.all (quietI F) = true) (hj : jumpsIn P = true) (h : In E K a P s k) (v : Nat) :
    In E K a P (step progL s k v) k ∨
    ∃ G g1 c1 m, Alone P a F (step progL s k v) k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
      Jp E K G a c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X) ∧
      c1.l "ws" = K.X ∧ (run P m (g1, c1, [])).2.1.pc = P.length := by
  obtain ⟨G, g1, c1, m, hal, h1, h2, h3, h4, h5⟩ := h
  have hal' := hal.self he hq (by rw [hal.pc]; omega) v
  have hle := step1_pc_le hj (run P m (g1, c1, [])) h5
  rw [← run_succ] at hle
  rcases Nat.lt_or_ge (run P (m + 1) (g1, c1, [])).2.1.pc P.length with hlt | hge
  · exact .inl ⟨G, g1, c1, m + 1, hal', h1, h2, h3, h4, hlt⟩
  · exact .inr ⟨G, g1, c1, m + 1, hal', h1, h2, h3, h4, Nat.le_antisymm hle hge⟩

/-! ## The readers' ends -/

theorem agree_ws {g g' : Store} (h : Agree F K.X g g') :
    g "ws_p" K.X = g' "ws_p" K.X ∧ g "ws_comp" K.X = g' "ws_comp" K.X ∧ g "ws_len" K.X = g' "ws_len" K.X ∧
    g "ws_end" K.X = g' "ws_end" K.X :=
  ⟨h.2 _ (by simp [F]), h.2 _ (by simp [F]), h.2 _ (by simp [F]), h.2 _ (by simp [F])⟩

theorem exit_begin (hS : Str E.g0 K.path K.s) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone beginL 2 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 2 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run beginL m (g1, c1, [])).2.1.pc = beginL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨⟨hroot, hstart, hpath, hws, hwl⟩, hcur⟩ := hJ
  obtain ⟨kk, h1, h2, h3, h4⟩ := Str.slashes hS
  obtain ⟨c', t', hrun, hpc', _, hwk, hfr, _⟩ := begin_run g1 c1 hpc0 kk
    (fun j hj => by rw [hpath, hro.1]; exact h1 j hj) (by rw [hpath, hro.1]; exact h2)
  rw [beginP_eq] at hrun
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, _, _, _⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1]
  simp only [Nat.reduceAdd, Jp]
  have fr : ∀ x, x ≠ "pq" → x ≠ "pb" → x ≠ "wk" → c'.l x = c1.l x := hfr
  refine ⟨⟨by rw [fr _ (by decide) (by decide) (by decide)]; exact hroot,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hstart,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hpath,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hws,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hwl⟩,
    by rw [fr _ (by decide) (by decide) (by decide)]; exact hcur, ?_, ?_⟩
  · simpa [Store.set_def, hx, hpath] using h3
  · rw [hwk]
    by_cases hk : kk = 0
    · exact .inl ⟨by simp [hk], h4.1 hk⟩
    · refine .inr ⟨by simp [hk], ?_⟩
      exact Classical.byContradiction (fun hn => hk (h4.2 hn))

theorem exit_stepKind {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone stepKindL 114 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 114 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run stepKindL m (g1, c1, [])).2.1.pc = stepKindL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨⟨⟨⟨hroot, hstart, hpath, hws, hwl⟩, hI, hs0⟩, hname, hlen⟩, hdir⟩ := hJ
  obtain ⟨hg, hpc', _, hsk, hfr, _⟩ := stepKind_run g1 c1 hpc0
  rw [stepKindP_eq] at hg hpc' hsk hfr
  generalize hR : run stepKindL 12 (g1, c1, []) = R at hg hpc' hsk hfr
  obtain ⟨g', c', t'⟩ := R
  simp only at hg hpc' hsk hfr
  subst hg
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hR (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have fr : ∀ x, x ≠ "sk" → x ≠ "pd" → x ≠ "pb" → c'.l x = c1.l x := hfr
  have hb : bytesAt g' G.p G.wd.length = G.wd := bytes_wd hro hI
  refine ⟨⟨⟨⟨by rw [fr _ (by decide) (by decide) (by decide)]; exact hroot,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hstart,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hpath,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hws,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hwl⟩, hI,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hs0⟩,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hname,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hlen⟩,
    by rw [fr _ (by decide) (by decide) (by decide)]; exact hdir, ?_⟩
  rw [hsk, hdir, hname, hlen, hroot]
  unfold stepKindSpec SK
  rw [hro.2.1]
  by_cases hd : E.g0 "isdir" G.cur = 0
  · simp [hd]
  simp only [hd, ite_false]
  have k1 : (G.wd.length = 1 ∧ g' "pbyte" G.p = 46) ↔ G.wd = Naming.DOT := by
    constructor
    · intro ⟨hl, hb1⟩; rw [← hb, hl]; simp [bytesAt, hb1, Naming.DOT]
    · intro hw
      have hl : G.wd.length = 1 := by rw [hw]; rfl
      rw [hl, hw] at hb
      exact ⟨hl, by simpa [bytesAt, Naming.DOT] using hb⟩
  have k2 : (G.wd.length = 2 ∧ g' "pbyte" G.p = 46 ∧ g' "pbyte" (G.p + 1) = 46) ↔ G.wd = Naming.DOTDOT := by
    constructor
    · intro ⟨hl, hb1, hb2⟩; rw [← hb, hl]; simp [bytesAt, List.range_succ, hb1, hb2, Naming.DOTDOT]
    · intro hw
      have hl : G.wd.length = 2 := by rw [hw]; rfl
      rw [hl, hw] at hb
      have : g' "pbyte" G.p = 46 ∧ g' "pbyte" (G.p + 1) = 46 := by
        simpa [bytesAt, List.range_succ, Naming.DOTDOT] using hb
      exact ⟨hl, this⟩
  simp only [k1, k2]

theorem exit_wantsDir {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone wantsDirL 224 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 224 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run wantsDirL m (g1, c1, [])).2.1.pc = wantsDirL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨hT, hwk3⟩ := hJ
  have hrest := t223_three hT hwk3
  obtain ⟨⟨⟨hroot, hstart, hpath, hws, hwl⟩, hI, hs0⟩, hst, hr⟩ := hT
  obtain ⟨hg, hpc', _, hnd, hfr, _⟩ := wantsDir_run g1 c1 hpc0
  rw [wantsDirP_eq] at hg hpc' hnd hfr
  generalize hR : run wantsDirL 6 (g1, c1, []) = R at hg hpc' hnd hfr
  obtain ⟨g', c', t'⟩ := R
  simp only at hg hpc' hnd hfr
  subst hg
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hR (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have fr : ∀ x, x ≠ "pq" → x ≠ "pb" → x ≠ "pd" → x ≠ "nd" → c'.l x = c1.l x := hfr
  have hw' : c'.l "w" = c1.l "w" := fr _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨⟨⟨by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hroot,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hstart,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hpath,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hws,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hwl⟩, hI,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hs0⟩,
      by rw [hw']; exact hst, by rw [fr _ (by decide) (by decide) (by decide) (by decide)]; exact hr⟩,
    hrest, ?_⟩
  rw [hnd, hw', hx, hs0.2.2.2.2.2.1, hro.1, hro.2.1]
  have hsl := Str.after_slash G.rem (Str.comp hI.1).2.2.1
  have : (E.g0 "pbyte" (G.p + G.wd.length) = 47) ↔ G.aw ≠ [] := hsl
  by_cases ha : G.aw ≠ []
  · simp [this.2 ha, ha]
  · have h47 : ¬ E.g0 "pbyte" (G.p + G.wd.length) = 47 := fun h => ha (this.1 h)
    simp [h47, ha]

theorem exit_component {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone componentL 32 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 32 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run componentL m (g1, c1, [])).2.1.pc = componentL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨⟨hroot, hstart, hpath, hws, hwl⟩, hcur, hP, hI⟩ := hJ
  obtain ⟨c1a, c1b, c1c, _⟩ := Str.comp hI.1
  obtain ⟨mm, s1, s2, s3, _⟩ := Str.slashes c1c
  have hp : g1 "ws_p" (c1.l "ws") = G.p := by rw [hx]; exact hP
  obtain ⟨g', c', t', hrun, hpc', _, hspec, hfr, _⟩ := component_run g1 c1 hpc0 G.wd.length mm
    (fun j hj => by rw [hp, hro.1]; exact c1a j hj) (by rw [hp, hro.1]; exact c1b)
    (fun j hj => by rw [hp, hro.1]; exact s1 j hj) (by rw [hp, hro.1]; exact s2)
  rw [componentP_eq] at hrun
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have fr : ∀ x, x ∉ scratch → c'.l x = c1.l x := hfr
  have hfx : Fx K c'.l :=
    ⟨by rw [fr _ (by decide)]; exact hroot, by rw [fr _ (by decide)]; exact hstart,
     by rw [fr _ (by decide)]; exact hpath, by rw [fr _ (by decide)]; exact hws,
     by rw [fr _ (by decide)]; exact hwl⟩
  refine ⟨hfx, by rw [fr _ (by decide)]; exact hcur, hI, ?_⟩
  unfold compSpec at hspec
  rw [hp, hx, hcur, hro.1, hro.2.1] at hspec
  have hnil := Str.nil_iff hI.1
  by_cases hrem : G.rem = []
  · have h0 : E.g0 "pbyte" G.p = 0 := hnil.2 hrem
    simp only [h0, ite_true, hwl, false_and, ite_false, Prod.mk.injEq] at hspec
    exact .inl ⟨hrem, hspec.2⟩
  have h0 : ¬ E.g0 "pbyte" G.p = 0 := fun h => hrem (hnil.1 h)
  simp only [h0, ite_false] at hspec
  by_cases hlong : 255 < G.wd.length
  · simp only [hlong, ite_true, Prod.mk.injEq] at hspec
    exact .inr (.inl ⟨hrem, hlong, hspec.2⟩)
  simp only [hlong, ite_false, hwl, and_false, Prod.mk.injEq] at hspec
  obtain ⟨hg', hwk⟩ := hspec
  refine .inr (.inr ⟨hrem, hlong, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [hwk]
    have : (E.g0 "pbyte" (G.p + G.wd.length + mm) = 0) ↔ G.rest = [] := Str.nil_iff s3
    by_cases hr : G.rest = []
    · simp [this.2 hr, hr]
    · have h' : ¬ E.g0 "pbyte" (G.p + G.wd.length + mm) = 0 := fun h => hr (this.1 h)
      simp [h', hr]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp only [Store.set_def, and_self, ite_true]; exact s3

/-! ## The step -/

theorem ws_other {s : Sys n} {k j : Fin n} (hne : (s.cpu j).l "ws" ≠ K.X) (v : Nat) {G : Gh}
    (hj : j ≠ k) (h : Jg E K G s.g (s.cpu k)) : Jg E K G (step progL s j v).g ((step progL s j v).cpu k) := by
  unfold Jg at h ⊢
  rw [step_cpu_ne (Ne.symm hj), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F]), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F])]
  exact h

/-- The invariant is kept by every step, the walker's own under `Fair`. -/
theorem inv_step (hB : Boot E.W K.root) (hR : InRange E) (hS : Str E.g0 K.path K.s)
    (hA : walkP E.W K.root K.start K.s = K.A) {k : Fin n} {s : Sys n} (h : Inv E K k s) (i : Fin n) (v : Nat)
    (hf : i = k → Fair E s.g (s.cpu k) v) : Inv E K k (step progL s i v) := by
  refine ⟨ro_step h.ro i v, ?_, fun j hj => ?_, ?_⟩
  · rw [show "ws" = F.X from rfl, step_X calm]; exact h.x
  · rw [show "ws" = F.X from rfl, step_X calm]; exact h.inj j hj
  by_cases hik : i = k
  · subst hik
    have hfair := hf rfl
    -- what a reader's last step leaves
    have fin : ∀ {a : Nat} {P : List Instr}, Emb progL a P → P.all (quietI F) = true → jumpsIn P = true →
        In E K a P s i →
        (∀ {G g1 c1 m}, Alone P a F (step progL s i v) i g1 c1 m → c1.pc = 0 → RO E g1 →
          Jp E K G a c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X) →
          c1.l "ws" = K.X → (run P m (g1, c1, [])).2.1.pc = P.length →
          ∃ G', Jg E K G' (step progL s i v).g ((step progL s i v).cpu i)) →
        In E K a P (step progL s i v) i ∨ ∃ G', Jg E K G' (step progL s i v).g ((step progL s i v).cpu i) := by
      intro a P he hq hj hin hexit
      rcases in_self he hq hj hin v with h' | ⟨G, g1, c1, m, h1, h2, h3, h4, h5, h6⟩
      · exact .inl h'
      · exact .inr (hexit h1 h2 h3 h4 h5 h6)
    have r2 := fun hin => fin e_begin q_begin j_begin hin (exit_begin hS)
    have r32 := fun hin => fin e_component q_component j_component hin exit_component
    have r114 := fun hin => fin e_stepKind q_stepKind j_stepKind hin exit_stepKind
    have r224 := fun hin => fin e_wantsDir q_wantsDir j_wantsDir hin exit_wantsDir
    rcases h.j with ⟨G, hJ⟩ | h2 | h32 | h114 | h224
    · by_cases p2 : (s.cpu i).pc = 2
      · rcases r2 (in_enter hJ p2 h.ro h.x (by decide)) with h' | h'
        · exact .inr (.inl h')
        · exact .inl h'
      by_cases p32 : (s.cpu i).pc = 32
      · rcases r32 (in_enter hJ p32 h.ro h.x (by decide)) with h' | h'
        · exact .inr (.inr (.inl h'))
        · exact .inl h'
      by_cases p114 : (s.cpu i).pc = 114
      · rcases r114 (in_enter hJ p114 h.ro h.x (by decide)) with h' | h'
        · exact .inr (.inr (.inr (.inl h')))
        · exact .inl h'
      by_cases p224 : (s.cpu i).pc = 224
      · rcases r224 (in_enter hJ p224 h.ro h.x (by decide)) with h' | h'
        · exact .inr (.inr (.inr (.inr h')))
        · exact .inl h'
      cases hins : progL[(s.cpu i).pc]? with
      | none => rw [step_none hins]; exact .inl ⟨G, hJ⟩
      | some ins =>
        have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
        have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
        obtain ⟨G', hG'⟩ := own hB hR hS hA h.ro hJ hfair hins ⟨p2, p32, p114, p224⟩
        refine .inl ⟨G', ?_⟩
        rw [step_g hins hpl, step_cpu_self hins hpl]; exact hG'
    · rcases r2 h2 with h' | h'
      · exact .inr (.inl h')
      · exact .inl h'
    · rcases r32 h32 with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inl h'
    · rcases r114 h114 with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inl h'
    · rcases r224 h224 with h' | h'
      · exact .inr (.inr (.inr (.inr h')))
      · exact .inl h'
  · have hne := h.inj i hik
    rcases h.j with ⟨G, hJ⟩ | h2 | h32 | h114 | h224
    · exact .inl ⟨G, ws_other hne v hik hJ⟩
    · exact .inr (.inl (in_other h2 hik h.x hne v))
    · exact .inr (.inr (.inl (in_other h32 hik h.x hne v)))
    · exact .inr (.inr (.inr (.inl (in_other h114 hik h.x hne v))))
    · exact .inr (.inr (.inr (.inr (in_other h224 hik h.x hne v))))

/-! ## The theorem -/

/-- Reachable from `s0` by any interleaving, CPU `k`'s lookups and
mount-table reads answered by `E`. -/
inductive ReachF (E : Env) (k : Fin n) (s0 : Sys n) : Sys n → Prop
  | refl : ReachF E k s0 s0
  | next {s : Sys n} (i : Fin n) (v : Nat) : ReachF E k s0 s → (i = k → Fair E s.g (s.cpu k) v) →
      ReachF E k s0 (step prog s i v)

/-- Such a state is reachable. -/
theorem ReachF.reach {E : Env} {k : Fin n} {s0 s : Sys n} (h : ReachF E k s0 s) : Reach prog s0 s := by
  induction h with
  | refl => exact .refl
  | next i v _ _ ih => exact .next i v ih

/-- The walk's result, as `r` and `w`. -/
def Arrived (A : Res) (l : L) : Prop :=
  match A with
  | .ok v => l "r" = 0 ∧ l "w" = v
  | .error e => l "r" = code e

/-- vnode.c's walk arrives where `walkP` says: for a CPU `k` that
starts at the walk's top with a path whose text is `text`, whenever
its walk ends, `r` and `w` are `walkP`'s answer for the root, the
start and the text it was given. -/
theorem walk_arrives (lk : Nat → List Nat → Nat) (ra cv : Nat → Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (hR : InRange ⟨s0.g, lk, ra, cv⟩)
    (hB : Boot (Env.W ⟨s0.g, lk, ra, cv⟩) ((s0.cpu k).l "root"))
    {s : Sys n} (h : ReachF ⟨s0.g, lk, ra, cv⟩ k s0 s) (hend : (s.cpu k).pc = 248) :
    Arrived (walkP (Env.W ⟨s0.g, lk, ra, cv⟩) ((s0.cpu k).l "root") ((s0.cpu k).l "start") text)
      (s.cpu k).l := by
  let E : Env := ⟨s0.g, lk, ra, cv⟩
  let K : Kc := ⟨(s0.cpu k).l "root", (s0.cpu k).l "start", (s0.cpu k).l "path", (s0.cpu k).l "ws", text,
    walkP E.W ((s0.cpu k).l "root") ((s0.cpu k).l "start") text⟩
  have hinv : Inv E K k s := by
    clear hend
    induction h with
    | refl =>
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, hX, .inl ⟨⟨0, [], 0⟩, ?_⟩⟩
      unfold Jg; rw [hpc]; simp only [Jp]
      exact ⟨rfl, rfl, rfl, rfl, hwl⟩
    | next i v _ hf ih =>
      rw [prog_eq]
      exact inv_step (K := K) hB hR hS rfl ih i v hf
  have l1 : beginL.length = 16 := by decide
  have l2 : componentL.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l4 : wantsDirL.length = 7 := by decide
  rcases hinv.j with ⟨G, hJ⟩ | hin | hin | hin | hin
  · unfold Jg at hJ; rw [hend] at hJ; simp only [Jp] at hJ
    exact hJ.2
  · obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt⟩ := hin
    have := hal.pc; omega
  · obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt⟩ := hin
    have := hal.pc; omega
  · obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt⟩ := hin
    have := hal.pc; omega
  · obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt⟩ := hin
    have := hal.pc; omega

/-- And so where the reference kernel's rules say the path names. -/
theorem walk_arrives_names (lk : Nat → List Nat → Nat) (ra cv : Nat → Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (hR : InRange ⟨s0.g, lk, ra, cv⟩)
    (hB : Boot (Env.W ⟨s0.g, lk, ra, cv⟩) ((s0.cpu k).l "root"))
    {s : Sys n} (h : ReachF ⟨s0.g, lk, ra, cv⟩ k s0 s) (hend : (s.cpu k).pc = 248) :
    ∃ A, Names (Env.W ⟨s0.g, lk, ra, cv⟩) ((s0.cpu k).l "root") ((s0.cpu k).l "start") text A ∧
      Arrived A (s.cpu k).l :=
  ⟨_, walk_names hB _ _, walk_arrives lk ra cv s0 k text hpc hwl hS hX hR hB h hend⟩

/-- info: 'Files.Walk.walk_arrives_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_names

end Files.Walk
