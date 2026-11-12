-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_own
import files.mtab_run
import files.vnode_gen

/-!
# files/walk_inv.lean

vnode.c's walk arrives where the path names.

Of files/walk.lean's program, every CPU walking forever, in any
interleaving and with no choice in it: in every state it reaches,
whenever a CPU's walk has ended, its `r` and `w` are what
files/naming.lean's `walkP` says of the path it was given, so, by
`walk_names`, what the reference kernel's rules say the path names,
error for error (`walk_arrives`, `walk_arrives_names`). The tree is
the initramfs's inodes in memory and the lookup files/ifs.lean's; the
mount table is the records in memory and its readers
files/mtab.lean's.

Under what:

* The tree is a tree (`Sib`: each directory's children are a list
  through `next`) and the mount table a list of records (`Chain`),
  and no CPU writes either during the walk: this program has no
  instruction that does (the initramfs is read-only; nothing
  mounts).
* `Boot`, files/naming.lean's hypothesis, of the mount table with
  the readers the program runs. For the table this kernel has it is
  files/mtab_boot.lean's theorem.
* The path's text is a NUL-terminated string in memory no CPU
  writes, and each CPU's walk state is its own (`ws` distinct): the
  program writes neither (`calm`), so the first is a fact of the
  caller's buffer and the second of the stack.
* `want_last` is not zero: the walk to the last component. The
  walk to the parent (`vfs_lookup_parent`) is not stated here.
* Every vnode's lookup is the initramfs's (the one filesystem; the
  call through `ops->lookup` is files/vnode_prims.h's, trusted).

How: files/walk_j.lean's `Jp` at every pc outside the readers of
the text and of the mount table (files/walk_own.lean's steps), and
inside a reader, or the lookup, that
the CPU runs it alone (files/alone.lean) from an entry at which `Jp`
held; at a reader's end its theorem (files/path_run.lean, files/mtab_run.lean)
is `Jp` again (`exit_begin`, `exit_component`, `exit_stepKind`,
`exit_wantsDir`, `exit_rooted1`, `exit_rooted2`, `exit_covering`,
`exit_lookup`).
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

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
  { ro := ["pbyte", "isdir", "mcov", "mroot", "vmnt", "mnext", "mounts", "iparent", "ichild", "inext", "inlen",
           "iname"], pr := ["ws_p", "ws_comp", "ws_len", "ws_end"],
    jk := ["nmout", "nlout"], X := "ws" }

theorem calm : progL.all (calmI F) = true := by decide

theorem q_begin : beginL.all (quietI F) = true := by decide
theorem q_component : componentL.all (quietI F) = true := by decide
theorem q_stepKind : stepKindL.all (quietI F) = true := by decide
theorem q_wantsDir : wantsDirL.all (quietI F) = true := by decide
theorem q_rooted : rootedL.all (quietI F) = true := by decide
theorem q_covering : coveringL.all (quietI F) = true := by decide
theorem q_ifs : Ifs.ifsL.all (quietI F) = true := by decide

theorem e_begin : Emb progL 2 beginL := emb_of_ok (by decide)
theorem e_component : Emb progL 32 componentL := emb_of_ok (by decide)
theorem e_stepKind : Emb progL 114 stepKindL := emb_of_ok (by decide)
theorem e_wantsDir : Emb progL 279 wantsDirL := emb_of_ok (by decide)
theorem e_rooted1 : Emb progL 159 rootedL := emb_of_ok (by decide)
theorem e_rooted2 : Emb progL 183 rootedL := emb_of_ok (by decide)
theorem e_covering : Emb progL 245 coveringL := emb_of_ok (by decide)
theorem e_ifs : Emb progL 194 Ifs.ifsL := emb_of_ok (by decide)

theorem j_begin : jumpsIn beginL = true := by decide
theorem j_component : jumpsIn componentL = true := by decide
theorem j_stepKind : jumpsIn stepKindL = true := by decide
theorem j_wantsDir : jumpsIn wantsDirL = true := by decide
theorem j_rooted : jumpsIn rootedL = true := by decide
theorem j_covering : jumpsIn coveringL = true := by decide
theorem j_ifs : jumpsIn Ifs.ifsL = true := by decide

variable {E : Env} {K : Kc}

/-- CPU `k` is inside the reader `P` at `a`, entered where `Jp` held. -/
def In (E : Env) (K : Kc) (a : Nat) (P : List Instr) (s : Sys n) (k : Fin n) : Prop :=
  ∃ G g1 c1 m, Alone P a F s k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
    Jp E K G a c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X) ∧
    c1.l "ws" = K.X ∧ (run P m (g1, c1, [])).2.1.pc < P.length

/-- Where CPU `k` is in its walk. -/
def Jk (E : Env) (K : Kc) (s : Sys n) (k : Fin n) : Prop :=
  (∃ G, Jg E K G s.g (s.cpu k)) ∨ In E K 2 beginL s k ∨ In E K 32 componentL s k ∨
  In E K 114 stepKindL s k ∨ In E K 279 wantsDirL s k ∨ In E K 159 rootedL s k ∨ In E K 183 rootedL s k ∨
  In E K 245 coveringL s k ∨ In E K 194 Ifs.ifsL s k

structure Inv (E : Env) (K : Kc) (k : Fin n) (s : Sys n) : Prop where
  ro : RO E s.g
  x : (s.cpu k).l "ws" = K.X
  inj : ∀ j, j ≠ k → (s.cpu j).l "ws" ≠ K.X
  j : Jk E K s k

/-! ## A reader, entered, stepped, left -/

theorem ro_step (h : RO E s.g) (j : Fin n) (v : Nat) : RO E (step progL s j v).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h2]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h3]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h4]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h5]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h6]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h7]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h8]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h9]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h10]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h11]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h12]; funext i; exact step_ro calm s j v (by simp [F]) i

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
    (hal : Alone wantsDirL 279 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 279 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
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

/-- The mount table and the tree as the walk's `ra`, `cv` and `lk` see
them: the table a list, each directory's children a list (`kids`),
and the three are files/mtab.lean's and files/ifs.lean's functions of
them. -/
structure Tab (E : Env) (L : List Nat) (kids : Nat → List Nat) : Prop where
  chain : Chain E.g0 (E.g0 "mounts" 0) L
  ra : ∀ d, E.ra d = raOf E.g0 d
  cv : ∀ w, E.cv w = cvOf E.g0 L w
  tree : ∀ d, Ifs.Sib E.g0 (E.g0 "ichild" d) (kids d)
  lk : ∀ d nm, E.lk d nm = Ifs.lkOf E.g0 (kids d) d nm

theorem sib_congr {g g' : Store} (h : g' "inext" = g "inext") :
    ∀ {m : Nat} {L : List Nat}, Ifs.Sib g m L → Ifs.Sib g' m L
  | _, [], hc => hc
  | _, _ :: _, hc => ⟨hc.1, hc.2.1, by rw [h]; exact sib_congr h hc.2.2⟩

theorem nameOf_congr {g g' : Store} (h1 : g' "inlen" = g "inlen") (h2 : g' "iname" = g "iname") (x : Nat) :
    Ifs.nameOf g' x = Ifs.nameOf g x := by
  unfold Ifs.nameOf; rw [h1, h2]

theorem findIn_congr {g g' : Store} (h1 : g' "inlen" = g "inlen") (h2 : g' "iname" = g "iname")
    (nm : List Nat) : ∀ L : List Nat, Ifs.findIn g' L nm = Ifs.findIn g L nm
  | [] => rfl
  | x :: L => by
    unfold Ifs.findIn
    rw [nameOf_congr h1 h2, findIn_congr h1 h2 nm L]

theorem chain_congr {g g' : Store} (h : g' "mnext" = g "mnext") :
    ∀ {m : Nat} {L : List Nat}, Chain g m L → Chain g' m L
  | _, [], hc => hc
  | _, _ :: _, hc => ⟨hc.1, hc.2.1, by rw [h]; exact chain_congr h hc.2.2⟩

theorem cvFind_congr {g g' : Store} (h : g' "mcov" = g "mcov") (w : Nat) :
    ∀ L : List Nat, cvFind g' L w = cvFind g L w
  | [] => rfl
  | x :: L => by simp only [cvFind, h, cvFind_congr h w L]

theorem Sc_frame {G : Gh} {l l' : L} {P C N En : Nat} (h : Sc E K G l P C N En)
    (e : ∀ x, x ≠ "m" → x ≠ "x" → x ≠ "c" → l' x = l x) : Sc E K G l' P C N En := by
  have e1 := e "root" (by decide) (by decide) (by decide)
  have e2 := e "start" (by decide) (by decide) (by decide)
  have e3 := e "path" (by decide) (by decide) (by decide)
  have e4 := e "ws" (by decide) (by decide) (by decide)
  have e5 := e "want_last" (by decide) (by decide) (by decide)
  have e6 := e "wk" (by decide) (by decide) (by decide)
  simpa only [Sc, Fx, e1, e2, e3, e4, e5, e6] using h

theorem Uc_frame {G : Gh} {l l' : L} {P C N En : Nat} (h : Uc E K G l P C N En)
    (e : ∀ x, x ≠ "m" → x ≠ "x" → x ≠ "c" → l' x = l x) : Uc E K G l' P C N En :=
  ⟨⟨Sc_frame h.1.1 e, by rw [e _ (by decide) (by decide) (by decide)]; exact h.1.2.1,
    by rw [e _ (by decide) (by decide) (by decide)]; exact h.1.2.2⟩, h.2⟩

/-- `mount_rooted_at`'s end, at either of its two calls. -/
theorem rooted_end {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {a : Nat} {s : Sys n} {k : Fin n} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone rootedL a F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hx : c1.l "ws" = K.X) (hend : (run rootedL m (g1, c1, [])).2.1.pc = rootedL.length) :
    (s.cpu k).pc = 7 + a ∧ (s.cpu k).l "m" = E.ra (c1.l "dir") ∧
    (∀ x, x ≠ "m" → x ≠ "x" → x ≠ "c" → (s.cpu k).l x = c1.l x) ∧
    s.g "ws_p" K.X = g1 "ws_p" K.X ∧ s.g "ws_comp" K.X = g1 "ws_comp" K.X ∧
    s.g "ws_len" K.X = g1 "ws_len" K.X ∧ s.g "ws_end" K.X = g1 "ws_end" K.X := by
  obtain ⟨hg, hpc', hm, hfr⟩ := rooted_run g1 c1 hpc0
  generalize hR : run rootedL 7 (g1, c1, []) = R at hg hpc' hm hfr
  obtain ⟨g', c', t'⟩ := R
  simp only at hg hpc' hm hfr
  subst hg
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hR (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨by rw [e1, hpc'], ?_, fun x h1 h2 _ => by rw [e2]; exact hfr x h1 h2, w1, w2, w3, w4⟩
  rw [e2, hm, hT.ra]
  simp only [raOf, hro.2.2.2.1, hro.2.2.2.2.1]

theorem exit_rooted1 {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone rootedL 159 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 159 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run rootedL m (g1, c1, [])).2.1.pc = rootedL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨e1, e2, e3, w1, w2, w3, w4⟩ := rooted_end hT hal hpc0 hro hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have hd : (s.cpu k).l "dir" = c1.l "dir" := e3 _ (by decide) (by decide) (by decide)
  exact ⟨Uc_frame hJ.1 e3, .inl ⟨by rw [hd]; exact hJ.2, by rw [e2, hJ.2]⟩⟩

theorem exit_rooted2 {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone rootedL 183 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 183 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run rootedL m (g1, c1, [])).2.1.pc = rootedL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨e1, e2, e3, w1, w2, w3, w4⟩ := rooted_end hT hal hpc0 hro hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have hd : (s.cpu k).l "dir" = c1.l "dir" := e3 _ (by decide) (by decide) (by decide)
  exact ⟨Uc_frame hJ.1 e3, by rw [hd]; exact hJ.2.1, by rw [e2, hJ.2.1]; exact hJ.2.2⟩

theorem exit_covering {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store}
    {c1 : Cpu} {m : Nat} (hal : Alone coveringL 245 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 245 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run coveringL m (g1, c1, [])).2.1.pc = coveringL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨hL183, hw, hr, hv⟩ := hJ
  have hch : Chain g1 (g1 "mounts" 0) L := by
    rw [hro.2.2.2.2.2.2.1]; exact chain_congr hro.2.2.2.2.2.1 hT.chain
  obtain ⟨kk, c', t', hrun, hpc', hm, hfr⟩ := covering_run g1 c1 hpc0 L hch
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have fw : c'.l "w" = c1.l "w" := hfr _ (by decide) (by decide)
  have fr : c'.l "r" = c1.l "r" := hfr _ (by decide) (by decide)
  refine ⟨Sc_frame hL183.1.1.1 (fun x h1 _ h3 => hfr x h1 h3), by rw [fr]; exact hr, ?_, ?_⟩
  · rw [fw]; exact l183_found hL183 hw
  · rw [hm, fw, hv, hT.cv]; simp only [cvOf]; exact cvFind_congr hro.2.2.1 _ L

theorem exit_lookup {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n}
    {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat} (hal : Alone Ifs.ifsL 194 F s k g1 c1 m) (hpc0 : c1.pc = 0)
    (hro : RO E g1)
    (hJ : Jp E K G 194 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run Ifs.ifsL m (g1, c1, [])).2.1.pc = Ifs.ifsL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [Jp] at hJ
  obtain ⟨hLc, hdir⟩ := hJ
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hro.2.2.2.2.2.2.2
  have hsib : Ifs.Sib g1 (g1 "ichild" (c1.l "dir")) (kids (c1.l "dir")) := by
    rw [hi2]; exact sib_congr hi3 (hT.tree _)
  obtain ⟨kk, c', t', hrun, hpc', hw, hfr⟩ := Ifs.ifs_run g1 c1 hpc0 _ hsib
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, Jp]
  have fr : ∀ x, x ≠ "w" → x ≠ "nl" → x ≠ "i" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c'.l x = c1.l x := hfr
  obtain ⟨⟨⟨⟨hroot, hstart, hpath, hws, hwl⟩, hI, hs0⟩, hname, hlen⟩, hrest⟩ := hLc
  refine ⟨⟨⟨⟨⟨by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hroot,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hstart,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpath,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hws,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwl⟩, hI,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0⟩,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hname,
      by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlen⟩, hrest⟩, ?_⟩
  rw [hw, hdir, hname, hlen, hT.lk]
  have hb : Ifs.nameBytes g1 G.p G.wd.length = G.wd := bytes_wd hro hI
  rw [hb]
  unfold Ifs.lkOf
  rw [hi1, findIn_congr hi4 hi5]

/-! ## The step -/

theorem ws_other {s : Sys n} {k j : Fin n} (hne : (s.cpu j).l "ws" ≠ K.X) (v : Nat) {G : Gh}
    (hj : j ≠ k) (h : Jg E K G s.g (s.cpu k)) : Jg E K G (step progL s j v).g ((step progL s j v).cpu k) := by
  unfold Jg at h ⊢
  rw [step_cpu_ne (Ne.symm hj), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F]), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F])]
  exact h

/-- The invariant is kept by every step of every CPU. -/
theorem inv_step (hB : Boot E.W K.root) (hS : Str E.g0 K.path K.s)
    (hA : walkP E.W K.root K.start K.s = K.A) {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids)
    {k : Fin n} {s : Sys n} (h : Inv E K k s) (i : Fin n) (v : Nat) : Inv E K k (step progL s i v) := by
  refine ⟨ro_step h.ro i v, ?_, fun j hj => ?_, ?_⟩
  · rw [show "ws" = F.X from rfl, step_X calm]; exact h.x
  · rw [show "ws" = F.X from rfl, step_X calm]; exact h.inj j hj
  by_cases hik : i = k
  · subst hik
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
    have r279 := fun hin => fin e_wantsDir q_wantsDir j_wantsDir hin exit_wantsDir
    have r159 := fun hin => fin e_rooted1 q_rooted j_rooted hin (exit_rooted1 hT)
    have r183 := fun hin => fin e_rooted2 q_rooted j_rooted hin (exit_rooted2 hT)
    have r245 := fun hin => fin e_covering q_covering j_covering hin (exit_covering hT)
    have r194 := fun hin => fin e_ifs q_ifs j_ifs hin (exit_lookup hT)
    have c2 : ∀ {X : Prop}, (In E K 2 beginL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inl a)) f
    have c32 : ∀ {X : Prop}, (In E K 32 componentL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inl a))) f
    have c114 : ∀ {X : Prop}, (In E K 114 stepKindL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inl a)))) f
    have c279 : ∀ {X : Prop}, (In E K 279 wantsDirL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inl a))))) f
    have c159 : ∀ {X : Prop}, (In E K 159 rootedL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inl a)))))) f
    have c183 : ∀ {X : Prop}, (In E K 183 rootedL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) f
    have c245 : ∀ {X : Prop}, (In E K 245 coveringL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) f
    have c194 : ∀ {X : Prop}, (In E K 194 Ifs.ifsL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a))))))))) f
    have pl : (∃ G', Jg E K G' (step progL s i v).g ((step progL s i v).cpu i)) → Jk E K (step progL s i v) i :=
      fun h' => .inl h'
    rcases h.j with ⟨G, hJ⟩ | h2 | h32 | h114 | h279 | h159 | h183 | h245 | h194
    · by_cases p2 : (s.cpu i).pc = 2
      · exact c2 (r2 (in_enter hJ p2 h.ro h.x (by decide))) pl
      by_cases p32 : (s.cpu i).pc = 32
      · exact c32 (r32 (in_enter hJ p32 h.ro h.x (by decide))) pl
      by_cases p114 : (s.cpu i).pc = 114
      · exact c114 (r114 (in_enter hJ p114 h.ro h.x (by decide))) pl
      by_cases p159 : (s.cpu i).pc = 159
      · exact c159 (r159 (in_enter hJ p159 h.ro h.x (by decide))) pl
      by_cases p183 : (s.cpu i).pc = 183
      · exact c183 (r183 (in_enter hJ p183 h.ro h.x (by decide))) pl
      by_cases p194 : (s.cpu i).pc = 194
      · exact c194 (r194 (in_enter hJ p194 h.ro h.x (by decide))) pl
      by_cases p245 : (s.cpu i).pc = 245
      · exact c245 (r245 (in_enter hJ p245 h.ro h.x (by decide))) pl
      by_cases p279 : (s.cpu i).pc = 279
      · exact c279 (r279 (in_enter hJ p279 h.ro h.x (by decide))) pl
      cases hins : progL[(s.cpu i).pc]? with
      | none => rw [step_none hins]; exact .inl ⟨G, hJ⟩
      | some ins =>
        have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
        have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
        obtain ⟨G', hG'⟩ := own hB hS hA h.ro hJ hins ⟨p2, p32, p114, p159, p183, p194, p245, p279⟩
        refine .inl ⟨G', ?_⟩
        rw [step_g hins hpl, step_cpu_self hins hpl]; exact hG'
    · exact c2 (r2 h2) pl
    · exact c32 (r32 h32) pl
    · exact c114 (r114 h114) pl
    · exact c279 (r279 h279) pl
    · exact c159 (r159 h159) pl
    · exact c183 (r183 h183) pl
    · exact c245 (r245 h245) pl
    · exact c194 (r194 h194) pl
  · have hne := h.inj i hik
    rcases h.j with ⟨G, hJ⟩ | h2 | h32 | h114 | h279 | h159 | h183 | h245 | h194
    · exact .inl ⟨G, ws_other hne v hik hJ⟩
    · exact .inr (.inl (in_other h2 hik h.x hne v))
    · exact .inr (.inr (.inl (in_other h32 hik h.x hne v)))
    · exact .inr (.inr (.inr (.inl (in_other h114 hik h.x hne v))))
    · exact .inr (.inr (.inr (.inr (.inl (in_other h279 hik h.x hne v)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (in_other h159 hik h.x hne v))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (in_other h183 hik h.x hne v)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (in_other h245 hik h.x hne v))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((in_other h194 hik h.x hne v)))))))))

/-! ## The theorem -/

/-- The walk's result, as `r` and `w`. -/
def Arrived (A : Res) (l : L) : Prop :=
  match A with
  | .ok a => l "r" = 0 ∧ l "w" = a
  | .error e => l "r" = code e

/-- The world of a memory: its directories and their children
(`kids`: each directory's, a list), with files/ifs.lean's lookup, and
files/mtab.lean's two readers over the mount table `tab`. -/
def envOf (g : Store) (kids : Nat → List Nat) (tab : List Nat) : Env :=
  ⟨g, fun d nm => Ifs.lkOf g (kids d) d nm, raOf g, cvOf g tab⟩

/-- vnode.c's walk arrives where `walkP` says: for a CPU `k` that
starts at the walk's top with a path whose text is `text`, over a
tree whose directories' children are the lists `kids` and a mount
table that is the list `tab`, in every state the program reaches,
whenever its walk has ended, `r` and `w` are `walkP`'s answer for the
root, the start and the text it was given. -/
theorem walk_arrives (kids : Nat → List Nat) (tab : List Nat) (s0 : Sys n) (k : Fin n) (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab)
    (hB : Boot (envOf s0.g kids tab).W ((s0.cpu k).l "root"))
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 303) :
    Arrived (walkP (envOf s0.g kids tab).W ((s0.cpu k).l "root") ((s0.cpu k).l "start") text) (s.cpu k).l := by
  let E : Env := envOf s0.g kids tab
  let K : Kc := ⟨(s0.cpu k).l "root", (s0.cpu k).l "start", (s0.cpu k).l "path", (s0.cpu k).l "ws", text,
    walkP E.W ((s0.cpu k).l "root") ((s0.cpu k).l "start") text⟩
  have hT : Tab E tab kids := ⟨htab, fun _ => rfl, fun _ => rfl, htree, fun _ _ => rfl⟩
  have hinv : Inv E K k s := by
    clear hend
    induction h with
    | refl =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hX, .inl ⟨⟨0, [], 0⟩, ?_⟩⟩
      unfold Jg; rw [hpc]; simp only [Jp]
      exact ⟨rfl, rfl, rfl, rfl, hwl⟩
    | next i vv _ ih =>
      rw [prog_eq]
      exact inv_step (K := K) hB hS rfl hT ih i vv
  have l1 : beginL.length = 16 := by decide
  have l2 : componentL.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l4 : wantsDirL.length = 7 := by decide
  have l5 : rootedL.length = 7 := by decide
  have l6 : coveringL.length = 11 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases hinv.j with ⟨G, hJ⟩ | hin | hin | hin | hin | hin | hin | hin | hin
  · unfold Jg at hJ; rw [hend] at hJ; simp only [Jp] at hJ
    exact hJ.2
  all_goals
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt⟩ := hin
    have := hal.pc; omega

/-- And so where the reference kernel's rules say the path names. -/
theorem walk_arrives_names (kids : Nat → List Nat) (tab : List Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab)
    (hB : Boot (envOf s0.g kids tab).W ((s0.cpu k).l "root"))
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 303) :
    ∃ A, Names (envOf s0.g kids tab).W ((s0.cpu k).l "root") ((s0.cpu k).l "start") text A ∧
      Arrived A (s.cpu k).l :=
  ⟨_, walk_names hB _ _, walk_arrives kids tab s0 k text hpc hwl hS hX htree htab hB h hend⟩

/-- info: 'Files.Walk.walk_arrives_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_names

end Files.Walk
