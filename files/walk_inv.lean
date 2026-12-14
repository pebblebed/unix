-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_own
import files.mtab_run

/-!
# files/walk_inv.lean

vnode.c's walk, the one that follows symbolic links, arrives where
the path names.

Of files/walk.lean's program, one walk on each CPU, in any
interleaving: in every state it reaches, whenever a CPU's walk has
ended, its `r` and `w` are what files/naming.lean's `walkP` says of
the path it was given and of whether it follows a last link, so, by
`walk_names`, what the reference kernel's rules say the path names,
error for error: ELOOP where a forty-first link would be followed,
ENOENT for a dangling target, ENOTDIR through what is no directory
(`walk_arrives`, `walk_arrives_names`). The tree is the initramfs's
inodes in memory and the lookup files/ifs.lean's; the mount table is
the records in memory and its readers files/mtab.lean's; a link's
text is the string at its vnode's `link`.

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
  writes, and so is each link's text, at the address its vnode's
  `link` word holds (`lt`: the texts as lists; files/initramfs.c's
  link_set writes one, NUL-terminated, before the vnode is reachable
  and never after: trusted); NULL is no link; and whether a vnode is
  a link and where its text is are not written during the walk (the
  program has no instruction that does: `calm`). Each CPU's walk
  state is its own (`ws` distinct): a fact of the stack. The frames
  are the CPU's locals (files/walk.lean).
* `want_last` is not zero: the theorems here are of the walk to the
  last component. The invariant and its steps are of either walk
  (files/walk_j.lean's `Kc.par`; `exit_component` has the arms a walk
  to the parent takes at the path's last component); the walk to the
  parent's theorem (`vfs_lookup_parent`) is files/parent_inv.lean's.
* Every vnode's lookup is the initramfs's (the one filesystem; the
  call through `ops->lookup` is files/vnode_prims.h's, trusted).

What is not here: that the walk ends. The theorem is of a walk that
has ended (`hend`). The walk as a function of the texts ends, and in
how many turns of its loop (files/naming.lean: `walkL`'s definition,
`walkT_le`); that this program takes a bounded number of steps is not
proved (the lookup's loop over a directory and the mount readers'
have no bound stated either).

How: files/walk_j.lean's `Jp` at every pc outside the readers of
the texts and of the mount table (files/walk_own.lean's steps), and
inside a reader, or the lookup, that the CPU runs it alone
(files/alone.lean) from an entry at which `Jp` held; at a reader's
end its theorem (files/path_run.lean, files/mtab_run.lean;
files/walk_last.lean for `path_component` as the walk calls it) is
`Jp` again (`exit_begin1`, `exit_begin2`, `exit_component`,
`exit_stepKind`, `exit_rooted1`, `exit_rooted2`, `exit_covering`,
`exit_lookup`). `path_begin` is run twice over: on the path, and in
`walk_push` on each link's text.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

variable {n : Nat}

/-- The text of every call in a statement, its body's calls after it. -/
def callsOf : Stmt → List String
  | .seq a b => callsOf a ++ callsOf b
  | .ite _ t e => callsOf t ++ callsOf e
  | .«while» _ b => callsOf b
  | .call txt b => txt :: callsOf b
  | .ghost b => callsOf b
  | .block b => callsOf b
  | _ => []

/-- The calls of the walk, each with how its arguments reach the body
`relink` gives it. `same_text` cannot see this: a call prints as its
text, a string, and its body is not printed; and a body shares its
caller's locals, so an argument that is not the callee's parameter
under the same name has to be bound by `relink`, by hand. The list is
here so that a call whose text changes, an argument among it, fails
the build until its binding is read again (PLAN.md, g6, the walk's:
`path_component`'s third argument was read as `want_last` until
then).

* `walk_init(&wf, umount)`, `walk_drop(&wf)`, `walk_pop(wf, &ws)`,
  `walk_wants_dir(wf, cur)`, `walk_link(wf, &ws, w, wk, follow)`,
  `walk_push(wf, &ws, w)`: files/walk.lean's bodies, which read the
  frames' locals and `ws`, `cur`, `w`, `wk`, `follow` by those names.
  The `umount` argument only controls expiry marks, outside this model.
  `walk_push`'s `path_begin(ws, w->link)` loads `path` from the
  link's text address first.
* `path_begin(&ws, path)`, `step_kind(dir, name, len, root)`,
  `mount_rooted_at(dir)`, `mount_up(m, dir)`, `mount_down(m, w)`,
  `vnode_lookup(dir, name, len, &w)`: each argument is the callee's
  parameter of the same name.
* `path_component(&ws, cur, walk_last(wf, want_last), name,
  namelen)`: the third is an expression, bound by
  files/walk_last.lean's `wlS`; `name` and `namelen` are the callee's
  `nmout` and `nlout`, under which the program has them from its
  first instruction (the walk's `name` is `vfs_step`'s parameter
  too).
* `vfs_step(dir, ws.comp, ws.len, root, &w)`: `name` and `len` are
  loaded from the walk state before the body, and the count of links
  is kept over it.
* `mount_covering(w)`: the callee's `v` is assigned `w`.
* `vnode_get(...)`, `vnode_put(...)`, `*out = ...`: the statement
  itself, on the local named (`vnode_get(x)` is inside a crossing,
  on the word it loaded). -/
theorem walk_calls : (callsOf Vn.walkLS).eraseDups =
    ["walk_init(&wf, umount)", "r = vfs_walk_run(start, root, path, want_last, follow, &wf, out, name, namelen)",
     "wk = path_begin(&ws, path)", "vnode_put(cur)", "vnode_get(root)",
     "wk = path_component(&ws, cur, walk_last(wf, want_last), name, namelen)", "lnk = walk_pop(wf, &ws)",
     "nd = walk_wants_dir(wf, cur)", "*out = cur", "vnode_put(lnk)", "dir = vnode_get(cur)",
     "r = vfs_step(dir, ws.comp, ws.len, root, &w)", "sk = step_kind(dir, name, len, root)", "vnode_put(dir)",
     "*out = dir", "m = mount_rooted_at(dir)", "c = mount_up(m, dir)", "vnode_get(x)",
     "r = vnode_lookup(dir, name, len, &w)", "m = mount_covering(w)", "c = mount_down(m, w)", "vnode_put(w)",
     "*out = w", "fol = walk_link(wf, &ws, w, wk, follow)", "wk = walk_push(wf, &ws, w)",
     "lnk = walk_drop(&wf)"] := by
  decide +kernel

/-- What a reader of the text reads and writes. -/
def F : Foot :=
  { ro := ["pbyte", "isdir", "mcov", "mroot", "vmnt", "mnext", "mounts", "iparent", "ichild", "inext", "inlen",
           "iname", "islnk", "vlink"], pr := ["ws_p", "ws_comp", "ws_len", "ws_end"],
    jk := ["nmout", "nlout"], X := "ws" }

theorem calm : progL.all (calmI F) = true := by decide

theorem q_begin : beginL.all (quietI F) = true := by decide
theorem q_component : componentW.all (quietI F) = true := by decide
theorem q_stepKind : stepKindL.all (quietI F) = true := by decide
theorem q_rooted : rootedL.all (quietI F) = true := by decide
theorem q_covering : coveringL.all (quietI F) = true := by decide
theorem q_ifs : Ifs.ifsL.all (quietI F) = true := by decide

theorem e_begin1 : Emb progL 6 beginL := emb_of_ok (by decide)
theorem e_begin2 : Emb progL 426 beginL := emb_of_ok (by decide)
theorem e_component : Emb progL 36 componentW := emb_of_ok (by decide)
theorem e_stepKind : Emb progL 170 stepKindL := emb_of_ok (by decide)
theorem e_rooted1 : Emb progL 215 rootedL := emb_of_ok (by decide)
theorem e_rooted2 : Emb progL 253 rootedL := emb_of_ok (by decide)
theorem e_covering : Emb progL 315 coveringL := emb_of_ok (by decide)
theorem e_ifs : Emb progL 264 Ifs.ifsL := emb_of_ok (by decide)

theorem j_begin : jumpsIn beginL = true := by decide
theorem j_component : jumpsIn componentW = true := by decide
theorem j_stepKind : jumpsIn stepKindL = true := by decide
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
  (∃ G, Jg E K G s.g (s.cpu k)) ∨ In E K 6 beginL s k ∨ In E K 426 beginL s k ∨ In E K 36 componentW s k ∨
  In E K 170 stepKindL s k ∨ In E K 215 rootedL s k ∨ In E K 253 rootedL s k ∨
  In E K 315 coveringL s k ∨ In E K 264 Ifs.ifsL s k

structure Inv (E : Env) (K : Kc) (k : Fin n) (s : Sys n) : Prop where
  ro : RO E s.g
  x : (s.cpu k).l "ws" = K.X
  inj : ∀ j, j ≠ k → (s.cpu j).l "ws" ≠ K.X
  j : Jk E K s k

/-! ## A reader, entered, stepped, left -/

theorem ro_step {s : Sys n} (h : RO E s.g) (j : Fin n) (v : Nat) : RO E (step progL s j v).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [← h13]; funext i; exact step_ro calm s j v (by simp [F]) i
  · rw [← h14]; funext i; exact step_ro calm s j v (by simp [F]) i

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

/-- A reader's frame, as a function of the locals a predicate reads. -/
theorem fr3 {l l' : L} {a b c : String} (hfr : ∀ x, x ≠ a → x ≠ b → x ≠ c → l' x = l x) (xs : List String)
    (ha : a ∉ xs) (hb : b ∉ xs) (hc : c ∉ xs) : ∀ x, x ∈ xs → l' x = l x :=
  fun x hx => hfr x (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx)) (fun e => hc (e ▸ hx))

/-- `path_begin`'s end, of the path and of a link's text. -/
theorem begin_end {a : Nat} {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone beginL a F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1) (hJ : Be E K G c1.l)
    (hx : c1.l "ws" = K.X) (hend : (run beginL m (g1, c1, [])).2.1.pc = beginL.length) :
    (s.cpu k).pc = 16 + a ∧ B18 E K G (s.cpu k).l (s.g "ws_p" K.X) := by
  obtain ⟨hf, hcur, hfw, hdir, hnl, hpath, hstr, hia⟩ := hJ
  obtain ⟨kk, h1, h2, h3, h4⟩ := Str.slashes hstr
  obtain ⟨c', t', hrun, hpc', _, hwk, hfr, _⟩ := begin_run g1 c1 hpc0 kk
    (fun j hj => by rw [hpath, hro.1]; exact h1 j hj) (by rw [hpath, hro.1]; exact h2)
  rw [beginP_eq] at hrun
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, _, _, _⟩ := agree_ws e3
  have fr : ∀ x, x ≠ "pq" → x ≠ "pb" → x ≠ "wk" → c'.l x = c1.l x := hfr
  refine ⟨by rw [e1, hpc'], ?_⟩
  rw [e2, w1]
  refine ⟨⟨⟨by rw [fr _ (by decide) (by decide) (by decide)]; exact hf.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hf.2.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hf.2.2.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hf.2.2.2.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hf.2.2.2.2⟩,
    ⟨by rw [fr _ (by decide) (by decide) (by decide)]; exact hfw.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hfw.2.1,
      by rw [fr _ (by decide) (by decide) (by decide)]; exact hfw.2.2.1, hfw.2.2.2⟩,
    by rw [fr _ (by decide) (by decide) (by decide)]; exact hdir,
    by rw [fr _ (by decide) (by decide) (by decide)]; exact hnl, ?_, hia⟩,
    by rw [fr _ (by decide) (by decide) (by decide)]; exact hcur, ?_⟩
  · simpa [Store.set_def, hx, hpath] using h3
  · rw [hwk]
    by_cases hk : kk = 0
    · exact .inl ⟨by simp [hk], h4.1 hk⟩
    · refine .inr ⟨by simp [hk], ?_⟩
      exact Classical.byContradiction (fun hn => hk (h4.2 hn))

theorem exit_begin1 {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone beginL 6 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 6 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run beginL m (g1, c1, [])).2.1.pc = beginL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp6] at hJ
  obtain ⟨e, hb⟩ := begin_end hal hpc0 hro hJ hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e]
  simp only [Nat.reduceAdd, jp22]
  exact hb

theorem exit_begin2 {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone beginL 426 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 426 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run beginL m (g1, c1, [])).2.1.pc = beginL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp426] at hJ
  obtain ⟨e, hb⟩ := begin_end hal hpc0 hro hJ hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e]
  simp only [Nat.reduceAdd, jp442]
  exact hb

theorem exit_stepKind {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone stepKindL 170 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 170 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run stepKindL m (g1, c1, [])).2.1.pc = stepKindL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp170] at hJ
  obtain ⟨hSn, hdir⟩ := hJ
  have hroot : c1.l "root" = K.root := (sc_fx hSn.1).1
  have hI := sc_it hSn.1
  have hname := hSn.2.1
  have hlen := hSn.2.2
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
  simp only [Nat.reduceAdd, jp196]
  have fr : ∀ x, x ≠ "sk" → x ≠ "pd" → x ≠ "pb" → c'.l x = c1.l x := hfr
  have hb : bytesAt g' G.p G.wd.length = G.wd := bytes_wd hro hI
  refine ⟨sn_frame hSn (fr3 fr _ (by decide) (by decide) (by decide)),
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

/-- `path_component`'s end, as files/walk_last.lean's theorem has it
of the entry: the CPU past the call, its locals but the reader's own
as they were, and memory and `wk` what `compSpec` says for the
component at the cursor and the `mm` slashes after it, with
`walk_last(wf, want_last)` for `want_last`. -/
theorem comp_exit {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone componentW 36 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : H31 E K G c1.l (g1 "ws_p" K.X)) (hx : c1.l "ws" = K.X)
    (hend : (run componentW m (g1, c1, [])).2.1.pc = componentW.length) :
    ∃ mm g', (run componentW m (g1, c1, [])).1 = g' ∧ (s.cpu k).pc = 84 ∧
      (∀ x, x ∉ scratch → (s.cpu k).l x = c1.l x) ∧ Agree F K.X s.g g' ∧
      Str E.g0 (G.p + G.wd.length + mm) G.rest ∧
      (g', (s.cpu k).l "wk") = compSpec g1 K.X G.cur
        (if c1.l "want_last" = 0 ∧ c1.l "wfd" = 0 then 0 else 1) (c1.l "nmout") (c1.l "nlout") G.wd.length mm := by
  obtain ⟨hHc, _, hP⟩ := hJ
  have hcur : c1.l "cur" = G.cur := hHc.1.2.1
  have hI := hd_it hHc.1
  obtain ⟨c1a, c1b, c1c, _⟩ := Str.comp hI.1
  obtain ⟨mm, s1, s2, s3, _⟩ := Str.slashes c1c
  have hp : g1 "ws_p" (c1.l "ws") = G.p := by rw [hx]; exact hP
  obtain ⟨g', c', t', hrun, hpc', hspec, hfr⟩ := componentW_run g1 c1 hpc0 G.wd.length mm
    (fun j hj => by rw [hp, hro.1]; exact c1a j hj) (by rw [hp, hro.1]; exact c1b)
    (fun j hj => by rw [hp, hro.1]; exact s1 j hj) (by rw [hp, hro.1]; exact s2)
  have hl : componentW.length = 48 := by decide
  have hstop : run componentW m (g1, c1, []) = (g', c', t') :=
    (run_stop (by rw [hend]; rfl) (by rw [hrun, hpc']; rfl)).trans hrun
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  refine ⟨mm, g', by rw [hstop], by rw [e1, hpc'], fun x hx' => by rw [e2]; exact hfr x hx', e3, s3, ?_⟩
  rw [e2, hspec, hx, hcur]

theorem exit_component {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone componentW 36 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 36 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run componentW m (g1, c1, [])).2.1.pc = componentW.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp36] at hJ
  obtain ⟨mm, g', _, e1, fr, e3, s3, hspec⟩ := comp_exit hal hpc0 hro hJ hx hend
  obtain ⟨hHc, hnl, hP⟩ := hJ
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  have hfx := hd_fx hHc.1
  have hI := hd_it hHc.1
  have hwfd : c1.l "wfd" = G.stk.length := (hd_fw hHc.1).1
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, w1, w2, w3, w4]
  simp only [jp84]
  have hsc : ∀ x ∈ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir"],
      x ∉ scratch := by decide
  refine ⟨hc_frame hHc (fun x hx' => fr x (hsc x hx')), by rw [fr _ (by decide)]; exact hnl, ?_⟩
  unfold compSpec at hspec
  rw [hP, hro.1, hro.2.1] at hspec
  have hnil := Str.nil_iff hI.1
  by_cases hrem : G.rem = []
  · have h0 : E.g0 "pbyte" G.p = 0 := hnil.2 hrem
    simp only [h0, ite_true, Prod.mk.injEq] at hspec
    exact .inl ⟨.inl hrem, hspec.2⟩
  have h0 : ¬ E.g0 "pbyte" G.p = 0 := fun h => hrem (hnil.1 h)
  simp only [h0, ite_false] at hspec
  by_cases hlong : 255 < G.wd.length
  · simp only [hlong, ite_true, Prod.mk.injEq] at hspec
    have ha := a_long hI hrem hlong
    refine .inr (.inl ⟨hrem, ?_⟩)
    by_cases hd : E.g0 "isdir" G.cur ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at ha hspec; exact .inl ⟨hspec.2, ha⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at ha hspec; exact .inr ⟨hspec.2, ha⟩
  simp only [hlong, ite_false] at hspec
  have hrest : (E.g0 "pbyte" (G.p + G.wd.length + mm) = 0) ↔ G.rest = [] := Str.nil_iff s3
  have hflag : (if c1.l "want_last" = 0 ∧ c1.l "wfd" = 0 then 0 else 1) = 0 ↔ (K.par = true ∧ G.stk = []) := by
    have h1 := hfx.2.2.2.1
    constructor
    · intro h
      by_cases hc : c1.l "want_last" = 0 ∧ c1.l "wfd" = 0
      · exact ⟨h1.2 hc.1, List.length_eq_zero_iff.1 (by rw [← hwfd]; exact hc.2)⟩
      · simp [hc] at h
    · intro h
      have : c1.l "want_last" = 0 ∧ c1.l "wfd" = 0 := ⟨h1.1 h.1, by rw [hwfd, h.2]; rfl⟩
      simp [this]
  by_cases hT : G.rest = [] ∧ K.par = true ∧ G.stk = []
  · -- the walk to the parent at the path's last component
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hrest.2 hT.1, hflag.2 hT.2⟩)] at hspec
    have e := hI.2
    have ht : G.texts = [] := by simp [Gh.texts, hT.2.2]
    rw [ht, hT.2.1, walkZ_last _ _ _ _ _ _ hrem hlong hT.1] at e
    by_cases hd : E.g0 "isdir" G.cur = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at hspec
      refine .inr (.inl ⟨hrem, .inr ⟨(Prod.mk.inj hspec).2, ?_⟩⟩)
      rw [← (Prod.mk.inj e).1]; simp [isdir_true, hd]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hspec
      exact .inl ⟨.inr ⟨hrem, hlong, hT.2.1, hT.2.2, hT.1, hd⟩, (Prod.mk.inj hspec).2⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun x => hT ⟨hrest.1 x.1, hflag.1 x.2⟩))] at hspec
  obtain ⟨hg', hwk⟩ := Prod.mk.inj hspec
  refine .inr (.inr ⟨⟨hrem, fun x => hT ⟨x.2.2, x.1, x.2.1⟩⟩, hlong, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [hwk]
    by_cases hr : G.rest = []
    · simp [hrest.2 hr, hr]
    · have h' : ¬ E.g0 "pbyte" (G.p + G.wd.length + mm) = 0 := fun h => hr (hrest.1 h)
      simp [h', hr]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp [Store.set_def]
  · rw [hg']; simp only [Store.set_def, and_self, ite_true]; exact s3

/-- The tree as the walk's `lk` sees it: each directory's children a
list (`kids`), and `lk` files/ifs.lean's function of them. -/
structure Tree (E : Env) (kids : Nat → List Nat) : Prop where
  tree : ∀ d, Ifs.Sib E.g0 (E.g0 "ichild" d) (kids d)
  lk : ∀ d nm, E.lk d nm = Ifs.lkOf E.g0 (kids d) d nm

/-- The mount table and the tree as the walk's `ra`, `cv` and `lk` see
them: the table a list, each directory's children a list (`kids`),
and the three are files/mtab.lean's and files/ifs.lean's functions of
them. The tree's half is `Tree`, which is all the lookup's end needs
(files/walk_env.lean has the table's half from the run instead). -/
structure Tab (E : Env) (L : List Nat) (kids : Nat → List Nat) : Prop extends Tree E kids where
  chain : Chain E.g0 (E.g0 "mounts" 0) L
  ra : ∀ d, E.ra d = raOf E.g0 d
  cv : ∀ w, E.cv w = cvOf E.g0 L w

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
    {m : Nat} (hal : Alone rootedL 215 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 215 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run rootedL m (g1, c1, [])).2.1.pc = rootedL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp215] at hJ
  obtain ⟨e1, e2, e3, w1, w2, w3, w4⟩ := rooted_end hT hal hpc0 hro hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, jp222]
  have hd : (s.cpu k).l "dir" = c1.l "dir" := e3 _ (by decide) (by decide) (by decide)
  exact ⟨⟨sn_frame hJ.1.1 (fr3 e3 _ (by decide) (by decide) (by decide)), hJ.1.2⟩,
    .inl ⟨by rw [hd]; exact hJ.2, fun hm => by rw [← hJ.2, ← e2]; exact hm⟩, fun _ _ => by rw [e2, hd]⟩

theorem exit_rooted2 {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store} {c1 : Cpu}
    {m : Nat} (hal : Alone rootedL 253 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 253 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run rootedL m (g1, c1, [])).2.1.pc = rootedL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp253] at hJ
  obtain ⟨e1, e2, e3, w1, w2, w3, w4⟩ := rooted_end hT hal hpc0 hro hx hend
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, jp260]
  have hd : (s.cpu k).l "dir" = c1.l "dir" := e3 _ (by decide) (by decide) (by decide)
  exact ⟨⟨sn_frame hJ.1.1 (fr3 e3 _ (by decide) (by decide) (by decide)), hJ.1.2⟩, by rw [hd]; exact hJ.2.1,
    fun _ => hJ.2.2, fun _ _ => by rw [e2, hd]⟩

theorem exit_covering {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) {s : Sys n} {k : Fin n} {G : Gh} {g1 : Store}
    {c1 : Cpu} {m : Nat} (hal : Alone coveringL 315 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : Jp E K G 315 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run coveringL m (g1, c1, [])).2.1.pc = coveringL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp315] at hJ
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
  simp only [Nat.reduceAdd, jp326]
  have fw : c'.l "w" = c1.l "w" := hfr _ (by decide) (by decide)
  have fr : c'.l "r" = c1.l "r" := hfr _ (by decide) (by decide)
  have hmv : c'.l "m" = E.cv (c'.l "w") := by
    rw [hm, fw, hv, hT.cv]; simp only [cvOf]; exact cvFind_congr hro.2.2.1 _ L
  refine ⟨⟨sc_frame hL183.1.1.1 (fun x hx' => hfr x (by rintro rfl; revert hx'; decide)
    (by rintro rfl; revert hx'; decide)), by rw [fr]; exact hr, ?_⟩, fun h0 => by rw [← hmv]; exact h0,
    fun _ => hmv⟩
  rw [fw]; exact l183_found hL183 hw

theorem exit_lookup {kids : Nat → List Nat} (hT : Tree E kids) {s : Sys n} {k : Fin n}
    {G : Gh} {g1 : Store} {c1 : Cpu} {m : Nat} (hal : Alone Ifs.ifsL 264 F s k g1 c1 m) (hpc0 : c1.pc = 0)
    (hro : RO E g1)
    (hJ : Jp E K G 264 c1.l (g1 "ws_p" K.X) (g1 "ws_comp" K.X) (g1 "ws_len" K.X) (g1 "ws_end" K.X))
    (hx : c1.l "ws" = K.X) (hend : (run Ifs.ifsL m (g1, c1, [])).2.1.pc = Ifs.ifsL.length) :
    ∃ G', Jg E K G' s.g (s.cpu k) := by
  simp only [jp264] at hJ
  obtain ⟨hLc, hdir⟩ := hJ
  obtain ⟨hi1, hi2, hi3, hi4, hi5, _⟩ := hro.2.2.2.2.2.2.2
  have hsib : Ifs.Sib g1 (g1 "ichild" (c1.l "dir")) (kids (c1.l "dir")) := by
    rw [hi2]; exact sib_congr hi3 (hT.tree _)
  obtain ⟨kk, c', t', hrun, hpc', hw, hfr⟩ := Ifs.ifs_run g1 c1 hpc0 _ hsib
  obtain ⟨e1, e2, e3⟩ := hal.exit (by rw [hend]; rfl) hrun (by rw [hpc']; rfl)
  rw [show c1.l F.X = K.X from hx] at e3
  obtain ⟨w1, w2, w3, w4⟩ := agree_ws e3
  refine ⟨G, ?_⟩
  unfold Jg
  rw [e1, hpc', e2, w1, w2, w3, w4]
  simp only [Nat.reduceAdd, jp297]
  have fr : ∀ x, x ≠ "w" → x ≠ "nl" → x ≠ "i" → x ≠ "a" → x ≠ "b" → x ≠ "ok" → c'.l x = c1.l x := hfr
  have hI := sc_it hLc.1.1
  have hname := hLc.1.2.1
  have hlen := hLc.1.2.2
  refine ⟨⟨sn_frame hLc.1 (fun x hx' => fr x (by rintro rfl; revert hx'; decide)
    (by rintro rfl; revert hx'; decide) (by rintro rfl; revert hx'; decide) (by rintro rfl; revert hx'; decide)
    (by rintro rfl; revert hx'; decide) (by rintro rfl; revert hx'; decide)), hLc.2⟩, ?_⟩
  rw [hw, hdir, hname, hlen, hT.lk]
  have hb : Ifs.nameBytes g1 G.p G.wd.length = G.wd := bytes_wd hro hI
  rw [hb]
  unfold Ifs.lkOf
  rw [hi1, findIn_congr hi4 hi5]

/-! ## The crossings' second looks -/

theorem i233 : progL[233]? = some (.load "r0" (Ref.at "mroot" (.var "m"))) := by decide
theorem i337 : progL[337]? = some (.load "c0" (Ref.at "mcov" (.var "m"))) := by decide

/-- The second look's load in `mount_up`, given that the world
answers `mount_rooted_at(dir)` as the look says: the record, if its
root is `dir` now, and NULL if not. This file has it of the table
that does not change (`see233`), files/walk_env.lean of a world that
sees the reading. -/
theorem nx233 {g : Store} {c : Cpu} {v : Nat} {G : Gh} (hpc : c.pc = 233) (hJ : Jg E K G g c)
    (hsee : E.ra (c.l "dir") = (if g "mroot" (c.l "m") = c.l "dir" then c.l "m" else 0)) :
    Nx E K g c v (.load "r0" (Ref.at "mroot" (.var "m"))) := by
  unfold Jg at hJ; rw [hpc] at hJ; simp only [jp233] at hJ
  refine ⟨G, ?_⟩
  simp only [Jg, execInstr, hpc, Nat.reduceAdd, jp234]
  exact look_up hJ.1 hJ.2 _ hsee

/-- The same in `mount_down`, of `mount_covering(w)`. -/
theorem nx337 {g : Store} {c : Cpu} {v : Nat} {G : Gh} (hpc : c.pc = 337) (hJ : Jg E K G g c)
    (hsee : E.cv (c.l "w") = (if g "mcov" (c.l "m") = c.l "w" then c.l "m" else 0)) :
    Nx E K g c v (.load "c0" (Ref.at "mcov" (.var "m"))) := by
  unfold Jg at hJ; rw [hpc] at hJ; simp only [jp337] at hJ
  refine ⟨G, ?_⟩
  simp only [Jg, execInstr, hpc, Nat.reduceAdd, jp338]
  exact look_down hJ.1 hJ.2 _ hsee

theorem cvFind_cov {g : Store} {w : Nat} : ∀ L : List Nat, cvFind g L w ≠ 0 → g "mcov" (cvFind g L w) = w
  | [], h => absurd rfl h
  | x :: L, h => by
    unfold cvFind at h ⊢
    split
    · assumption
    · rename_i hx; simp only [hx, ↓reduceIte] at h; exact cvFind_cov L h

/-- In a table that does not change the record the reader answered
is still `dir`'s: the look passes. -/
theorem see233 {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) (hfix : K.fix = true) {g : Store}
    {c : Cpu} {G : Gh} (hro : RO E g) (hpc : c.pc = 233) (hJ : Jg E K G g c) :
    E.ra (c.l "dir") = (if g "mroot" (c.l "m") = c.l "dir" then c.l "m" else 0) := by
  unfold Jg at hJ; rw [hpc] at hJ; simp only [jp233] at hJ
  obtain ⟨⟨_, hm, _, hf⟩, _⟩ := hJ
  have e := hf hfix
  have hr : E.g0 "mroot" (c.l "m") = c.l "dir" := by
    have h1 := hT.ra (c.l "dir")
    rw [← e] at h1
    unfold raOf at h1
    split at h1
    · rename_i h; rw [h1]; exact h.2
    · exact absurd h1 hm
  rw [hro.2.2.2.1, hr]
  simp only [↓reduceIte]; exact e.symm

/-- And the record still covers `w`. -/
theorem see337 {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids) (hfix : K.fix = true) {g : Store}
    {c : Cpu} {G : Gh} (hro : RO E g) (hpc : c.pc = 337) (hJ : Jg E K G g c) :
    E.cv (c.l "w") = (if g "mcov" (c.l "m") = c.l "w" then c.l "m" else 0) := by
  unfold Jg at hJ; rw [hpc] at hJ; simp only [jp337] at hJ
  obtain ⟨⟨_, hm, hf⟩, _⟩ := hJ
  have e := hf hfix
  have hr : E.g0 "mcov" (c.l "m") = c.l "w" := by
    have h1 := hT.cv (c.l "w")
    rw [← e] at h1
    rw [h1]; unfold cvOf
    exact cvFind_cov L (by rw [← cvOf, ← h1]; exact hm)
  rw [hro.2.2.1, hr]
  simp only [↓reduceIte]; exact e.symm

/-! ## The step -/

theorem ws_other {s : Sys n} {k j : Fin n} (hne : (s.cpu j).l "ws" ≠ K.X) (v : Nat) {G : Gh}
    (hj : j ≠ k) (h : Jg E K G s.g (s.cpu k)) : Jg E K G (step progL s j v).g ((step progL s j v).cpu k) := by
  unfold Jg at h ⊢
  rw [step_cpu_ne (Ne.symm hj), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F]), step_pr_other calm s j v (F := F) hne (by simp [F]),
    step_pr_other calm s j v (F := F) hne (by simp [F])]
  exact h

/-- The invariant is kept by every step of every CPU. -/
theorem inv_step (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) {L : List Nat} {kids : Nat → List Nat} (hT : Tab E L kids)
    (hfix : K.fix = true) {k : Fin n} {s : Sys n} (h : Inv E K k s) (i : Fin n) (v : Nat) :
    Inv E K k (step progL s i v) := by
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
    have pl : (∃ G', Jg E K G' (step progL s i v).g ((step progL s i v).cpu i)) → Jk E K (step progL s i v) i :=
      fun h' => .inl h'
    have r6 := fun hin => fin e_begin1 q_begin j_begin hin exit_begin1
    have c6 : ∀ {X : Prop}, (In E K 6 beginL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inl a)) f
    have r426 := fun hin => fin e_begin2 q_begin j_begin hin exit_begin2
    have c426 : ∀ {X : Prop}, (In E K 426 beginL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inl a))) f
    have r36 := fun hin => fin e_component q_component j_component hin exit_component
    have c36 : ∀ {X : Prop}, (In E K 36 componentW (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inl a)))) f
    have r170 := fun hin => fin e_stepKind q_stepKind j_stepKind hin exit_stepKind
    have c170 : ∀ {X : Prop}, (In E K 170 stepKindL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inl a))))) f
    have r215 := fun hin => fin e_rooted1 q_rooted j_rooted hin (exit_rooted1 hT)
    have c215 : ∀ {X : Prop}, (In E K 215 rootedL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inl a)))))) f
    have r253 := fun hin => fin e_rooted2 q_rooted j_rooted hin (exit_rooted2 hT)
    have c253 : ∀ {X : Prop}, (In E K 253 rootedL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) f
    have r315 := fun hin => fin e_covering q_covering j_covering hin (exit_covering hT)
    have c315 : ∀ {X : Prop}, (In E K 315 coveringL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) f
    have r264 := fun hin => fin e_ifs q_ifs j_ifs hin (exit_lookup hT.toTree)
    have c264 : ∀ {X : Prop}, (In E K 264 Ifs.ifsL (step progL s i v) i ∨ X) →
        (X → Jk E K (step progL s i v) i) → Jk E K (step progL s i v) i :=
      fun h' f => h'.elim (fun a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))) f
    rcases h.j with ⟨G, hJ⟩ | h6 | h426 | h36 | h170 | h215 | h253 | h315 | h264
    · by_cases p6 : (s.cpu i).pc = 6
      · exact c6 (r6 (in_enter hJ p6 h.ro h.x (by decide))) pl
      by_cases p36 : (s.cpu i).pc = 36
      · exact c36 (r36 (in_enter hJ p36 h.ro h.x (by decide))) pl
      by_cases p170 : (s.cpu i).pc = 170
      · exact c170 (r170 (in_enter hJ p170 h.ro h.x (by decide))) pl
      by_cases p215 : (s.cpu i).pc = 215
      · exact c215 (r215 (in_enter hJ p215 h.ro h.x (by decide))) pl
      by_cases p233 : (s.cpu i).pc = 233
      · have hins := i233
        rw [← p233] at hins
        obtain ⟨G', hG'⟩ := nx233 (v := v) p233 hJ (see233 hT hfix h.ro p233 hJ)
        refine .inl ⟨G', ?_⟩
        rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
      by_cases p337 : (s.cpu i).pc = 337
      · have hins := i337
        rw [← p337] at hins
        obtain ⟨G', hG'⟩ := nx337 (v := v) p337 hJ (see337 hT hfix h.ro p337 hJ)
        refine .inl ⟨G', ?_⟩
        rw [step_g hins rfl, step_cpu_self hins rfl]; exact hG'
      by_cases p253 : (s.cpu i).pc = 253
      · exact c253 (r253 (in_enter hJ p253 h.ro h.x (by decide))) pl
      by_cases p264 : (s.cpu i).pc = 264
      · exact c264 (r264 (in_enter hJ p264 h.ro h.x (by decide))) pl
      by_cases p315 : (s.cpu i).pc = 315
      · exact c315 (r315 (in_enter hJ p315 h.ro h.x (by decide))) pl
      by_cases p426 : (s.cpu i).pc = 426
      · exact c426 (r426 (in_enter hJ p426 h.ro h.x (by decide))) pl
      cases hins : progL[(s.cpu i).pc]? with
      | none => rw [step_none hins]; exact .inl ⟨G, hJ⟩
      | some ins =>
        have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
        have hpl : ins.plain = true := by simp only [calmI, Bool.and_eq_true] at hcalm; exact hcalm.1.1
        obtain ⟨G', hG'⟩ := own hB hW hS hA h.ro hJ hins ⟨p6, p36, p170, p215, p233, p253, p264, p315, p337, p426⟩ (v := v)
        refine .inl ⟨G', ?_⟩
        rw [step_g hins hpl, step_cpu_self hins hpl]; exact hG'
    · exact c6 (r6 h6) pl
    · exact c426 (r426 h426) pl
    · exact c36 (r36 h36) pl
    · exact c170 (r170 h170) pl
    · exact c215 (r215 h215) pl
    · exact c253 (r253 h253) pl
    · exact c315 (r315 h315) pl
    · exact c264 (r264 h264) pl
  · have hne := h.inj i hik
    rcases h.j with ⟨G, hJ⟩ | h6 | h426 | h36 | h170 | h215 | h253 | h315 | h264
    · exact .inl ⟨G, ws_other hne v hik hJ⟩
    · exact .inr (.inl (in_other h6 hik h.x hne v))
    · exact .inr (.inr (.inl (in_other h426 hik h.x hne v)))
    · exact .inr (.inr (.inr (.inl (in_other h36 hik h.x hne v))))
    · exact .inr (.inr (.inr (.inr (.inl (in_other h170 hik h.x hne v)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (in_other h215 hik h.x hne v))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (in_other h253 hik h.x hne v)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (in_other h315 hik h.x hne v))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (in_other h264 hik h.x hne v))))))))

/-! ## The theorem -/

/-- The walk's result, as `r` and `w`. -/
def Arrived (A : Res) (l : L) : Prop :=
  match A with
  | .ok a => l "r" = 0 ∧ l "w" = a
  | .error e => l "r" = code e

/-- The world of a memory: its directories and their children
(`kids`: each directory's, a list), with files/ifs.lean's lookup,
files/mtab.lean's two readers over the mount table `tab`, and the
links' texts `lt`. -/
def envOf (g : Store) (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) : Env :=
  ⟨g, fun d nm => Ifs.lkOf g (kids d) d nm, raOf g, cvOf g tab, lt⟩

/-- vnode.c's walk arrives where `walkP` says: for a CPU `k` that
starts at the walk's top with a path whose text is `text`, over a
tree whose directories' children are the lists `kids`, a mount table
that is the list `tab` and links whose texts are `lt`, in every state
the program reaches, whenever its walk has ended, `r` and `w` are
`walkP`'s answer for the root, the start, the text and the `follow`
it was given. -/
theorem walk_arrives (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hl0 : s0.g "islnk" 0 = 0)
    (hlt : ∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab)
    (hB : Boot (envOf s0.g kids tab lt).W ((s0.cpu k).l "root"))
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 492) :
    Arrived (walkP (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
      (decide ((s0.cpu k).l "follow" ≠ 0)) text) (s.cpu k).l := by
  let E : Env := envOf s0.g kids tab lt
  let K : Kc := ⟨(s0.cpu k).l "root", (s0.cpu k).l "start", (s0.cpu k).l "path", (s0.cpu k).l "ws", text,
    decide ((s0.cpu k).l "follow" ≠ 0),
    walkP E.W ((s0.cpu k).l "root") ((s0.cpu k).l "start") (decide ((s0.cpu k).l "follow" ≠ 0)) text, false, [],
    true⟩
  have hT : Tab E tab kids := ⟨⟨htree, fun _ _ => rfl⟩, htab, fun _ => rfl, fun _ => rfl⟩
  have hW : Lnk E := ⟨hl0, hlt⟩
  have hinv : Inv E K k s := by
    clear hend
    induction h with
    | refl =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hX,
        .inl ⟨⟨0, [], 0, [], 0, 0⟩, ?_⟩⟩
      unfold Jg; rw [hpc]; simp only [jp0]
      exact ⟨⟨rfl, rfl, rfl, by simpa [K] using hwl, by simp [K]⟩, rfl⟩
    | next i vv _ ih =>
      rw [prog_eq]
      exact inv_step (K := K) hB hW hS (walkPz_false _ _ _ _ _) hT rfl ih i vv
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l5 : rootedL.length = 7 := by decide
  have l6 : coveringL.length = 11 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases hinv.j with ⟨G, hJ⟩ | hin | hin | hin | hin | hin | hin | hin | hin
  · unfold Jg at hJ; rw [hend] at hJ; simp only [jp492] at hJ
    exact hJ.2
  all_goals
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc; omega

/-- And so where the reference kernel's rules say the path names,
with its symbolic links: for a lookup that follows a last link
(`follow` not zero) and for one that does not. -/
theorem walk_arrives_names (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (s0 : Sys n)
    (k : Fin n) (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hl0 : s0.g "islnk" 0 = 0)
    (hlt : ∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab)
    (hB : Boot (envOf s0.g kids tab lt).W ((s0.cpu k).l "root"))
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 492) :
    ∃ A, Names (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
        (decide ((s0.cpu k).l "follow" ≠ 0)) text A ∧
      Arrived A (s.cpu k).l :=
  ⟨_, walk_names hB _ _ _, walk_arrives kids tab lt s0 k text hpc hwl hS hl0 hlt hX htree htab hB h hend⟩

/-- info: 'Files.Walk.walk_arrives_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_names

end Files.Walk
