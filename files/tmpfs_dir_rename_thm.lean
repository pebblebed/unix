-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_rename
import files.tmpfs_dir_inv
import model.Run

/-! The rename section, sequentially under the name lock. Run.Ev
statements are of the emitted bodies (Run.Ev.run gives their flat
steps). Rank here has no bound on the number of nodes. -/
set_option warningAsError true

namespace Files.TmpfsDir.Rename
open Model Model.Run

abbrev Loc := String → Nat
variable {g : Store} {l : Loc} {id : Nat} {L : Nat → List Nat}

/-- A parent path ending at NULL or a self-parent, missing x. -/
inductive Clear (p : Nat → Nat) (x : Nat) : Nat → Prop
  | zero : Clear p x 0
  | root {d} : d ≠ x → p d = d → Clear p x d
  | up {d} : d ≠ x → Clear p x (p d) → Clear p x d

def Descends (p r : Nat → Nat) : Prop :=
  ∀ i, p i ≠ 0 → p i ≠ i → r (p i) < r i

/-- Raise the ranks of the moved subtree together. -/
theorem rerank {p r : Nat → Nat} {x d : Nat} (hr : Descends p r) (hz : p 0 = 0) (hx : x ≠ 0)
    (hc : Clear p x d) : ∃ r', Descends (upd p x d) r' := by
  classical
  refine ⟨fun i => if Clear p x i then r i else r i + r d + 1, ?_⟩
  intro i hn he
  by_cases hi : i = x
  · subst i
    have no : ¬ Clear p x x := by
      intro h
      cases h with
      | zero => exact hx rfl
      | root h _ | up h _ => exact h rfl
    simp [hc, no]; omega
  rw [upd_ne _ _ _ _ hi] at hn he ⊢
  have lt := hr i hn he
  by_cases h : Clear p x (p i)
  · simp only [ite_eq_left h]; split <;> omega
  · have no : ¬ Clear p x i := by
      intro c
      cases c with
      | zero => exact hn hz
      | root _ hp => exact he hp
      | up _ hp => exact h hp
    simp [h, no, lt]

/-- Exact successful or refused answer of the parent walk. -/
theorem climb_run (id : Nat) {r : Nat → Nat} (hr : Descends (g "parent") r)
    (l : Loc) : ∃ o, Ev id climb g l o ∧ o.g = g ∧ o.ret = false ∧
      (o.l "p" = 0 → Clear (g "parent") (l "stop") (l "p")) ∧
      (o.l "p" ≠ 0 → o.l "p" = l "stop") ∧
      ∀ z, z ≠ "p" → z ≠ "q" → o.l z = l z := by
  by_cases done : l "p" = 0 ∨ l "p" = l "stop"
  · refine ⟨_, Ev.while_false ?_, rfl, rfl, ?_, ?_, fun _ _ _ => rfl⟩
    · rcases done with h | h <;> simp [Cond.eval, Expr.eval, v, NONE, cpuOf, h]
    · intro h; change l "p" = 0 at h; rw [h]; exact .zero
    · exact fun h => done.resolve_left h
  have hn := (not_or.mp done).1
  have hx := (not_or.mp done).2
  have test : (Cond.and (.ne (v "p") NONE) (.ne (v "p") (v "stop"))).eval (cpuOf id l) = true := by
    simp [Cond.eval, Expr.eval, v, NONE, cpuOf, hn, hx]
  let q := g "parent" (l "p")
  let m := upd l "q" q
  have load : Ev id (.load "q" (parentOf (v "p"))) g l ⟨g, m, false, 1⟩ := ⟨1, rfl⟩
  by_cases root : q = l "p"
  · refine ⟨_, Ev.while_true test (load.seq rfl (Ev.ite_true ?_ (o := ⟨g, upd m "p" 0, false, 1⟩)
        ⟨1, rfl⟩)) rfl (Ev.while_false ?_), rfl, rfl, fun _ => .root hx root, ?_, ?_⟩
    · simpa [Cond.eval, Expr.eval, v, cpuOf, m] using root
    · rfl
    · exact fun h => absurd rfl h
    · intro z hp hq; simp [m,hp,hq]
  have next : Ev id (.ite (.eq (v "q") (v "p")) (.assign "p" NONE) (.assign "p" (v "q")))
      g m ⟨g, upd m "p" q, false, 2⟩ :=
    Ev.ite_false (by simp [Cond.eval, Expr.eval, v, cpuOf, m, root])
      (o := ⟨g, upd m "p" q, false, 1⟩) ⟨1, rfl⟩
  by_cases endp : q = 0
  · refine ⟨_, Ev.while_true test (load.seq rfl next) rfl (Ev.while_false ?_), rfl, rfl,
        fun _ => .up hx (show Clear _ _ q from endp.symm ▸ .zero), ?_, ?_⟩
    · simp [Cond.eval, Expr.eval, v, cpuOf, NONE, endp]
    · exact fun h => absurd endp h
    · intro z hp hq; simp [m,hp,hq]
  obtain ⟨o, run, hg, hret, clear, hit, frame⟩ := climb_run id hr (upd m "p" q)
  refine ⟨_, Ev.while_true test (load.seq rfl next) rfl run, hg, hret, fun h => .up hx (clear h), hit, ?_⟩
  intro z hp hq; exact (frame z hp hq).trans (by simp [m,hp,hq])
termination_by r (l "p")
decreasing_by exact hr _ endp root

/-- A directory/name pair and the node seen by lookup. -/
abbrev Key := Nat × Nat

def Names (g : Store) (L : Nat → List Nat) (k : Key) (x : Nat) : Prop :=
  ∃ a, a ∈ L k.1 ∧ g "ename" a = k.2 ∧ g "enode" a = x

def detach (g : Store) (d a prev : Nat) : Store :=
  if prev = 0 then g.set "dhead" d (g "enext" a)
  else g.set "enext" prev (g "enext" a)

theorem cut_run (id : Nat) (g : Store) (l : Loc) :
    ∃ o, Ev id cut g l o ∧ o.ret = false ∧
      o.g = detach g (l "d") (l "cur") (l "prev") ∧
      ∀ z, z ≠ "nx" → z ≠ "_" → o.l z = l z := by
  let m := upd l "nx" (g "enext" (l "cur"))
  have load : Ev id (.load "nx" (enextOf (v "cur"))) g l ⟨g, m, false, 1⟩ := ⟨1, rfl⟩
  by_cases h : l "prev" = 0
  · refine ⟨_, load.seq rfl (Ev.ite_true ?_ (o := ⟨g.set "dhead" (l "d") (m "nx"),
        upd m "_" (g "dhead" (l "d")), false, 1⟩) ⟨1, rfl⟩), rfl, ?_, ?_⟩
    · simp [Cond.eval, Expr.eval, v, NONE, cpuOf, m, h]
    · simp [detach, h, m]
    · intro z hn hu; simp [m, hn, hu]
  · refine ⟨_, load.seq rfl (Ev.ite_false ?_ (o := ⟨g.set "enext" (l "prev") (m "nx"),
        upd m "_" (g "enext" (l "prev")), false, 1⟩) ⟨1, rfl⟩), rfl, ?_, ?_⟩
    · simp [Cond.eval, Expr.eval, v, NONE, cpuOf, m, h]
    · simp [detach, h, m]
    · intro z hn hu; simp [m, hn, hu]

theorem cut_names {d a nm prev : Nat} (ht : TOK g L) (hs : ScanP g (L d) a nm prev)
    (ha : a ≠ 0) (hn : g "ename" a = nm) :
    let g' := detach g d a prev
    ∃ M, TOK g' M ∧ (∀ i, a ∉ M i) ∧ (∀ i b, b ∈ M i → b ∈ L i) ∧
      ∀ k x, Names g' M k x ↔ k ≠ (d, nm) ∧ Names g L k x := by
  let w := if prev = 0 then "dhead" else "enext"
  let j := if prev = 0 then d else prev
  have side : (prev = 0 ∧ w = "dhead" ∧ j = d) ∨ (prev ≠ 0 ∧ w = "enext" ∧ j = prev) := by
    by_cases h : prev = 0 <;> simp [w, j, h]
  obtain ⟨M, hm, off, free, sub, mem, same, keep⟩ := ht.unlink hs ha hn w j side
  have eq : detach g d a prev = g.set w j (g "enext" a) := by
    by_cases h : prev = 0 <;> simp [detach, h, w, j]
  dsimp only
  rw [eq]
  refine ⟨M, hm, off, sub, ?_⟩
  rintro ⟨i,n⟩ x
  have frame : ∀ b, (g.set w j (g "enext" a)) "ename" b = g "ename" b ∧
      (g.set w j (g "enext" a)) "enode" b = g "enode" b := by
    intro b; by_cases h : prev = 0 <;> simp [w, h]
  constructor
  · rintro ⟨b,hb,hname,node⟩
    refine ⟨?_, b, sub i b hb, (frame b).1.symm.trans hname, (frame b).2.symm.trans node⟩
    rintro e; cases e; exact free b hb hname
  · rintro ⟨ne,b,hb,hname,node⟩
    refine ⟨b, ?_, (frame b).1.trans hname, (frame b).2.trans node⟩
    change b ∈ M i
    by_cases h : i = d
    · subst i
      exact keep b hb (fun e => ne (Prod.ext rfl (hname.symm.trans (e ▸ hn))))
    · rw [same i h]; exact hb

def put (g : Store) (d a nm : Nat) : Store :=
  let m := g.set "ename" a nm
  let m := m.set "dnextc" d (g "dnextc" d + 1)
  let m := m.set "ecookie" a (g "dnextc" d)
  let m := m.set "enext" a (g "dhead" d)
  m.set "dhead" d a

theorem publish_run (id : Nat) (g : Store) (l : Loc) :
    ∃ o, Ev id publish g l o ∧ o.ret = false ∧
      o.g = put g (l "dd") (l "cur") (l "dnm") ∧
      ∀ z, z ≠ "nx" → z ≠ "_" → z ≠ "c" → o.l z = l z := by
  let a := l "cur"
  let d := l "dd"
  let m0 := upd (upd (upd l "_" (g "ename" a)) "c" (g "dnextc" d)) "_" (g "dnextc" d)
  let m := upd (upd m0 "_" (g "ecookie" a)) "nx" (g "dhead" d)
  refine ⟨⟨put g d a (l "dnm"), upd (upd m "_" (g "enext" a)) "_" (g "dhead" d), false, 7⟩,
    ⟨10, rfl⟩, rfl, rfl, ?_⟩
  intro z hn hu hc
  simp [hn, hu, hc, m, m0]

theorem put_names {d a nm : Nat} (ht : TOK g L) (ha : a ≠ 0) (hb : a ≤ 3)
    (off : ∀ i, a ∉ L i) (node : g "enode" a ≠ 0) (st : g "estate" a ≠ 0)
    (free : Free g (L d) nm) (live : g "dstate" d = 1) :
    let g' := put g d a nm
    let M := upd L d (a :: L d)
    TOK g' M ∧ ∀ k x, Names g' M k x ↔ (k = (d,nm) ∧ x = g "enode" a) ∨ Names g L k x := by
  have h1 := (ht.off "ename" a nm (fun _ => off) (by decide) (by decide)).1
  have h2 := (h1.off "dnextc" d (g "dnextc" d + 1) (by simp) (by decide) (by decide)).1
  have h3 := (h2.off "ecookie" a (g "dnextc" d) (by simp) (by decide) (by decide)).1
  have h4 := (h3.off "enext" a (g "dhead" d) (fun _ => off) (by decide) (by decide)).1
  refine ⟨h4.push (nm := nm) ha hb off (by simp) node st (by simp) ?_ live, ?_⟩
  · intro b h
    have ne : b ≠ a := fun e => off d (e ▸ h)
    simpa [ne] using free b h
  · rintro ⟨i,n⟩ x
    have frame : ∀ b, b ∈ L i → put g d a nm "ename" b = g "ename" b := by
      intro b h
      have ne : b ≠ a := fun e => off i (e ▸ h)
      simp [put, ne]
    constructor
    · rintro ⟨b,hb,hn,hx⟩
      change b ∈ upd L d (a :: L d) i at hb
      have cases' : (i = d ∧ b = a) ∨ b ∈ L i := by
        by_cases e : i = d <;> simpa [e] using hb
      rcases cases' with ⟨rfl,rfl⟩ | h
      · exact .inl ⟨Prod.ext rfl (show nm = n from by simpa [put] using hn).symm, hx.symm⟩
      · exact .inr ⟨b, h, (frame b h).symm.trans hn, hx⟩
    · rintro (⟨e,rfl⟩ | ⟨b,hb,hn,hx⟩)
      · cases e; exact ⟨a, by simp, by simp [put], rfl⟩
      · refine ⟨b, ?_, (frame b hb).trans hn, hx⟩
        change b ∈ upd L d (a :: L d) i
        by_cases e : i = d
        · subst i; rw [upd_same]; exact List.mem_cons_of_mem _ hb
        · rw [upd_ne _ _ _ _ e]; exact hb

abbrev ScanFrame (z : String) : Prop := z ≠ "prev" ∧ z ≠ "ok" ∧ z ≠ "cur" ∧ z ≠ "k"

def Located (g : Store) (xs : List Nat) (nm : Nat) (l : Loc) : Prop :=
  ScanP g xs (l "cur") nm (l "prev") ∧ (l "cur" ≠ 0 → g "ename" (l "cur") = nm)

theorem search_run (id : Nat) (name len nm : String) (hn : ScanFrame nm)
    {xs rest : List Nat} {a : Nat} (ch : Chain (Nx g) a rest) (l : Loc)
    (hl : l "cur" = a) (ok : l "ok" = 0) (hs : ScanP g xs a (l nm) (l "prev")) :
    ∃ o, Ev id (.«while» searching (scanStep name len nm)) g l o ∧
      o.g = g ∧ o.ret = false ∧ Located g xs (l nm) o.l ∧ ∀ z, ScanFrame z → o.l z = l z := by
  induction ch generalizing l with
  | nil =>
    refine ⟨_, Ev.while_false ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
    · simp [searching, Cond.eval, Expr.eval, cpuOf, v, NONE, hl]
    · exact ⟨by simpa [hl] using hs, fun ne => absurd hl ne⟩
  | @cons a b rest hne link tail ih =>
    have test : searching.eval (cpuOf id l) = true := by
      simp [searching, Cond.eval, Expr.eval, cpuOf, v, NONE, hl, ok, hne]
    let k := g "ename" a
    let m := upd l "k" k
    by_cases he : k = l nm
    · have step : Ev id (scanStep name len nm) g l ⟨g, upd m "ok" 1, false, 5⟩ := by
        refine ⟨8, ?_⟩
        simp [scanStep, seqs, evalS, atom, execInstr, cpuOf, Expr.eval, Cond.eval, enameOf, v,
          m, k, hl, hn.2.2.2, show g "ename" a = l nm from he]
      refine ⟨_, Ev.while_true test step rfl (Ev.while_false ?_), rfl, rfl, ?_, ?_⟩
      · simp [searching, Cond.eval, Expr.eval, cpuOf, v, NONE, m]
      · simpa [Located, m, hl] using And.intro hs (show a ≠ 0 → g "ename" a = l nm from fun _ => he)
      · rintro z ⟨_,ho,_,hk⟩; simp [m, ho, hk]
    · let m' := upd (upd (upd m "ok" 0) "prev" a) "cur" b
      have step : Ev id (scanStep name len nm) g l ⟨g, m', false, 7⟩ := by
        refine ⟨8, ?_⟩
        simp [scanStep, seqs, evalS, atom, execInstr, cpuOf, Expr.eval, Cond.eval, enameOf, enextOf, v,
          m', m, k, hl, hn.2.2.2, show g "ename" a ≠ l nm from he, show g "enext" a = b from link]
      have frame : ∀ z, ScanFrame z → m' z = l z := by
        rintro z ⟨hp,ho,hc,hk⟩; simp [m', m, hp, ho, hc, hk]
      have hs' : ScanP g xs b (m' nm) (m' "prev") := by
        rw [frame nm hn, ← show g "enext" a = b from link]
        exact hs.scan.nextP hne he
      obtain ⟨o, run, hg, hr, loc, f⟩ := ih m' rfl rfl hs'
      rw [frame nm hn] at loc
      exact ⟨_, Ev.while_true test step rfl run, hg, hr, loc, fun z hz => (f z hz).trans (frame z hz)⟩

theorem scan_run (id : Nat) (dir name len nm : String) (hn : ScanFrame nm) (hd : ScanFrame dir)
    (l : Loc) (ht : TOK g L) :
    ∃ o, Ev id (scan dir name len nm) g l o ∧ o.g = g ∧ o.ret = false ∧
      Located g (L (l dir)) (l nm) o.l ∧ ∀ z, ScanFrame z → o.l z = l z := by
  let m := upd (upd l "prev" 0) "ok" 0
  let t := upd m "cur" (g "dhead" (m dir))
  have eq : m dir = l dir := by simp [m, hd.1, hd.2.1]
  have frame : ∀ z, ScanFrame z → t z = l z := by
    rintro z ⟨hp,ho,hc,_⟩; simp [t, m, hp, ho, hc]
  have start := ht.lok (l dir)
  have chain : Chain (Nx g) (t "cur") (L (l dir)) := by simpa [t, eq] using start.ch
  have hs : ScanP g (L (l dir)) (t "cur") (t nm) (t "prev") := by
    rw [frame nm hn]; simpa [t, eq, m] using ScanP.start start (l nm)
  obtain ⟨o, run, hg, hr, loc, f⟩ := search_run id name len nm hn chain t rfl rfl hs
  rw [frame nm hn] at loc
  have first : Ev id (.assign "prev" NONE) g l ⟨g, upd l "prev" 0, false, 1⟩ := ⟨1, rfl⟩
  have second : Ev id (.assign "ok" (.lit 0)) g (upd l "prev" 0) ⟨g, m, false, 1⟩ := ⟨1, rfl⟩
  have third : Ev id (.load "cur" (dheadOf (v dir))) g m ⟨g, t, false, 1⟩ := ⟨1, rfl⟩
  exact ⟨_, first.seq rfl (second.seq rfl (third.seq rfl run)), hg, hr, loc,
    fun z hz => (f z hz).trans (frame z hz)⟩

def src (l : Loc) : Key := (l "sd", l "snm")
def dst (l : Loc) : Key := (l "dd", l "dnm")

theorem detach_frame (g : Store) (d a prev : Nat) (w : String) (h : w ≠ "dhead") (h' : w ≠ "enext") :
    detach g d a prev w = g w := by
  funext i; unfold detach; split <;> simp [h, h']

/-- After target removal, the old name still denotes the source,
including when both names are in the same directory. -/
theorem clear_target (id : Nat) (ht : TOK g L)
    (loc : Located g (L (l "dd")) (l "dnm") l) :
    ∃ o M, Ev id (.ite (.ne (v "cur") NONE) (.seq (.assign "d" (v "dd")) cut) .skip) g l o ∧
      o.ret = false ∧ TOK o.g M ∧
      (∀ k x, Names o.g M k x ↔ k ≠ dst l ∧ Names g L k x) ∧
      (∀ i, l "cur" ∉ M i) ∧ (∀ i b, b ∈ M i → b ∈ L i) ∧
      o.g "parent" = g "parent" ∧ o.g "dstate" = g "dstate" ∧
      ∀ z, z ≠ "d" → z ≠ "nx" → z ≠ "_" → o.l z = l z := by
  by_cases h : l "cur" = 0
  · have free := (show Scan g (L (l "dd")) 0 (l "dnm") by rw [← h]; exact loc.1.scan).done
    refine ⟨_, L, Ev.ite_false ?_ (o := ⟨g,l,false,0⟩) ⟨1,rfl⟩, rfl, ht, ?_,
      fun i hi => (ht.lok i).ne_zero hi h, fun _ _ hm => hm, rfl, rfl, fun _ _ _ _ => rfl⟩
    · simp [Cond.eval, cpuOf, Expr.eval, v, NONE, h]
    · intro k x
      refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
      rintro rfl
      obtain ⟨a,ha,hn,_⟩ := hx
      exact free a ha hn
  obtain ⟨M, hm, off, sub, names⟩ := cut_names ht loc.1 h (loc.2 h)
  obtain ⟨o, run, hr, hg, f⟩ := cut_run id g (upd l "d" (l "dd"))
  change o.g = detach g (l "dd") (l "cur") (l "prev") at hg
  rw [← hg] at hm names
  have a : Ev id (.assign "d" (v "dd")) g l ⟨g, upd l "d" (l "dd"), false, 1⟩ := ⟨1,rfl⟩
  refine ⟨_, M, Ev.ite_true ?_ (a.seq rfl run), hr, hm, names, off, sub, ?_, ?_, ?_⟩
  · simp [Cond.eval, cpuOf, Expr.eval, v, NONE, h]
  · exact congrFun hg "parent" |>.trans (detach_frame _ _ _ _ _ (by decide) (by decide))
  · exact congrFun hg "dstate" |>.trans (detach_frame _ _ _ _ _ (by decide) (by decide))
  · exact fun z hd hn hu => (f z hn hu).trans (upd_ne _ _ _ _ hd)

/-- Successful splice: exactly one binding at the destination,
the source gone, all unrelated bindings unchanged. -/
def Replaced (g : Store) (L : Nat → List Nat) (s d : Key) (x : Nat) (g' : Store)
    (M : Nat → List Nat) : Prop :=
  ∀ k y, Names g' M k y ↔ (k = d ∧ y = x) ∨ (k ≠ s ∧ k ≠ d ∧ Names g L k y)

set_option maxHeartbeats 1000000 in
theorem rename_atomic (id : Nat) {x : Nat} (ht : TOK g L) (srcName : Names g L (src l) x)
    (distinct : src l ≠ dst l) (live : g "dstate" (l "dd") = 1)
    (target : Located g (L (l "dd")) (l "dnm") l) :
    ∃ o M, Ev id splice g l o ∧ o.ret = false ∧ TOK o.g M ∧
      Replaced g L (src l) (dst l) x o.g M ∧ o.g "parent" = g "parent" ∧
      (∀ i, l "cur" ∉ M i) ∧ (∀ i, i ≠ l "dd" → L i = [] → M i = []) ∧
      ∀ z, ScanFrame z → z ≠ "nx" → z ≠ "d" → z ≠ "_" → z ≠ "c" → o.l z = l z := by
  obtain ⟨u,U,ev,uret,tu,nu,off,sub,parent,state,fu⟩ := clear_target id ht target
  let m := upd u.l "d" (u.l "sd")
  have set : Ev id (.assign "d" (v "sd")) u.g u.l ⟨u.g,m,false,1⟩ := ⟨1,rfl⟩
  obtain ⟨b,scanEv,bg,br,loc,fb⟩ := scan_run id "sd" "sn" "sl" "snm" (by decide) (by decide) m tu
  have sd : m "sd" = l "sd" := fu "sd" (by decide) (by decide) (by decide)
  have sn : m "snm" = l "snm" := fu "snm" (by decide) (by decide) (by decide)
  rw [sd,sn] at loc
  obtain ⟨a,ha,an,ax⟩ := (nu _ _).2 ⟨distinct,srcName⟩
  change a ∈ U (l "sd") at ha
  change u.g "ename" a = l "snm" at an
  have nonzero : b.l "cur" ≠ 0 := by
    intro h
    have s := loc.1.scan
    rw [h] at s
    exact s.done a ha an
  have eq := (tu.lok _).uq _ ha _ (loc.1.scan.mem nonzero) (an.trans (loc.2 nonzero).symm)
  subst a
  obtain ⟨c,ec,cr,cg,fc⟩ := cut_run id b.g b.l
  have bd : b.l "d" = l "sd" := (fb "d" (by decide)).trans sd
  rw [bg,bd] at cg
  obtain ⟨C,tc,coff,csub,nc⟩ := cut_names tu loc.1 nonzero an
  rw [← cg] at tc nc
  have frame : ∀ w, w ≠ "dhead" → w ≠ "enext" → c.g w = u.g w := by
    intro w h h'; rw [cg]; exact detach_frame _ _ _ _ _ h h'
  have free : Free c.g (C (l "dd")) (l "dnm") := by
    intro e he hn
    have h := (nc (dst l) (c.g "enode" e)).1 ⟨e,he,hn,rfl⟩
    exact ((nu _ _).1 h.2).1 rfl
  have node : c.g "enode" (b.l "cur") = x := by rw [frame _ (by decide) (by decide)]; exact ax
  have add := put_names tc nonzero ((tu.lok _).rng _ ha) coff
    (by rw [frame _ (by decide) (by decide)]; exact (tu.lok _).live _ ha)
    (by rw [frame _ (by decide) (by decide)]; exact (tu.lok _).st _ ha) free
    (by rw [frame _ (by decide) (by decide),state]; exact live)
  obtain ⟨p,ep,pr,pg,fp⟩ := publish_run id c.g c.l
  have f : ∀ z, ScanFrame z → z ≠ "nx" → z ≠ "d" → z ≠ "_" → c.l z = l z := by
    intro z hz hn hd hu
    rw [fc z hn hu, fb z hz]; unfold m; rw [upd_ne _ _ _ _ hd, fu z hd hn hu]
  rw [f "dd" (by decide) (by decide) (by decide) (by decide),
      f "dnm" (by decide) (by decide) (by decide) (by decide), fc "cur" (by decide) (by decide)] at pg
  dsimp only at add
  rw [← pg,node] at add
  refine ⟨_, _, ev.seq uret (set.seq rfl (scanEv.seq br (ec.seq cr ep))), pr, add.1,
    ?_, ?_, ?_, ?_, fun z hz hn hd hu hc => (fp z hn hu hc).trans (f z hz hn hd hu)⟩
  · intro k y
    exact (add.2 k y).trans (or_congr Iff.rfl ((nc k y).trans (and_congr_right fun _ => nu k y)))
  · change p.g "parent" = _
    rw [pg]; exact (frame "parent" (by decide) (by decide)).trans parent
  · intro i
    have ne : l "cur" ≠ b.l "cur" := fun h => off _ (h.symm ▸ ha)
    have h : l "cur" ∉ C i := fun hc => off i (csub i _ hc)
    by_cases e : i = l "dd"
    · subst i; simp [ne,h]
    · rw [upd_ne _ _ _ _ e]; exact h
  · intro i ne empty
    rw [upd_ne _ _ _ _ ne]
    exact List.eq_nil_iff_forall_not_mem.mpr fun a h => by
      have := sub i _ (csub i a h)
      simp [empty] at this


/-- The rest of the commit only writes the detached node word, a
dead directory's state, the new parent, and reference and link counts. -/
def Meta (g g' : Store) (l : Loc) : Prop :=
  (∀ i, g' "ename" i = g "ename" i) ∧ (∀ i, g' "enext" i = g "enext" i) ∧
  (∀ i, g' "dhead" i = g "dhead" i) ∧ (∀ i, g' "estate" i = g "estate" i) ∧
  (∀ i, g' "enode" i = if l "removed" ≠ 0 ∧ i = l "removed" then 0 else g "enode" i) ∧
  (∀ i, g' "dstate" i = if l "removed" ≠ 0 ∧ l "ds" = 1 ∧ i = l "nd" then 2 else g "dstate" i) ∧
  (∀ i, g' "parent" i = if l "ds" = 1 ∧ l "sd" ≠ l "dd" ∧ i = l "x" then l "dd" else g "parent" i)

set_option maxHeartbeats 2000000 in
theorem finish_run (id : Nat) (g : Store) (l : Loc) :
    ∃ o, evalS id 16 finish g l = some o ∧ o.ret = false ∧ Meta g o.g l := by
  by_cases victim : l "removed" = 0 <;> by_cases dir : l "ds" = 1 <;>
    by_cases same : l "sd" = l "dd" <;>
    simp [finish, reparent, retire, linkDelta, vnodeGet, vcntOf, nlinkOf, parentOf, enodeOf,
      dstateOf, v, LIVE, DEAD, NONE, seqs, evalS, atom, execInstr, cpuOf, Expr.eval, Cond.eval,
      victim, dir, same, Meta]

theorem Meta.keep {g' : Store} (h : Meta g g' l) (ht : TOK g L)
    (off : ∀ i, l "removed" ∉ L i)
    (empty : l "removed" ≠ 0 → l "ds" = 1 → L (l "nd") = []) :
    TOK g' L ∧ ∀ k y, Names g' L k y ↔ Names g L k y := by
  obtain ⟨name,nx,head,st,node,state,_⟩ := h
  have eq : ∀ i a, a ∈ L i → g' "enode" a = g "enode" a := by
    intro i a ha
    have ne : a ≠ l "removed" := fun e => off i (e ▸ ha)
    simp [node,ne]
  refine ⟨⟨fun i => (ht.lok i).congr (head i) (fun a _ => nx a) (eq i) (fun a _ => name a)
    (fun a ha => by rw [st]; exact (ht.lok i).st a ha), ht.dj, ?_⟩, ?_⟩
  · intro i hi
    rw [state] at hi
    split at hi
    · rename_i h
      rw [h.2.2]; exact empty h.1 h.2.1
    · exact ht.dd i hi
  · intro k y
    constructor <;> rintro ⟨a,ha,hn,hy⟩ <;> refine ⟨a,ha,?_,?_⟩
    · exact (name a).symm.trans hn
    · exact (eq _ a ha).symm.trans hy
    · exact (name a).trans hn
    · exact (eq _ a ha).trans hy

/-- Preconditions at the commit, after both final searches and the
ancestor and emptiness checks. -/
structure Ready (g : Store) (L : Nat → List Nat) (l : Loc) : Prop where
  source : Names g L (src l) (l "x")
  distinct : src l ≠ dst l
  live : g "dstate" (l "dd") = 1
  target : Located g (L (l "dd")) (l "dnm") l
  empty : l "cur" ≠ 0 → l "ds" = 1 → l "nd" ≠ l "dd" ∧ L (l "nd") = []
  clear : l "ds" = 1 → Clear (g "parent") (l "x") (l "dd")

def Forest (g : Store) : Prop := g "parent" 0 = 0 ∧ ∃ r, Descends (g "parent") r

theorem Meta.tree {g' : Store} (h : Meta g g' l) (hf : Forest g) (hx : l "x" ≠ 0)
    (clear : l "ds" = 1 → Clear (g "parent") (l "x") (l "dd")) : Forest g' := by
  obtain ⟨_,_,_,_,_,_,parent⟩ := h
  obtain ⟨zero,r,hr⟩ := hf
  refine ⟨by simp [parent, Ne.symm hx, zero], ?_⟩
  by_cases moveDir : l "ds" = 1 ∧ l "sd" ≠ l "dd"
  · have eq : g' "parent" = upd (g "parent") (l "x") (l "dd") := by
      funext i; simp [parent, moveDir.1, moveDir.2, upd_apply]
    rw [eq]
    exact rerank hr zero hx (clear moveDir.1)
  · have eq : g' "parent" = g "parent" := by
      funext i; rw [parent]; split
      · rename_i h; exact absurd ⟨h.1, h.2.1⟩ moveDir
      · rfl
    rw [eq]; exact ⟨r,hr⟩

/-- From the first mutation through taking the reference for ctime.
The same lock surrounds the entire run. -/
theorem rename_tree (id : Nat) (ht : TOK g L) (hf : Forest g) (h : Ready g L l) :
    ∃ o M, Ev id move g l o ∧ o.ret = false ∧ TOK o.g M ∧ Forest o.g ∧
      Replaced g L (src l) (dst l) (l "x") o.g M := by
  let m := upd l "removed" (l "cur")
  have a : Ev id (.assign "removed" (v "cur")) g l ⟨g,m,false,1⟩ := ⟨1,rfl⟩
  obtain ⟨p,M,ep,pr,tp,names,par,off,empty,f⟩ :=
    rename_atomic (l := m) id ht h.source h.distinct h.live h.target
  have rem : p.l "removed" = l "cur" := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have nd : p.l "nd" = l "nd" := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have ds : p.l "ds" = l "ds" := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have x : p.l "x" = l "x" := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have dd : p.l "dd" = l "dd" := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨o,ev,hr,hm⟩ := finish_run id p.g p.l
  have run : Ev id finish p.g p.l o := ⟨16,ev⟩
  obtain ⟨to', same⟩ := hm.keep tp (by rw [rem]; exact off) (by
    rw [rem,ds,nd]
    intro r d
    exact empty _ (h.empty r d).1 (h.empty r d).2)
  refine ⟨_, M, a.seq rfl (ep.seq pr run), hr, to', hm.tree ?_ ?_ ?_,
    fun k y => (same k y).trans (names k y)⟩
  · unfold Forest; rw [par]; exact hf
  · obtain ⟨e,he,_,node⟩ := h.source
    rw [x, ← node]; exact (ht.lok _).live e he
  · rw [ds,x,dd,par]; exact h.clear

/-- info: 'Files.TmpfsDir.Rename.rename_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rename_tree
/-- info: 'Files.TmpfsDir.Rename.climb_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_run
end Files.TmpfsDir.Rename
