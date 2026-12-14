-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_rename_thm

/-! From arbitrary names, through the searches and all error exits,
to the commit. All input locals are arbitrary. The sections of the name lock are sequential. -/

set_option warningAsError true
namespace Files.TmpfsDir.Rename
open Model Model.Run

variable {id : Nat} {g : Store} {l m : Loc} {L : Nat → List Nat} {s d : Key}
  {a b : Stmt} {o : Out} {c : Cond}

def Result (g : Store) (L : Nat → List Nat) (s d : Key) (g' : Store) : Prop :=
  g' = g ∨ ∃ M x, Names g L s x ∧ ¬ Names g L d x ∧ TOK g' M ∧ Forest g' ∧ Replaced g L s d x g' M

def Safe (id : Nat) (g : Store) (L : Nat → List Nat) (s d : Key) (l : Loc) (a : Stmt) : Prop :=
  ∃ o, Ev id a g l o ∧ o.ret = false ∧ Result g L s d o.g

theorem before (run : Ev id a g l o) (hg : o.g = g) (hr : o.ret = false)
    (next : Safe id g L s d o.l b) : Safe id g L s d l (.seq a b) := by
  obtain ⟨u,ev,r,h⟩ := next
  rw [← hg] at ev
  exact ⟨_, run.seq hr ev,r,h⟩

theorem branch (t : c.eval (cpuOf id l) = true → Safe id g L s d l a)
    (e : c.eval (cpuOf id l) = false → Safe id g L s d l b) :
    Safe id g L s d l (.ite c a b) := by
  cases h : c.eval (cpuOf id l) with
  | true =>
    obtain ⟨_,ev,r,q⟩ := t h
    exact ⟨_,Ev.ite_true h ev,r,q⟩
  | false =>
    obtain ⟨_,ev,r,q⟩ := e h
    exact ⟨_,Ev.ite_false h ev,r,q⟩

theorem skip : Safe id g L s d l .skip := ⟨⟨g,l,false,0⟩,⟨1,rfl⟩,rfl,.inl rfl⟩

theorem check {e : String} {no : Nat}
    (next : c.eval (cpuOf id l) = false → Safe id g L s d l a) :
    Safe id g L s d l (guard c e no a) :=
  branch (fun _ => ⟨⟨g,upd l "er" (2^64-no),false,1⟩,⟨1,rfl⟩,rfl,.inl rfl⟩) next

abbrev Keeps (z : String) : Prop := z ≠ "p" ∧ z ≠ "q" ∧ z ≠ "stop" ∧ z ≠ "er"

theorem walk_run (id : Nat) (hf : Forest g) (l : Loc) (kind dir node err : String)
    (no : Nat) (hn : node ≠ "p") (he : 2^64 - no ≠ 0) :
    ∃ o, Ev id (walk kind dir node err no) g l o ∧ o.g = g ∧ o.ret = false ∧
      (∀ z, Keeps z → o.l z = l z) ∧
      (o.l "er" = 0 → l kind = 1 → Clear (g "parent") (l node) (l dir)) := by
  by_cases hk : l kind = 1
  · let t := upd l "p" (l dir)
    let u := upd t "stop" (t node)
    have a : Ev id (.assign "p" (v dir)) g l ⟨g,t,false,1⟩ := ⟨1,rfl⟩
    have b : Ev id (.assign "stop" (v node)) g t ⟨g,u,false,1⟩ := ⟨1,rfl⟩
    obtain ⟨r,hr⟩ := hf.2
    obtain ⟨p,ep,hg,ret,clear,_,frame⟩ := climb_run id hr u
    have f : ∀ z, Keeps z → p.l z = l z := by
      rintro z ⟨hp,hq,hs,_⟩; rw [frame z hp hq]; simp [u,t,hp,hs]
    have test : (Cond.eq (v kind) LIVE).eval (cpuOf id l) = true := by
      simp [cpuOf,Cond.eval,Expr.eval,v,LIVE,hk]
    by_cases hit : p.l "p" = 0
    · refine ⟨_,Ev.ite_true test (a.seq rfl (b.seq rfl (ep.seq ret
        (Ev.ite_false ?_ (o := ⟨p.g,p.l,false,0⟩) ⟨1,rfl⟩)))),hg,rfl,f,?_⟩
      · simp [cpuOf,Cond.eval,Expr.eval,v,NONE,hit]
      · intro _ _; simpa [u,t,hn] using clear hit
    · refine ⟨_,Ev.ite_true test (a.seq rfl (b.seq rfl (ep.seq ret
        (Ev.ite_true ?_ (o := ⟨p.g,upd p.l "er" (2^64-no),false,1⟩) ⟨1,rfl⟩)))),hg,rfl,?_,?_⟩
      · simp [cpuOf,Cond.eval,Expr.eval,v,NONE,hit]
      · exact fun z hz => (upd_ne _ _ _ _ hz.2.2.2).trans (f z hz)
      · exact fun h => absurd h he
  · refine ⟨_,Ev.ite_false ?_ (o := ⟨g,l,false,0⟩) ⟨1,rfl⟩,rfl,rfl,fun _ _ => rfl,
      fun _ h => absurd h hk⟩
    simp [cpuOf,Cond.eval,Expr.eval,v,LIVE,hk]

abbrev Stable (z : String) : Prop := Keeps z ∧ z ≠ "state" ∧ z ≠ "busy" ∧ z ≠ "nx" ∧ z ≠ "covered"

theorem inspect_run (id : Nat) (g : Store) (l : Loc) :
    ∃ o, evalS id 12 inspect g l = some o ∧ o.g = g ∧ o.ret = false ∧
      (∀ z, Stable z → o.l z = l z) ∧ (l "nd" ≠ 0 → o.l "nx" = g "dhead" (l "nd")) := by
  by_cases h : l "nd" = 0 <;>
    simp [inspect, seqs, evalS, Cond.eval, Expr.eval, cpuOf, atom, execInstr, NONE, v,
      dstateOf, dheadOf, h] <;>
    (intro z _ _ _ _ hs hb hn hc; simp [hs,hb,hn,hc])

structure Selected (g : Store) (L : Nat → List Nat) (s d : Key) (l : Loc) : Prop where
  srcEq : src l = s
  dstEq : dst l = d
  source : Names g L s (l "x")
  live : g "dstate" (l "dd") = 1
  target : Located g (L (l "dd")) (l "dnm") l
  node : l "cur" ≠ 0 → l "nd" = g "enode" (l "cur")

theorem Selected.frame (h : Selected g L s d l) (f : ∀ z, Stable z → m z = l z) :
    Selected g L s d m := by
  have eq : ∀ z, Stable z → m z = l z := f
  have dd := eq "dd" (by decide)
  have cur := eq "cur" (by decide)
  have nm := eq "dnm" (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold src; rw [eq "sd" (by decide),eq "snm" (by decide)]; exact h.srcEq
  · unfold dst; rw [dd,nm]; exact h.dstEq
  · rw [eq "x" (by decide)]; exact h.source
  · rw [dd]; exact h.live
  · unfold Located; rw [dd,nm,cur,eq "prev" (by decide)]; exact h.target
  · rw [cur,eq "nd" (by decide)]; exact h.node

theorem Selected.other (h : Selected g L s d l) (ht : TOK g L) (ne : l "x" ≠ l "nd") :
    ¬ Names g L d (l "x") := by
  rw [← h.dstEq]
  rintro ⟨a,ha,hn,hx⟩
  have hc : l "cur" ≠ 0 := by
    intro e
    have sc := h.target.1.scan
    rw [e] at sc
    exact sc.done a ha hn
  have same := (ht.lok _).uq _ ha _ (h.target.1.scan.mem hc) (hn.trans (h.target.2 hc).symm)
  exact ne (hx.symm.trans (by rw [same,h.node hc]))

theorem commit_safe (ht : TOK g L) (hf : Forest g) (h : Selected g L s d l)
    (ne : l "x" ≠ l "nd") (clear : l "ds" = 1 → Clear (g "parent") (l "x") (l "dd"))
    (head : l "nd" ≠ 0 → l "nx" = g "dhead" (l "nd")) :
    Safe id g L s d l commit := by
  apply branch _ (fun _ => skip)
  intro _
  apply check; intro _
  apply check; intro _
  apply check; intro _
  apply check; intro nil
  have empty : l "cur" ≠ 0 → l "ds" = 1 → l "nd" ≠ l "dd" ∧ L (l "nd") = [] := by
    intro hc _
    have mem := h.target.1.scan.mem hc
    have nd : l "nd" ≠ 0 := by rw [h.node hc]; exact (ht.lok _).live _ mem
    have hn : g "dhead" (l "nd") = 0 := by
      rw [← head nd]; simpa [Cond.eval,cpuOf,Expr.eval,v,NONE] using nil
    have emp := (ht.lok _).empty hn
    exact ⟨fun e => by rw [e] at emp; simp [emp] at mem, emp⟩
  have other := h.other ht ne
  have distinct : src l ≠ dst l := by
    rw [h.srcEq,h.dstEq]; exact fun eq => other (eq ▸ h.source)
  obtain ⟨u,M,ev,r,tm,tree,repl⟩ := rename_tree id ht hf (l := l)
    ⟨by rw [h.srcEq]; exact h.source,distinct,h.live,h.target,empty,clear⟩
  rw [h.srcEq,h.dstEq] at repl
  exact ⟨u,ev,r,.inr ⟨M,_,h.source,other,tm,tree,repl⟩⟩

theorem decision_safe (ht : TOK g L) (hf : Forest g) (h : Selected g L s d l) :
    Safe id g L s d l decideMove := by
  apply check; intro _
  apply check; intro _
  apply branch _ (fun _ => skip); intro different
  have ne : l "x" ≠ l "nd" := by simpa [Cond.eval,cpuOf,Expr.eval,v] using different
  obtain ⟨a,ea,ag,ar,fa,ca⟩ := walk_run id hf l "ds" "dd" "x" "EINVAL" 22 (by decide) (by decide)
  apply before ea ag ar
  apply branch _ (fun _ => skip); intro ok
  have clear := ca (by simpa [Cond.eval,cpuOf,Expr.eval,v] using ok)
  obtain ⟨b,eb,bg,br,fb,head⟩ := inspect_run id g a.l
  apply before (show Ev id inspect g a.l b from ⟨12,eb⟩) bg br
  obtain ⟨t,et,tg,tr,ft,_⟩ := walk_run id hf b.l "state" "sd" "nd" "ENOTEMPTY" 39 (by decide) (by decide)
  apply before et tg tr
  have f : ∀ z, Stable z → t.l z = l z := by
    intro z hz; rw [ft z hz.1, fb z hz, fa z hz.1]
  apply commit_safe ht hf (h.frame f)
  · rw [f "x" (by decide), f "nd" (by decide)]; exact ne
  · rw [f "ds" (by decide), f "x" (by decide), f "dd" (by decide)]; exact clear
  · rw [ft "nx" (by decide), ft "nd" (by decide), fb "nd" (by decide)]; exact head

theorem load_before {x : String} {r : Ref}
    (h : Safe id g L s d (upd l x (g r.name (r.eval (cpuOf id l)))) b) :
    Safe id g L s d l (.seq (.load x r) b) :=
  before (o := ⟨g,upd l x (g r.name (r.eval (cpuOf id l))),false,1⟩) ⟨1,rfl⟩ rfl rfl h

theorem validate_safe (id : Nat) (ht : TOK g L) (hf : Forest g)
    (hs : Names g L s (g "enode" (l "cur"))) (hd : dst l = d) (he : src l = s) :
    Safe id g L s d l validate := by
  apply load_before
  apply load_before
  apply load_before
  apply check; intro live
  have hl : g "dstate" (l "dd") = 1 := by
    simpa [Cond.eval,cpuOf,Expr.eval,v,LIVE,dstateOf,enodeOf] using live
  let x := g "enode" (l "cur")
  let m := upd (upd (upd l "x" x) "ds" (g "dstate" x)) "state" (g "dstate" (l "dd"))
  obtain ⟨u,ev,hg,hr,loc,f⟩ := scan_run id "dd" "dn" "dl" "dnm" (by decide) (by decide) m ht
  apply before ev hg hr
  have selected : ∀ t : Loc, (∀ z, z ≠ "nd" → t z = u.l z) →
      (t "cur" ≠ 0 → t "nd" = g "enode" (t "cur")) → Selected g L s d t := by
    intro t eq node
    have dd : t "dd" = l "dd" := (eq _ (by decide)).trans (f _ (by decide))
    have nm : t "dnm" = l "dnm" := (eq _ (by decide)).trans (f _ (by decide))
    refine ⟨?_,?_,?_,?_,?_,node⟩
    · unfold src; rw [eq "sd" (by decide),eq "snm" (by decide),f "sd" (by decide),
        f "snm" (by decide)]; exact he
    · unfold dst; rw [dd,nm]; exact hd
    · rw [eq "x" (by decide),f "x" (by decide)]; exact hs
    · rw [dd]; exact hl
    · unfold Located; rw [dd,nm,eq "cur" (by decide),eq "prev" (by decide)]; exact loc
  by_cases miss : u.l "cur" = 0
  · apply before (Ev.ite_false ?_ (o := ⟨g,u.l,false,0⟩) ⟨1,rfl⟩) rfl rfl
    · exact decision_safe ht hf (selected _ (fun _ _ => rfl) (fun ne => absurd miss ne))
    · simp [Cond.eval,cpuOf,Expr.eval,v,NONE,miss]
  · let t := upd u.l "nd" (g "enode" (u.l "cur"))
    apply before (Ev.ite_true ?_ (o := ⟨g,t,false,1⟩) ⟨1,rfl⟩) rfl rfl
    · exact decision_safe ht hf (selected t (fun _ h => upd_ne _ _ _ _ h) (fun _ => rfl))
    · simp [Cond.eval,cpuOf,Expr.eval,v,NONE,miss]

/-- The entire emitted section from lock acquisition to release,
including missing names, same-node and every refusal. No hypothesis
on the paths, the flags or which branch is taken. -/
theorem locked_safe (id : Nat) (ht : TOK g L) (hf : Forest g) (l : Loc) :
    Safe id g L (src l) (dst l) l locked := by
  obtain ⟨u,ev,hg,hr,loc,f⟩ := scan_run id "sd" "sn" "sl" "snm" (by decide) (by decide) l ht
  apply before ev hg hr
  apply check; intro hit
  have ne : u.l "cur" ≠ 0 := by simpa [Cond.eval,cpuOf,Expr.eval,v,NONE] using hit
  apply validate_safe id ht hf
  · exact ⟨_,loc.1.scan.mem ne,loc.2 ne,rfl⟩
  · unfold dst; rw [f "dd" (by decide),f "dnm" (by decide)]
  · unfold src; rw [f "sd" (by decide),f "snm" (by decide)]

/-- An existing target with NOREPLACE wins even over a trailing
slash or a second name for the same inode. -/
theorem noreplace (id : Nat) (g : Store) (h : l "cur" ≠ 0) (nr : l "noreplace" ≠ 0) :
    Ev id decideMove g l ⟨g,upd l "er" (2^64-17),false,3⟩ := by
  exact Ev.ite_true (by simp [Cond.eval,cpuOf,Expr.eval,v,NONE,h,nr])
    (o := ⟨g,upd l "er" (2^64-17),false,1⟩) ⟨1,rfl⟩

theorem same_inode (id : Nat) (g : Store) (same : l "x" = l "nd") (nr : l "noreplace" = 0)
    (slash : l "ds" = 0 → l "slash" = 0) :
    Ev id decideMove g l ⟨g,l,false,3⟩ := by
  refine ⟨6, ?_⟩
  have ok : ¬ (l "ds" = 0 ∧ ¬ l "slash" = 0) := fun h => h.2 (slash h.1)
  simp [decideMove, guard, evalS, Cond.eval, cpuOf, Expr.eval, v, NONE, nr, same, ok]

/-- For a file with any number of aliases the only link count
written in the accounting phase is that of the displaced inode. -/
theorem file_counts (id : Nat) (g : Store) (l : Loc) (file : l "ds" = 0) :
    ∃ o, evalS id 16 finish g l = some o ∧
      ∀ i, o.g "nlink" i = if l "removed" ≠ 0 ∧ i = l "nd" then g "nlink" i - 1 else g "nlink" i := by
  by_cases h : l "removed" = 0 <;>
    simp [finish, retire, linkDelta, vnodeGet, vcntOf, nlinkOf, enodeOf, v,
      LIVE, NONE, seqs, evalS, atom, execInstr, cpuOf, Expr.eval, Cond.eval, h, file]
  intro i; split <;> simp_all

/-- info: 'Files.TmpfsDir.Rename.locked_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locked_safe
end Files.TmpfsDir.Rename
