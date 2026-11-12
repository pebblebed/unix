-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_step

/-!
# proc/proc_tree_sec.lean

The sections' runs: from `Stable` at a section's first instruction, a
guarded run (model/Run.lean, `Wp`) to its release with `Post` there,
within `BODY_MAX`. Each is the body's big step
(proc/proc_tree_run.lean) where the body is inlined (`Emb`), its
blind writes one instruction at a time under their guards, and the
op lemma (proc/proc_tree_ops.lean) for what the memory it ends with
does to the invariant. What a site knows of its own locals and of the
view its CPU has after the release is the site's to show (`hpost`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run

variable {n : Nat}

/-- An instruction that needs no guard. -/
def plainOK : Instr → Bool
  | .xchg _ _ _ => false
  | ins => secOK ins

theorem G.plain {V : Fin n → View} {k : Fin n} {ins : Instr} (h : plainOK ins = true)
    (g : Store) (c : Cpu) : G V k g c ins := by
  cases ins <;> simp [plainOK] at h <;> exact ⟨h, trivial⟩

/-- Code none of whose instructions needs a guard. -/
theorem G.code {V : Fin n → View} {k : Fin n} {code : List Instr} (h : code.all plainOK = true) :
    ∀ ins, ins ∈ code → ∀ g c, G V k g c ins :=
  fun ins hin g c => G.plain (List.all_eq_true.1 h ins hin) g c

theorem body_max_ge : 40 + 6 * Table.NPROC + 8 * NTHR ≤ BODY_MAX := by
  unfold BODY_MAX; omega

/-- A guarded write of a thread record's word. -/
theorem G.thr {V : Fin n → View} {k : Fin n} {g : Store} {c : Cpu} {x : String} {r : Ref} {e : Expr}
    (hs : secOK (.xchg x r e) = true) (hn : r.name ≠ "used") (hg : GT V k g (r.eval c)) :
    G V k g c (.xchg x r e) := by
  refine ⟨hs, ?_⟩
  exact ⟨fun hu => absurd hu hn, fun _ => hg⟩

/-- A guarded free of a group record. -/
theorem G.used {V : Fin n → View} {k : Fin n} {g : Store} {c : Cpu} {x : String} {r : Ref} {e : Expr}
    (hs : secOK (.xchg x r e) = true) (hn : r.name = "used") (hg : GU V k g (r.eval c)) :
    G V k g c (.xchg x r e) := by
  refine ⟨hs, ?_⟩
  exact ⟨fun _ => hg, fun hu => absurd hn hu⟩

section
variable {prog : List Instr} {G : Store → Cpu → Instr → Prop}

/-- One exchange, guarded. -/
theorem wp_xchg {b id : Nat} {l : String → Nat} {g : Store} {x : String} {r : Ref} {e : Expr}
    (hi : prog[b]? = some (.xchg x r e)) (hG : G g ⟨b, id, l⟩ (.xchg x r e)) :
    Wp prog G 1 (g, ⟨b, id, l⟩) (fun s' => s' =
      (g.set r.name (r.eval ⟨b, id, l⟩) (e.eval ⟨b, id, l⟩),
        ⟨b + 1, id, upd l x (g r.name (r.eval ⟨b, id, l⟩))⟩)) :=
  Wp.one (s := (g, ⟨b, id, l⟩)) (ins := .xchg x r e) hi rfl hG

/-- A run to one state, then a run from it. -/
theorem Wp.cons {j B : Nat} {s s1 : Store × Cpu} {post : Store × Cpu → Prop}
    (h1 : Wp prog G j s (fun s' => s' = s1)) (h2 : ∃ m, m ≤ B ∧ Wp prog G m s1 post) :
    ∃ m, m ≤ j + B ∧ Wp prog G m s post :=
  Wp.bind (Nat.le_refl _) (Wp.mono (fun _ e => e ▸ h2) h1)

end

/-! ## Thread creation: the record made runnable and listed -/

theorem join_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat}
    (h1 : prog[b]? = some (.xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p")))
    (h2 : prog[b + 1]? = some (.xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1)))
    (he : Emb prog (compileAt joinS (b + 2) (b + 2)) (b + 2)) (hr : relPc (b + 5))
    (hst : Stable g V) (hl : l "l" = 1)
    (ho : (V k).owes = l "p") (hp0 : l "p" ≠ 0) (ht : (V k).thand = l "tj") (ht0 : l "tj" ≠ 0)
    (htn : l "tj" ≤ NTHR) (hpost : ∀ l' w, (∀ x, x ≠ "_" → x ≠ "tf" → l' x = l x) →
      CpuOK (afterRel ⟨b + 5, k, l'⟩ w) ∧
      view (afterRel ⟨b + 5, k, l'⟩ w) = { V k with owes := 0, thand := 0 }) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨t0, tu⟩ := hT.tha.th0 k (ht ▸ ht0)
  rw [ht] at t0 tu
  have hgt : ∀ g' : Store, g' "trun" (l "tj") = 0 → g' "tused" (l "tj") = 1 →
      GT V k g' (l "tj") := fun g' a b' => by
    refine ⟨ht0, a, b', fun j hj => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩⟩
    · exact hj (hT.tha.thinj j k (e.trans ht.symm) (e ▸ ht0))
    · have := hT.tha.td2 j (e ▸ ht0); rw [e, t0] at this; cases this
    · have := (hT.tha.run j (e ▸ ht0)).1; rw [e, t0] at this; cases this
  have w1 := wp_xchg (prog := prog) (G := G V k) (id := k) (l := l) (g := g) h1
    (G.thr rfl (by decide) (hgt g t0 tu))
  have w2 := wp_xchg (prog := prog) (G := G V k) (id := k) (l := upd l "_" (g "tgrp" (l "tj")))
    (g := g.set "tgrp" (l "tj") (l "p")) h2
    (G.thr rfl (by decide) (hgt _ (by simpa using t0) (by simpa using tu)))
  have hev := Ev.wp (prog := prog) (G := G V k) (b := b + 2) (r := b + 2)
    ⟨8, join_eval k ((g.set "tgrp" (l "tj") (l "p")).set "trun" (l "tj") 1)
      (upd (upd l "_" (g "tgrp" (l "tj"))) "_" ((g.set "tgrp" (l "tj") (l "p")) "trun" (l "tj")))⟩
    he (G.code (by rfl))
  suffices tail : Wp prog (G V k) 3 _ (Post V k) by
    obtain ⟨m, hm, hw⟩ := Wp.cons w1 (Wp.cons w2 ⟨3, Nat.le_refl _, tail⟩)
    exact ⟨m, by have := body_max_ge; omega, hw⟩
  refine Wp.mono ?_ hev
  rintro s3 rfl
  generalize hl2 : upd (upd l "_" (g "tgrp" (l "tj"))) "_"
    ((g.set "tgrp" (l "tj") (l "p")) "trun" (l "tj")) = l2
  have f : ∀ x, x ≠ "_" → l2 x = l x := fun x hx => by rw [← hl2]; simp [upd_apply, hx]
  show Post V k ((((g.set "tgrp" (l "tj") (l "p")).set "trun" (l "tj") 1).set "gnext" (l2 "tj")
      (((g.set "tgrp" (l "tj") (l "p")).set "trun" (l "tj") 1) "thr" (l2 "p"))).set "thr" (l2 "p")
      (l2 "tj"), ⟨b + 5, k, upd l2 "tf"
        (((g.set "tgrp" (l "tj") (l "p")).set "trun" (l "tj") 1) "thr" (l2 "p"))⟩)
  rw [f "tj" (by decide), f "p" (by decide)]
  have e : ((g.set "tgrp" (l "tj") (l "p")).set "trun" (l "tj") 1) "thr" (l "p") = g "thr" (l "p") := by
    simp
  rw [e]
  refine ⟨hr, rfl, by simp [upd_apply, f "l" (by decide), hl], fun w => ?_⟩
  obtain ⟨hok, hv⟩ := hpost (upd l2 "tf" (g "thr" (l "p"))) w
    (fun x h1 h2 => by simp [upd_apply, h2, f x h1])
  refine ⟨hok, ?_⟩
  rw [hv]
  exact ⟨⟨T, hT.join k ho hp0 ht ht0 htn⟩, hB.congr (by simp) (updV_keep V k _ (·.boot) rfl)⟩

/-! ## Sections with no blind write: the body's big step -/

/-- A plain section's run from its big step. -/
theorem sec_of_ev {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat} {s : Stmt}
    {o : Out} (hev : Ev k s g l o) (hret : o.ret = false) (he : Emb prog (compileAt s b b) b)
    (hplain : (compileAt s b b).all plainOK = true) (hn : o.n ≤ BODY_MAX)
    (hpost : Post V k (o.g, ⟨b + s.size, k, o.l⟩)) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) :=
  ⟨o.n, hn, Wp.mono (by rintro s' rfl; simpa [hret] using hpost) (hev.wp he (G.code hplain))⟩

theorem no_boot {V : Fin n → View} {g : Store} {T : List Nat} (hB : BootOK g V) (hT : TreeOK g V T)
    {p : Nat} (hp : p ∈ T) (c : Fin n) : (V c).boot = false := by
  cases hb : (V c).boot with
  | false => rfl
  | true => have := hB.zero c hb; have := hT.tab.pidle _ hp; omega

theorem table_len {g : Store} {T : List Nat} (h : TabOK g T) : T.length ≤ Table.NPROC :=
  VM.KvaRegion.nodup_length_le Table.NPROC T h.nd fun e he =>
    ⟨Nat.pos_of_ne_zero (h.ch.mem_ne_zero he), h.rng e he⟩

/-- `proc_tree_thread_in(p)` by a thread of `p`. -/
theorem threadIn_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat}
    (he : Emb prog (compileAt threadInS b b) b) (hr : relPc (b + threadInS.size))
    (hst : Stable g V) (hl : l "l" = 1) (hrun : (V k).run ≠ 0) (hgk : (V k).gk = true)
    (hg : (V k).grp = l "p") (ho : (V k).owes = 0)
    (hpost : ∀ l' w, (∀ x, x ≠ "id" → x ≠ "nt" → l' x = l x) →
      CpuOK (afterRel ⟨b + threadInS.size, k, l'⟩ w) ∧
      view (afterRel ⟨b + threadInS.size, k, l'⟩ w) = { V k with owes := l "p" }) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨hpT, -, hps, -, -⟩ := hT.run_group k hrun hgk
  rw [hg] at hpT hps
  obtain ⟨l', hev, -, hfr⟩ := threadIn_eval k g l
  refine sec_of_ev ⟨10, hev⟩ rfl he (by rfl) (by show 5 ≤ BODY_MAX; have := body_max_ge; omega)
    ⟨hr, rfl, by show l' "l" = 1; rw [hfr "l" (by decide) (by decide)]; exact hl, fun w => ?_⟩
  obtain ⟨hok, hv⟩ := hpost l' w hfr
  refine ⟨hok, ?_⟩
  rw [hv]
  exact ⟨⟨T, hT.threadIn k hpT hps ho⟩, BootOK.none fun c =>
    (updV_keep V k { V k with owes := l "p" } (·.boot) rfl c).trans (no_boot hB hT hpT c)⟩

/-- `proc_tree_enter(p, parent)`: by a thread of `parent`, or by the
booting CPU with no parent. -/
theorem enter_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat}
    (he : Emb prog (compileAt enterS b b) b) (hr : relPc (b + enterS.size))
    (hst : Stable g V) (hl : l "l" = 1) (hh : (V k).hand = l "p") (hP0 : l "p" ≠ 0)
    (hPn : l "p" ≤ Table.NPROC) (ho : (V k).owes = 0)
    (hpar : l "parent" ≠ 0 → (V k).run ≠ 0 ∧ (V k).gk = true ∧ (V k).grp = l "parent")
    (hboot : l "parent" = 0 → (V k).boot = true)
    (hpost : ∀ l' w, (∀ x, x ≠ "id" → x ≠ "h" → l' x = l x) →
      CpuOK (afterRel ⟨b + enterS.size, k, l'⟩ w) ∧
      view (afterRel ⟨b + enterS.size, k, l'⟩ w) =
        { V k with hand := 0, owes := l "p", boot := false }) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨l', n1, hev, hn1, -, hfr⟩ := enter_ev k g l
  refine sec_of_ev hev rfl he (by rfl) (by show n1 ≤ BODY_MAX; have := body_max_ge; omega)
    ⟨hr, rfl, by show l' "l" = 1; rw [hfr "l" (by decide) (by decide)]; exact hl, fun w => ?_⟩
  obtain ⟨hok, hv⟩ := hpost l' w hfr
  refine ⟨hok, ?_⟩
  rw [hv]
  have hT' := (hT.enter k hh hP0 hPn ho (fun hp => by
      obtain ⟨a, b', c⟩ := hpar hp
      obtain ⟨x, -, y, -, -⟩ := hT.run_group k a b'
      rw [c] at x y; exact ⟨x, y⟩) (fun hp => hB.zero k (hboot hp))).reboot k false
  rw [upd_upd] at hT'
  simp only [upd_same] at hT'
  refine ⟨⟨_, hT'⟩, BootOK.none fun c => ?_⟩
  by_cases hck : c = k
  · subst hck; simp
  · rw [upd_ne _ _ _ _ hck]
    by_cases hp : l "parent" = 0
    · cases hb : (V c).boot with
      | false => rfl
      | true => exact absurd (hB.one c k hb (hboot hp)) hck
    · obtain ⟨a, b', -⟩ := hpar hp
      obtain ⟨x, -, -, -, -⟩ := hT.run_group k a b'
      exact no_boot hB hT x c

/-- The lookup's section: the counter read, the lookup, its label. -/
def findSec : Stmt :=
  .seq (.load "wb" Table.npidR)
    (.seq (.call "proc_table_find(want)" Table.findS) (.label "found"))

theorem find_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat}
    (he : Emb prog (compileAt findSec b b) b) (hr : relPc (b + findSec.size))
    (hst : Stable g V) (hl : l "l" = 1)
    (hpost : ∀ l' w, (∀ x, x ≠ "wb" → x ≠ "q" → x ≠ "qp" → l' x = l x) →
      CpuOK (afterRel ⟨b + findSec.size, k, l'⟩ w) ∧
      view (afterRel ⟨b + findSec.size, k, l'⟩ w) = V k) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨l1, n1, hev, hn1, hfr, -, -⟩ :=
    Table.find_ev k g (upd l "wb" (g "npid" 0)) T hT.tab.ch
  have e1 : Ev k (.load "wb" Table.npidR) g l ⟨g, upd l "wb" (g "npid" 0), false, 1⟩ := ⟨1, rfl⟩
  have e3 : Ev k (.label "found") g l1 ⟨g, l1, false, 1⟩ := ⟨1, rfl⟩
  have hall := Ev.seq e1 rfl (Ev.seq (Ev.call (tx := "proc_table_find(want)") hev) rfl e3)
  have hlen := table_len hT.tab
  have hN : Table.NPROC = 4 := rfl
  have hfr' : ∀ x, x ≠ "wb" → x ≠ "q" → x ≠ "qp" → l1 x = l x := fun x a b' c => by
    rw [hfr x b' c]; simp [upd_apply, a]
  refine sec_of_ev hall rfl he (by rfl)
    (by show 1 + (n1 + 1) ≤ BODY_MAX; have := body_max_ge; omega)
    ⟨hr, rfl, by show l1 "l" = 1; rw [hfr' "l" (by decide) (by decide) (by decide)]; exact hl,
      fun w => ?_⟩
  show CpuOK (afterRel ⟨b + findSec.size, k, l1⟩ w) ∧
    Stable g (upd V k (view (afterRel ⟨b + findSec.size, k, l1⟩ w)))
  obtain ⟨hok, hv⟩ := hpost l1 w hfr'
  refine ⟨hok, ?_⟩
  rw [hv, upd_id]
  exact ⟨⟨T, hT⟩, hB⟩

/-- The wait's section: the scan, and the reap of what it found. -/
def waitSec : Stmt :=
  .seq scanS (.ite (.ne (.var "z") Table.cNULL) (.call "proc_tree_reap(p, z)" reapS) .skip)

theorem wait_run {V : Fin n → View} {k : Fin n} {g : Store} {l : String → Nat} {b : Nat}
    (he : Emb prog (compileAt waitSec b b) b) (hr : relPc (b + waitSec.size))
    (hst : Stable g V) (hl : l "l" = 1) (hrun : (V k).run ≠ 0) (hgk : (V k).gk = true)
    (hg : (V k).grp = l "p") (hh0 : (V k).hand = 0)
    (hpost : ∀ l' w, (∀ x, x ≠ "z" → x ≠ "c" → x ≠ "cs" → x ≠ "zn" → x ≠ "prev" → x ≠ "q" →
        l' x = l x) →
      CpuOK (afterRel ⟨b + waitSec.size, k, l'⟩ w) ∧
      view (afterRel ⟨b + waitSec.size, k, l'⟩ w) = { V k with hand := l' "z" }) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G V k) m (g, ⟨b, k, l⟩) (Post V k) := by
  obtain ⟨⟨T, hT⟩, hB⟩ := hst
  obtain ⟨hpT, -, -, -, -⟩ := hT.run_group k hrun hgk
  rw [hg] at hpT
  obtain ⟨K, hcK, hndK, hmK⟩ := hT.fam.kids _ hpT
  have hN : Table.NPROC = 4 := rfl
  have hKlen : K.length ≤ Table.NPROC :=
    VM.KvaRegion.nodup_length_le Table.NPROC K hndK fun e he =>
      ⟨Nat.pos_of_ne_zero (hT.tab.ch.mem_ne_zero ((hmK e).1 he).1), hT.tab.rng e ((hmK e).1 he).1⟩
  obtain ⟨l1, n1, hscan, hn1, hfr1, hz1, -⟩ := scan_ev k g l K hcK
  by_cases hz : l1 "z" = 0
  · have hall := Ev.seq hscan rfl
      (Ev.ite_false (t := .call "proc_tree_reap(p, z)" reapS)
        (c := .ne (.var "z") Table.cNULL) (e := .skip) (id := k) (g := g) (l := l1)
        (by simp [Cond.eval, Expr.eval, Table.cNULL, cpuOf, hz]) ⟨1, rfl⟩)
    refine sec_of_ev hall rfl he (by rfl)
      (by show n1 + (0 + 1) ≤ BODY_MAX; have := body_max_ge; omega)
      ⟨hr, rfl, by show l1 "l" = 1; rw [hfr1 "l" (by decide) (by decide) (by decide)]; exact hl,
        fun w => ?_⟩
    show CpuOK (afterRel ⟨b + waitSec.size, k, l1⟩ w) ∧
      Stable g (upd V k (view (afterRel ⟨b + waitSec.size, k, l1⟩ w)))
    obtain ⟨hok, hv⟩ := hpost l1 w (fun x a b' c _ _ _ => hfr1 x a b' c)
    refine ⟨hok, ?_⟩
    have e : ({ V k with hand := l1 "z" } : View) = V k := by
      rw [hz, ← hh0]
    rw [hv, e, upd_id]
    exact ⟨⟨T, hT⟩, hB⟩
  · obtain ⟨hzK, hzw⟩ := hz1 hz
    obtain ⟨hzT, hzp⟩ := (hmK _).1 hzK
    obtain ⟨A, TA, hsA, hAne, hA0, hsT, hTne, hT0, hlA, hlT, T', hT'⟩ :=
      hT.reap k hpT hzT hzp hzw.1
    have hp1 : l1 "p" = l "p" := hfr1 "p" (by decide) (by decide) (by decide)
    obtain ⟨l2, n2, hreap, hn2, hfr2⟩ :=
      reap_ev k g l1 A TA rfl hz (by rw [hp1]; exact hsA) hAne hA0 hsT hTne hT0
    have hall := Ev.seq hscan rfl
      (Ev.ite_true (c := .ne (.var "z") Table.cNULL) (e := .skip) (id := k) (g := g) (l := l1)
        (by simp [Cond.eval, Expr.eval, Table.cNULL, cpuOf, hz])
        (Ev.call (tx := "proc_tree_reap(p, z)") hreap))
    have hz2 : l2 "z" = l1 "z" := hfr2 "z" (by decide) (by decide) (by decide)
    refine sec_of_ev hall rfl he (by rfl)
      (by show n1 + (n2 + 2) ≤ BODY_MAX; unfold BODY_MAX; omega)
      ⟨hr, rfl, by
        show l2 "l" = 1
        rw [hfr2 "l" (by decide) (by decide) (by decide),
          hfr1 "l" (by decide) (by decide) (by decide)]; exact hl, fun w => ?_⟩
    show CpuOK (afterRel ⟨b + waitSec.size, k, l2⟩ w) ∧
      Stable (tableOff (childOff g (l1 "p") (l1 "z") A) (l1 "z") TA)
        (upd V k (view (afterRel ⟨b + waitSec.size, k, l2⟩ w)))
    obtain ⟨hok, hv⟩ := hpost l2 w (fun x a b' c d e f => by rw [hfr2 x d e f, hfr1 x a b' c])
    refine ⟨hok, ?_⟩
    rw [hv, hz2]
    refine ⟨⟨T', by rw [hp1]; exact hT'⟩, hB.congr ?_ (updV_keep V k _ (·.boot) rfl)⟩
    rw [tableOff_other _ _ _ _ _ (by decide) (by decide),
      childOff_other _ _ _ _ _ _ (by decide) (by decide)]

end Proc.Tree
