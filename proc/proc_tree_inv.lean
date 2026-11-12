-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import proc.proc_tree_run

/-!
# proc/proc_tree_inv.lean

The parentage tree's invariant, with no program in sight: what holds
of memory and the CPUs' views outside every section of proc_lock
(`Stable`), and what each body's change of memory does to it.
proc/proc_tree_sim.py checks the same clauses on executions; PLAN.md's
proof backlog has why the list clause is stated without the CPUs.

`Stable` is five parts, each reading its own words, so a body that
writes the words of one carries the others by congruence:

* `TabOK`: the table (proc/proc_table_inv.lean's clauses);
* `FamOK`: states, the children's lists against the parent words, a
  parent live and of the lower pid, a zombie with a parent, init;
* `ThrOK`: a group's list of threads is exactly the threads created
  in it whose `trun` is not 0 and that are in no CPU's hand, its
  count the list's length plus the creators that have counted and
  not listed, and it is live exactly while the count is not 0;
* `RecOK`: a record in a CPU's hand is allocated, off the table and
  in no other hand, and the table's records are allocated;
* `ThandOK`: the same of a thread record, with what `trun` says of
  it for each way a CPU can hold one.

A CPU's view is what it holds that memory does not say: the group it
has counted a thread for and not yet listed it (`owes`); the group
record in its hand (`hand`); the thread record it has allocated and
not listed, or has ended (`thand`); the thread it runs and has taken
off its group's list, still marked running (`tdead`); the thread it
runs (`run`), and that thread's group once it has read it (`grp`,
`gk`); and that it is the CPU the kernel starts init on and has not
yet entered it (`boot`). Each is 0 for none.

A CPU outside the sections changes memory and its view together in
nine ways (`Env`): it allocates or frees a record of either kind,
takes up a runnable thread, reads its group, clears the mark of the
thread it has ended, or gives up starting init. `TreeOK.env` is that each keeps the
invariant; a section's result is stated over the views, so the same
theorem carries it past another CPU's step.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model
open VM.KvaRegion (Seg)
open Proc.Table (Nal)

/-! ## Views and sums over them -/

structure View where
  owes  : Nat
  hand  : Nat
  thand : Nat
  tdead : Nat
  run   : Nat
  grp   : Nat
  gk    : Bool
  boot  : Bool

/-- The sum over the CPUs of `f` of each one's view. -/
def vsum {n : Nat} (V : Fin n → View) (f : View → Nat) : Nat :=
  ((List.finRange n).map (fun c => f (V c))).sum

theorem sum_map_updV {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (f : View → Nat) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map (fun c => f (upd V k v' c))).sum + (if k ∈ L then f (V k) else 0) =
      (L.map (fun c => f (V c))).sum + (if k ∈ L then f v' else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_updV V k v' f L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true, upd_same]
      omega
    · have hu : upd V k v' a = V a := upd_ne _ _ _ _ hak
      have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, hu]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU's view changing moves the sum by the difference. -/
theorem vsum_upd {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (f : View → Nat) :
    vsum (upd V k v') f + f (V k) = vsum V f + f v' := by
  have := sum_map_updV V k v' f (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at this
  exact this

/-- The creators that have counted a thread of `p` and not listed it. -/
def owing {n : Nat} (V : Fin n → View) (p : Nat) : Nat :=
  vsum V (fun v => if v.owes = p then 1 else 0)

/-! ## The four parts -/

/-- The table. -/
structure TabOK (g : Store) (T : List Nat) : Prop where
  ch     : Chain (Nal g) (g "all" 0) T
  nd     : T.Nodup
  rng    : ∀ p, p ∈ T → p ≤ Table.NPROC
  pidle  : ∀ p, p ∈ T → 1 ≤ g "pid" p ∧ g "pid" p ≤ g "npid" 0
  pidinj : ∀ p q, p ∈ T → q ∈ T → g "pid" p = g "pid" q → p = q

/-- States and the tree. -/
structure FamOK (g : Store) (T : List Nat) : Prop where
  st    : ∀ p, p ∈ T → g "st" p = 1 ∨ g "st" p = 2
  kids  : ∀ p, p ∈ T → ∃ K, Chain (Lnk g "sib") (g "kids" p) K ∧ K.Nodup ∧
            ∀ c, c ∈ K ↔ (c ∈ T ∧ g "par" c = p)
  par   : ∀ c, c ∈ T → g "par" c ≠ 0 →
            g "par" c ∈ T ∧ g "st" (g "par" c) = 1 ∧ g "pid" (g "par" c) < g "pid" c
  zpar  : ∀ z, z ∈ T → g "st" z = 2 → g "par" z ≠ 0
  init1 : g "initp" 0 ≠ 0 → g "initp" 0 ∈ T ∧ g "st" (g "initp" 0) = 1 ∧ g "pid" (g "initp" 0) = 1 ∧
            g "par" (g "initp" 0) = 0 ∧ ∀ c, c ∈ T → c ≠ g "initp" 0 → g "par" c ≠ 0
  init0 : g "initp" 0 = 0 → ∀ p, p ∈ T → ¬ (g "pid" p = 1 ∧ g "st" p = 1)

/-- A thread that counts: marked, and not taken off its list by the
CPU that runs it. -/
def Alive {n : Nat} (g : Store) (V : Fin n → View) (m : Nat) : Prop :=
  m ≠ 0 ∧ g "trun" m ≠ 0 ∧ ∀ c, (V c).tdead ≠ m

/-- The groups' threads. -/
structure ThrOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  thr   : ∀ p, p ∈ T → ∃ L, Chain (Lnk g "gnext") (g "thr" p) L ∧ L.Nodup ∧
            (∀ m, m ∈ L ↔ (Alive g V m ∧ g "tgrp" m = p)) ∧
            g "nthr" p = L.length + owing V p
  live  : ∀ p, p ∈ T → (g "st" p = 1 ↔ g "nthr" p ≠ 0)
  home  : ∀ m, Alive g V m → g "tgrp" m ∈ T
  owes  : ∀ c, (V c).owes ≠ 0 → (V c).owes ∈ T

/-- The group records in hand. -/
structure RecOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  off   : ∀ c, (V c).hand ≠ 0 → (V c).hand ∉ T
  used  : ∀ p, p ∈ T → g "used" p = 1
  hused : ∀ c, (V c).hand ≠ 0 → g "used" (V c).hand = 1
  hinj  : ∀ c c', (V c).hand = (V c').hand → (V c).hand ≠ 0 → c = c'

/-- The thread records the CPUs hold, each way of holding one. -/
structure ThandOK {n : Nat} (g : Store) (V : Fin n → View) : Prop where
  tused : ∀ m, g "trun" m ≠ 0 → g "tused" m = 1
  th0   : ∀ c, (V c).thand ≠ 0 → g "trun" (V c).thand = 0 ∧ g "tused" (V c).thand = 1
  thinj : ∀ c c', (V c).thand = (V c').thand → (V c).thand ≠ 0 → c = c'
  td2   : ∀ c, (V c).tdead ≠ 0 → g "trun" (V c).tdead = 2
  tdinj : ∀ c c', (V c).tdead = (V c').tdead → (V c).tdead ≠ 0 → c = c'
  run   : ∀ c, (V c).run ≠ 0 → g "trun" (V c).run = 2 ∧ (∀ c', (V c').tdead ≠ (V c).run) ∧
            ((V c).gk = true → g "tgrp" (V c).run = (V c).grp)
  rinj  : ∀ c c', (V c).run = (V c').run → (V c).run ≠ 0 → c = c'
  rng   : ∀ m, g "trun" m ≠ 0 → m ≤ NTHR

/-- Everything in order outside the sections. -/
structure TreeOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  tab  : TabOK g T
  fam  : FamOK g T
  thr  : ThrOK g V T
  hand : RecOK g V T
  tha  : ThandOK g V

/-- Before the kernel has entered init nothing has an id, and one CPU
at most is the one that will. -/
structure BootOK {n : Nat} (g : Store) (V : Fin n → View) : Prop where
  zero : ∀ c, (V c).boot = true → g "npid" 0 = 0
  one  : ∀ c c', (V c).boot = true → (V c').boot = true → c = c'

def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop := (∃ T, TreeOK g V T) ∧ BootOK g V

theorem BootOK.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} (h : BootOK g V)
    (e : g' "npid" 0 = g "npid" 0) (v : ∀ c, (V' c).boot = (V c).boot) : BootOK g' V' :=
  ⟨fun c hc => by rw [e]; exact h.zero c (by rw [← v]; exact hc),
   fun c c' hc hc' => h.one c c' (by rw [← v]; exact hc) (by rw [← v]; exact hc')⟩

/-- With no CPU about to boot, nothing to keep. -/
theorem BootOK.none {n : Nat} {g : Store} {V : Fin n → View} (h : ∀ c, (V c).boot = false) :
    BootOK g V :=
  ⟨fun c hc => by rw [h c] at hc; exact absurd hc (by decide),
   fun c _ hc => by rw [h c] at hc; exact absurd hc (by decide)⟩

/-! ## Each part reads its own words -/

theorem lnk_chain_frame {g g' : Store} {link : String} {h : Nat} {L : List Nat}
    (hc : Chain (Lnk g link) h L) (he : ∀ a, a ∈ L → g' link a = g link a) :
    Chain (Lnk g' link) h L :=
  hc.congr_on fun a ha b => by simp [Lnk, he a ha]

theorem TabOK.congr {g g' : Store} {T : List Nat} (h : TabOK g T)
    (e1 : g' "all" 0 = g "all" 0) (e2 : ∀ a, g' "nall" a = g "nall" a)
    (e3 : ∀ a, g' "pid" a = g "pid" a) (e4 : g' "npid" 0 = g "npid" 0) : TabOK g' T := by
  refine ⟨?_, h.nd, h.rng, ?_, ?_⟩
  · rw [e1]; exact Table.chain_frame h.ch fun a _ => e2 a
  · intro p hp; rw [e3, e4]; exact h.pidle p hp
  · intro p q hp hq; rw [e3, e3]; exact h.pidinj p q hp hq

theorem FamOK.congr {g g' : Store} {T : List Nat} (h : FamOK g T)
    (e1 : ∀ a, g' "st" a = g "st" a) (e2 : ∀ a, g' "kids" a = g "kids" a)
    (e3 : ∀ a, g' "sib" a = g "sib" a) (e4 : ∀ a, g' "par" a = g "par" a)
    (e5 : ∀ a, g' "pid" a = g "pid" a) (e6 : g' "initp" 0 = g "initp" 0) : FamOK g' T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [e1]; exact h.st p hp
  · intro p hp
    obtain ⟨K, hc, hnd, hm⟩ := h.kids p hp
    exact ⟨K, by rw [e2]; exact lnk_chain_frame hc fun a _ => e3 a, hnd, fun c => by rw [e4]; exact hm c⟩
  · intro c hc; simp only [e1, e4, e5]; exact h.par c hc
  · intro z hz; rw [e1, e4]; exact h.zpar z hz
  · simp only [e1, e4, e5, e6]; exact h.init1
  · simp only [e1, e5, e6]; exact h.init0

theorem owing_congr {n : Nat} {V V' : Fin n → View} (eo : ∀ c, (V' c).owes = (V c).owes) (p : Nat) :
    owing V' p = owing V p := by
  simp only [owing, vsum, eo]

/-- The threads' part reads the views through who is alive and who
owes. -/
theorem ThrOK.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} {T : List Nat} (h : ThrOK g V T)
    (e1 : ∀ a, g' "thr" a = g "thr" a) (e2 : ∀ a, g' "gnext" a = g "gnext" a)
    (e3 : ∀ a, g' "nthr" a = g "nthr" a) (e4 : ∀ a, g' "st" a = g "st" a)
    (e5 : ∀ a, g' "tgrp" a = g "tgrp" a) (ea : ∀ m, Alive g' V' m ↔ Alive g V m)
    (eo : ∀ c, (V' c).owes = (V c).owes) : ThrOK g' V' T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr p hp
    exact ⟨L, by rw [e1]; exact lnk_chain_frame hc fun a _ => e2 a, hnd,
      fun m => by rw [ea, e5]; exact hm m, by rw [e3, owing_congr eo]; exact hn⟩
  · intro p hp; rw [e4, e3]; exact h.live p hp
  · intro m hm; rw [e5]; exact h.home m ((ea m).1 hm)
  · intro c hc; rw [eo] at hc ⊢; exact h.owes c hc

theorem RecOK.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} {T : List Nat} (h : RecOK g V T)
    (eu : ∀ a, g' "used" a = g "used" a) (eh : ∀ c, (V' c).hand = (V c).hand) : RecOK g' V' T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; rw [eh]; exact h.off c
  · intro p hp; rw [eu]; exact h.used p hp
  · intro c; rw [eh, eu]; exact h.hused c
  · intro c c'; rw [eh, eh]; exact h.hinj c c'

theorem ThandOK.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} (h : ThandOK g V)
    (e1 : ∀ a, g' "trun" a = g "trun" a) (e2 : ∀ a, g' "tused" a = g "tused" a)
    (e3 : ∀ a, g' "tgrp" a = g "tgrp" a) (v1 : ∀ c, (V' c).thand = (V c).thand)
    (v2 : ∀ c, (V' c).tdead = (V c).tdead) (v3 : ∀ c, (V' c).run = (V c).run)
    (v4 : ∀ c, (V' c).gk = true → (V c).gk = true ∧ (V' c).grp = (V c).grp) : ThandOK g' V' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rw [e1, e2]; exact h.tused m
  · intro c; rw [v1, e1, e2]; exact h.th0 c
  · intro c c'; rw [v1, v1]; exact h.thinj c c'
  · intro c; rw [v2, e1]; exact h.td2 c
  · intro c c'; rw [v2, v2]; exact h.tdinj c c'
  · intro c hc
    rw [v3] at hc ⊢
    obtain ⟨a, b, d⟩ := h.run c hc
    refine ⟨by rw [e1]; exact a, fun c' => by rw [v2]; exact b c', fun hk => ?_⟩
    obtain ⟨hk', hg⟩ := v4 c hk
    rw [e3, hg]; exact d hk'
  · intro c c'; rw [v3, v3]; exact h.rinj c c'
  · intro m; rw [e1]; exact h.rng m

/-- Zeroed memory, every view empty: nothing on the table. -/
theorem TreeOK.init {n : Nat} (V : Fin n → View) (hv : ∀ c, (V c).owes = 0 ∧ (V c).hand = 0 ∧
    (V c).thand = 0 ∧ (V c).tdead = 0 ∧ (V c).run = 0) : TreeOK (fun _ _ => 0) V [] where
  tab := ⟨.nil, List.nodup_nil, by simp, by simp, by simp⟩
  fam := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  thr := ⟨by simp, by simp, fun m hm => absurd rfl hm.2.1, fun c hc => absurd (hv c).1 hc⟩
  hand := ⟨fun c hc => absurd (hv c).2.1 hc, by simp, fun c hc => absurd (hv c).2.1 hc,
    fun c _ _ hc => absurd (hv c).2.1 hc⟩
  tha := ⟨by simp, fun c hc => absurd (hv c).2.2.1 hc, fun c _ _ hc => absurd (hv c).2.2.1 hc,
    fun c hc => absurd (hv c).2.2.2.1 hc, fun c _ _ hc => absurd (hv c).2.2.2.1 hc,
    fun c hc => absurd (hv c).2.2.2.2 hc, fun c _ _ hc => absurd (hv c).2.2.2.2 hc, by simp⟩

/-! ## Another CPU's step outside the sections -/

/-- The words only a section reads or writes. -/
def lockWord (x : String) : Bool :=
  x == "all" || x == "nall" || x == "pid" || x == "npid" || x == "st" || x == "nthr" || x == "thr" ||
  x == "gnext" || x == "par" || x == "kids" || x == "sib" || x == "initp"

/-- The words the invariant reads: those, and four a CPU outside the
sections reads or writes too. -/
def treeWord (x : String) : Bool :=
  lockWord x || x == "tgrp" || x == "trun" || x == "used" || x == "tused"

/-- Two memories that agree on them. -/
def Same (g g' : Store) : Prop := ∀ x i, treeWord x = true → g' x i = g x i

/-- What CPU `k` does outside the sections, to memory and to its
view. -/
inductive Env {n : Nat} (k : Fin n) (g : Store) (V : Fin n → View) : Store → (Fin n → View) → Prop
  | other {g' : Store} : Same g g' → Env k g V g' V
  | allocT (m : Nat) : g "tused" m = 0 →
      Env k g V (g.set "tused" m 1) (upd V k { V k with thand := m })
  | freeT : (V k).thand ≠ 0 →
      Env k g V (g.set "tused" (V k).thand 0) (upd V k { V k with thand := 0 })
  | allocP (p : Nat) : g "used" p = 0 →
      Env k g V (g.set "used" p 1) (upd V k { V k with hand := p })
  | freeP : (V k).hand ≠ 0 →
      Env k g V (g.set "used" (V k).hand 0) (upd V k { V k with hand := 0 })
  | take (a : Nat) : a ≠ 0 → g "trun" a = 1 →
      Env k g V (g.set "trun" a 2) (upd V k { V k with run := a, gk := false })
  | grp (v : Nat) : g "tgrp" (V k).run = v →
      Env k g V g (upd V k { V k with grp := v, gk := true })
  | dead : (V k).tdead ≠ 0 →
      Env k g V (g.set "trun" (V k).tdead 0) (upd V k { V k with tdead := 0, thand := (V k).tdead })
  | unboot : Env k g V g (upd V k { V k with boot := false })

theorem upd_comm {α β : Type} [DecidableEq α] (f : α → β) {a b : α} (hab : a ≠ b) (x y : β) :
    upd (upd f a x) b y = upd (upd f b y) a x := by
  funext c
  simp only [upd_apply]
  by_cases h1 : c = b
  · by_cases h2 : c = a
    · exact absurd (h2.symm.trans h1) hab
    · subst h1; simp [h2]
  · by_cases h2 : c = a
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- A step of `k` reads `k`'s view alone. -/
theorem Env.upd {n : Nat} {k me : Fin n} {g g' : Store} {V V' : Fin n → View}
    (h : Env k g V g' V') (hk : k ≠ me) (v : View) : Env k g (upd V me v) g' (upd V' me v) := by
  have e : Model.upd V me v k = V k := upd_ne _ _ _ _ hk
  have hc : ∀ w : View, Model.upd (Model.upd V k w) me v = Model.upd (Model.upd V me v) k w :=
    fun w => upd_comm V hk w v
  cases h with
  | other hs => exact .other hs
  | allocT m hm => rw [hc]; simpa only [e] using Env.allocT (k := k) (V := Model.upd V me v) m hm
  | freeT hm =>
    rw [hc]; simpa only [e] using Env.freeT (k := k) (g := g) (V := Model.upd V me v) (by rwa [e])
  | allocP p hp => rw [hc]; simpa only [e] using Env.allocP (k := k) (V := Model.upd V me v) p hp
  | freeP hp =>
    rw [hc]; simpa only [e] using Env.freeP (k := k) (g := g) (V := Model.upd V me v) (by rwa [e])
  | take a ha h1 => rw [hc]; simpa only [e] using Env.take (k := k) (V := Model.upd V me v) a ha h1
  | grp w hw =>
    rw [hc]; simpa only [e] using Env.grp (k := k) (g := g) (V := Model.upd V me v) w (by rwa [e])
  | dead hm =>
    rw [hc]; simpa only [e] using Env.dead (k := k) (g := g) (V := Model.upd V me v) (by rwa [e])
  | unboot => rw [hc]; simpa only [e] using Env.unboot (k := k) (g := g) (V := Model.upd V me v)

/-- A field of a view that the new view of `k` keeps is the same on
every CPU. -/
theorem updV_keep {n : Nat} {α : Type} (V : Fin n → View) (k : Fin n) (w : View) (f : View → α)
    (hw : f w = f (V k)) (c : Fin n) : f (Model.upd V k w c) = f (V c) := by
  by_cases hc : c = k
  · subst hc; simpa using hw
  · rw [upd_ne _ _ _ _ hc]

theorem Alive.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} {m : Nat}
    (e : (g' "trun" m ≠ 0) ↔ (g "trun" m ≠ 0)) (v : ∀ c, (V' c).tdead = (V c).tdead) :
    Alive g' V' m ↔ Alive g V m := by
  unfold Alive; rw [e]; simp only [v]

/-- The tree's invariant does not read which CPU boots. -/
theorem TreeOK.reboot {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) (b : Bool) : TreeOK g (Model.upd V k { V k with boot := b }) T :=
  ⟨h.tab, h.fam,
    h.thr.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => Alive.congr Iff.rfl (updV_keep V k _ (·.tdead) rfl)) (updV_keep V k _ (·.owes) rfl),
    h.hand.congr (fun _ => rfl) (updV_keep V k _ (·.hand) rfl),
    h.tha.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (updV_keep V k _ (·.thand) rfl)
      (updV_keep V k _ (·.tdead) rfl) (updV_keep V k _ (·.run) rfl) (fun c hk => by
        have a := updV_keep V k { V k with boot := b } (·.gk) rfl c
        have d := updV_keep V k { V k with boot := b } (·.grp) rfl c
        simp only at a d
        exact ⟨a ▸ hk, d⟩)⟩

/-- Nor the group a CPU that runs no thread has read. -/
theorem TreeOK.regrp {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) (hr : (V k).run = 0) (x : Nat) :
    TreeOK g (Model.upd V k { V k with grp := x }) T := by
  have v3 := updV_keep V k { V k with grp := x } (·.run) rfl
  have v2 := updV_keep V k { V k with grp := x } (·.tdead) rfl
  have v1 := updV_keep V k { V k with grp := x } (·.thand) rfl
  simp only at v1 v2 v3
  refine ⟨h.tab, h.fam,
    h.thr.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => Alive.congr Iff.rfl v2) (updV_keep V k _ (·.owes) rfl),
    h.hand.congr (fun _ => rfl) (updV_keep V k _ (·.hand) rfl), ?_⟩
  refine ⟨h.tha.tused, ?_, ?_, ?_, ?_, ?_, ?_, h.tha.rng⟩
  · intro c; rw [v1]; exact h.tha.th0 c
  · intro c c'; rw [v1, v1]; exact h.tha.thinj c c'
  · intro c; rw [v2]; exact h.tha.td2 c
  · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
  · intro c; rw [v3]; intro hc
    obtain ⟨a, b, d⟩ := h.tha.run c hc
    refine ⟨a, fun c' => by rw [v2]; exact b c', ?_⟩
    by_cases hck : c = k
    · subst hck; exact absurd hr hc
    · rw [upd_ne _ _ _ _ hck]; exact d
  · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'

/-- A step of another CPU outside the sections keeps the invariant,
with the same table. -/
theorem TreeOK.env {n : Nat} {k : Fin n} {g g' : Store} {V V' : Fin n → View} {T : List Nat}
    (h : TreeOK g V T) (he : Env k g V g' V') : TreeOK g' V' T := by
  cases he with
  | unboot => exact h.reboot k false
  | other hs =>
    exact ⟨h.tab.congr (hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (hs _ _ rfl),
      h.fam.congr (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl)
        (fun _ => hs _ _ rfl) (hs _ _ rfl),
      h.thr.congr (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl)
        (fun _ => hs _ _ rfl) (fun m => Alive.congr (by rw [hs "trun" m rfl]) (fun _ => rfl)) (fun _ => rfl),
      h.hand.congr (fun _ => hs _ _ rfl) (fun _ => rfl),
      h.tha.congr (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => hs _ _ rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)⟩
  | allocT m hm =>
    have h0 : g "trun" m = 0 := by
      cases ht : g "trun" m with
      | zero => rfl
      | succ j => have := h.tha.tused m (by omega); omega
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun x => Alive.congr (by simp) (updV_keep V k _ (·.tdead) rfl))
        (updV_keep V k _ (·.owes) rfl),
      h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl), ?_⟩
    have v2 := updV_keep V k { V k with thand := m } (·.tdead) rfl
    have v3 := updV_keep V k { V k with thand := m } (·.run) rfl
    have v4 := updV_keep V k { V k with thand := m } (·.gk) rfl
    have v5 := updV_keep V k { V k with thand := m } (·.grp) rfl
    simp only at v2 v3 v4 v5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : g "trun" x ≠ 0 := by simpa using hx
      by_cases e : x = m
      · simp [e]
      · simp [e, h.tha.tused x hx']
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; simp [h0]
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        have := h.tha.th0 c hc
        refine ⟨by simpa using this.1, ?_⟩
        by_cases e : (V c).thand = m <;> simp [e, this.2]
    · intro c c' hcc hc
      have key : ∀ d : Fin n, d ≠ k → (V d).thand ≠ 0 → (V d).thand ≠ m := fun d _ hd e => by
        have := (h.tha.th0 d hd).2; rw [e, hm] at this; cases this
      by_cases hck : c = k
      · by_cases hck' : c' = k
        · rw [hck, hck']
        · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc hc
          exact absurd hcc.symm (key c' hck' (by rw [← hcc]; exact hc))
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc
          exact absurd hcc (key c hck hc)
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.tha.thinj c c' hcc hc
    · intro c; rw [v2]; intro hc; simpa using h.tha.td2 c hc
    · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
    · intro c; rw [v3]; intro hc
      obtain ⟨a, b, d⟩ := h.tha.run c hc
      exact ⟨by simpa using a, fun c' => by rw [v2]; exact b c', by rw [v4, v5]; simpa using d⟩
    · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'
    · intro x hx; exact h.tha.rng x (by simpa using hx)
  | freeT hm =>
    obtain ⟨h0, -⟩ := h.tha.th0 k hm
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun x => Alive.congr (by simp) (updV_keep V k _ (·.tdead) rfl))
        (updV_keep V k _ (·.owes) rfl),
      h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl), ?_⟩
    have v2 := updV_keep V k { V k with thand := 0 } (·.tdead) rfl
    have v3 := updV_keep V k { V k with thand := 0 } (·.run) rfl
    have v4 := updV_keep V k { V k with thand := 0 } (·.gk) rfl
    have v5 := updV_keep V k { V k with thand := 0 } (·.grp) rfl
    simp only at v2 v3 v4 v5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : g "trun" x ≠ 0 := by simpa using hx
      have e : x ≠ (V k).thand := fun e => hx' (e ▸ h0)
      simp [e, h.tha.tused x hx']
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        have := h.tha.th0 c hc
        have e : (V c).thand ≠ (V k).thand := fun e => hck (h.tha.thinj c k e hc)
        exact ⟨by simpa using this.1, by simp [e, this.2]⟩
    · intro c c' hcc hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc; exact absurd hcc hc
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.tha.thinj c c' hcc hc
    · intro c; rw [v2]; intro hc; simpa using h.tha.td2 c hc
    · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
    · intro c; rw [v3]; intro hc
      obtain ⟨a, b, d⟩ := h.tha.run c hc
      exact ⟨by simpa using a, fun c' => by rw [v2]; exact b c', by rw [v4, v5]; simpa using d⟩
    · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'
    · intro x hx; exact h.tha.rng x (by simpa using hx)
  | allocP p hp =>
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun x => Alive.congr (by simp) (updV_keep V k _ (·.tdead) rfl))
        (updV_keep V k _ (·.owes) rfl), ?_,
      h.tha.congr (by simp) (by simp) (by simp) (updV_keep V k _ (·.thand) rfl)
        (updV_keep V k _ (·.tdead) rfl) (updV_keep V k _ (·.run) rfl) (fun c hk => by
          have a := updV_keep V k { V k with hand := p } (·.gk) rfl c
          have b := updV_keep V k { V k with hand := p } (·.grp) rfl c
          simp only at a b
          exact ⟨a ▸ hk, b⟩)⟩
    have hpT : p ∉ T := fun hm => by have := h.hand.used p hm; omega
    have key : ∀ d : Fin n, (V d).hand ≠ 0 → (V d).hand ≠ p := fun d hd e => by
      have := h.hand.hused d hd; rw [e, hp] at this; cases this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      by_cases hck : c = k
      · subst hck; simpa using hpT
      · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.hand.off c hc
    · intro q hq
      by_cases e : q = p
      · simp [e]
      · simp [e, h.hand.used q hq]
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        by_cases e : (V c).hand = p <;> simp [e, h.hand.hused c hc]
    · intro c c' hcc hc
      by_cases hck : c = k
      · by_cases hck' : c' = k
        · rw [hck, hck']
        · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc hc
          exact absurd hcc.symm (key c' (by rw [← hcc]; exact hc))
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc
          exact absurd hcc (key c hc)
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.hand.hinj c c' hcc hc
  | freeP hp =>
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun x => Alive.congr (by simp) (updV_keep V k _ (·.tdead) rfl))
        (updV_keep V k _ (·.owes) rfl), ?_,
      h.tha.congr (by simp) (by simp) (by simp) (updV_keep V k _ (·.thand) rfl)
        (updV_keep V k _ (·.tdead) rfl) (updV_keep V k _ (·.run) rfl) (fun c hk => by
          have a := updV_keep V k { V k with hand := 0 } (·.gk) rfl c
          have b := updV_keep V k { V k with hand := 0 } (·.grp) rfl c
          simp only at a b
          exact ⟨a ▸ hk, b⟩)⟩
    have hpT := h.hand.off k hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.hand.off c hc
    · intro q hq
      have e : q ≠ (V k).hand := fun e => hpT (e ▸ hq)
      simp [e, h.hand.used q hq]
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        have e : (V c).hand ≠ (V k).hand := fun e => hck (h.hand.hinj c k e hc)
        simp [e, h.hand.hused c hc]
    · intro c c' hcc hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc; exact absurd hcc hc
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.hand.hinj c c' hcc hc
  | take a ha h1 =>
    have v1 := updV_keep V k { V k with run := a, gk := false } (·.thand) rfl
    have v2 := updV_keep V k { V k with run := a, gk := false } (·.tdead) rfl
    simp only at v1 v2
    have hz : ∀ x, ((g.set "trun" a 2) "trun" x ≠ 0) ↔ (g "trun" x ≠ 0) := fun x => by
      by_cases e : x = a
      · simp [e, h1]
      · simp [e]
    have hne : ∀ x, g "trun" x ≠ 1 → (g.set "trun" a 2) "trun" x = g "trun" x := fun x hx => by
      have e : x ≠ a := fun e => hx (e ▸ h1)
      simp [e]
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun x => Alive.congr (hz x) v2) (updV_keep V k _ (·.owes) rfl),
      h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simpa using h.tha.tused x ((hz x).1 hx)
    · intro c; rw [v1]; intro hc
      have := h.tha.th0 c hc
      exact ⟨by rw [hne _ (by omega)]; exact this.1, by simpa using this.2⟩
    · intro c c'; rw [v1, v1]; exact h.tha.thinj c c'
    · intro c; rw [v2]; intro hc
      have := h.tha.td2 c hc
      rw [hne _ (by omega)]; exact this
    · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
    · intro c hc
      by_cases hck : c = k
      · subst hck
        simp only [upd_same]
        refine ⟨by simp, fun c' => ?_, by simp⟩
        rw [v2]; intro e
        have := h.tha.td2 c' (by rw [e]; exact ha)
        rw [e, h1] at this; cases this
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        obtain ⟨x, y, z⟩ := h.tha.run c hc
        exact ⟨by rw [hne _ (by omega)]; exact x, fun c' => by rw [v2]; exact y c', by simpa using z⟩
    · intro c c' hcc hc
      have key : ∀ d : Fin n, (V d).run ≠ 0 → (V d).run ≠ a := fun d hd e => by
        have := (h.tha.run d hd).1; rw [e, h1] at this; cases this
      by_cases hck : c = k
      · by_cases hck' : c' = k
        · rw [hck, hck']
        · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc hc
          exact absurd hcc.symm (key c' (by rw [← hcc]; exact hc))
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc
          exact absurd hcc (key c hc)
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.tha.rinj c c' hcc hc
    · intro x hx; exact h.tha.rng x ((hz x).1 hx)
  | grp v hv =>
    have v1 := updV_keep V k { V k with grp := v, gk := true } (·.thand) rfl
    have v2 := updV_keep V k { V k with grp := v, gk := true } (·.tdead) rfl
    have v3 := updV_keep V k { V k with grp := v, gk := true } (·.run) rfl
    simp only at v1 v2 v3
    refine ⟨h.tab, h.fam,
      h.thr.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun x => Alive.congr Iff.rfl v2) (updV_keep V k _ (·.owes) rfl),
      h.hand.congr (fun _ => rfl) (updV_keep V k _ (·.hand) rfl), ?_⟩
    refine ⟨h.tha.tused, ?_, ?_, ?_, ?_, ?_, ?_, h.tha.rng⟩
    · intro c; rw [v1]; exact h.tha.th0 c
    · intro c c'; rw [v1, v1]; exact h.tha.thinj c c'
    · intro c; rw [v2]; exact h.tha.td2 c
    · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
    · intro c; rw [v3]; intro hc
      obtain ⟨x, y, z⟩ := h.tha.run c hc
      refine ⟨x, fun c' => by rw [v2]; exact y c', ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact fun _ => hv
      · rw [upd_ne _ _ _ _ hck]; exact z
    · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'
  | dead hm =>
    have h2 := h.tha.td2 k hm
    have v3 := updV_keep V k { V k with tdead := 0, thand := (V k).tdead } (·.run) rfl
    have v4 := updV_keep V k { V k with tdead := 0, thand := (V k).tdead } (·.gk) rfl
    have v5 := updV_keep V k { V k with tdead := 0, thand := (V k).tdead } (·.grp) rfl
    simp only at v3 v4 v5
    have hother : ∀ x, x ≠ (V k).tdead → (g.set "trun" (V k).tdead 0) "trun" x = g "trun" x :=
      fun x hx => by simp [hx]
    have htd : ∀ c, c ≠ k → (Model.upd V k { V k with tdead := 0, thand := (V k).tdead } c).tdead
        = (V c).tdead := fun c hc => by rw [upd_ne _ _ _ _ hc]
    have hea : ∀ x, Alive (g.set "trun" (V k).tdead 0)
        (Model.upd V k { V k with tdead := 0, thand := (V k).tdead }) x ↔ Alive g V x := by
      intro x
      constructor
      · rintro ⟨x0, xr, xd⟩
        have e : x ≠ (V k).tdead := fun e => xr (by simp [e])
        refine ⟨x0, by rwa [hother x e] at xr, fun c => ?_⟩
        by_cases hck : c = k
        · rw [hck]; exact fun e' => e e'.symm
        · have := xd c; rwa [htd c hck] at this
      · rintro ⟨x0, xr, xd⟩
        have e : x ≠ (V k).tdead := fun e => xd k e.symm
        refine ⟨x0, by rwa [hother x e], fun c => ?_⟩
        by_cases hck : c = k
        · rw [hck]; simpa using fun e' : 0 = x => x0 e'.symm
        · rw [htd c hck]; exact xd c
    refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
      h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp) hea
        (updV_keep V k _ (·.owes) rfl),
      h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have e : x ≠ (V k).tdead := fun e => hx (by simp [e])
      rw [hother x e] at hx; simpa using h.tha.tused x hx
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢
        exact ⟨by simp, by simpa using h.tha.tused _ (by omega)⟩
      · rw [upd_ne _ _ _ _ hck] at hc ⊢
        have := h.tha.th0 c hc
        have e : (V c).thand ≠ (V k).tdead := fun e => by rw [e, h2] at this; cases this.1
        exact ⟨by rw [hother _ e]; exact this.1, by simpa using this.2⟩
    · intro c c' hcc hc
      have key : ∀ d : Fin n, (V d).thand ≠ 0 → (V d).thand ≠ (V k).tdead := fun d hd e => by
        have := (h.tha.th0 d hd).1; rw [e, h2] at this; cases this
      by_cases hck : c = k
      · by_cases hck' : c' = k
        · rw [hck, hck']
        · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc hc
          exact absurd hcc.symm (key c' (by rw [← hcc]; exact hc))
      · by_cases hck' : c' = k
        · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc
          exact absurd hcc (key c hc)
        · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
          exact h.tha.thinj c c' hcc hc
    · intro c hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · rw [htd c hck] at hc ⊢
        have e : (V c).tdead ≠ (V k).tdead := fun e => hck (h.tha.tdinj c k e hc)
        rw [hother _ e]; exact h.tha.td2 c hc
    · intro c c' hcc hc
      by_cases hck : c = k
      · subst hck; simp at hc
      · by_cases hck' : c' = k
        · subst hck'; rw [htd c hck] at hcc hc; simp only [upd_same] at hcc; exact absurd hcc hc
        · rw [htd c hck, htd c' hck'] at hcc; rw [htd c hck] at hc
          exact h.tha.tdinj c c' hcc hc
    · intro c; rw [v3]; intro hc
      obtain ⟨x, y, z⟩ := h.tha.run c hc
      have e : (V c).run ≠ (V k).tdead := fun e => y k e.symm
      refine ⟨by rw [hother _ e]; exact x, fun c' => ?_, by rw [v4, v5]; simpa using z⟩
      by_cases hck : c' = k
      · rw [hck]; simpa using fun e' : 0 = (V c).run => hc e'.symm
      · rw [htd c' hck]; exact y c'
    · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'
    · intro x hx
      have e : x ≠ (V k).tdead := fun e => hx (by simp [e])
      rw [hother x e] at hx; exact h.tha.rng x hx

/-- No step outside the sections writes the id counter or makes a CPU
the booting one. -/
theorem BootOK.env {n : Nat} {k : Fin n} {g g' : Store} {V V' : Fin n → View}
    (h : BootOK g V) (he : Env k g V g' V') : BootOK g' V' := by
  cases he with
  | other hs => exact h.congr (hs _ _ rfl) (fun _ => rfl)
  | allocT m hm => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | freeT hm => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | allocP p hp => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | freeP hp => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | take a ha h1 => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | grp v hv => exact h.congr rfl (updV_keep V k _ (·.boot) rfl)
  | dead hm => exact h.congr (by simp) (updV_keep V k _ (·.boot) rfl)
  | unboot =>
    refine ⟨fun c hc => ?_, fun c c' hc hc' => ?_⟩
    · by_cases hck : c = k
      · subst hck; simp at hc
      · rw [upd_ne _ _ _ _ hck] at hc; exact h.zero c hc
    · by_cases hck : c = k
      · subst hck; simp at hc
      · by_cases hck' : c' = k
        · subst hck'; simp at hc'
        · rw [upd_ne _ _ _ _ hck] at hc; rw [upd_ne _ _ _ _ hck'] at hc'; exact h.one c c' hc hc'

theorem Stable.env {n : Nat} {k : Fin n} {g g' : Store} {V V' : Fin n → View}
    (h : Stable g V) (he : Env k g V g' V') : Stable g' V' :=
  ⟨h.1.imp fun _ hT => hT.env he, h.2.env he⟩

end Proc.Tree
