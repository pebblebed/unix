-- Copyright 2026 Pebblebed Management Company, LLC.
import Std

/-!
# The V2 pager contract (proof only)

Page numbers by construction, exclusive bounds. A table owns one
reference per file record, even if two records name the same vnode.
Split acquires before publishing, cut transfers ownership of the
removed list to the caller for disposal. See doc/pager-design.md.
-/
set_option warningAsError true
namespace Pager

def top : Nat := 2^35

structure Area where
  lo : Nat
  hi : Nat
  vn : Option Nat
  handle : Option Nat
  off : Nat
  limit : Option Nat
  prot : Nat
  shared : Bool
  deriving DecidableEq

abbrev Table := List Area

def Fits (a b : Nat) : Table → Prop
  | [] => a ≤ b
  | v :: t => a ≤ v.lo ∧ v.lo < v.hi ∧ v.hi ≤ b ∧ Fits v.hi b t

def refs (n : Nat) : Table → Nat
  | [] => 0
  | v :: t => (if v.vn = some n then 1 else 0) + refs n t

variable {a b p q : Nat} {t u : Table}

theorem join (ht : Fits a p t) (hu : Fits p b u) :
    Fits a b (t ++ u) := by
  induction t generalizing a with
  | nil =>
    simp only [Fits] at ht
    cases u <;> simp only [List.nil_append, Fits] at * <;> grind
  | cons v t ih =>
    obtain ⟨h,l,r,s⟩ := ht
    have pb : p ≤ b := by cases u <;> simp only [Fits] at hu <;> omega
    exact ⟨h,l,by omega,ih s⟩

theorem refs_join (n : Nat) (x y : Table) :
    refs n (x ++ y) = refs n x + refs n y := by
  induction x <;> simp_all [refs, Nat.add_assoc]

def lookup (p : Nat) : Table → Option Area
  | [] => none
  | v :: r => if v.lo ≤ p ∧ p < v.hi then some v else lookup p r

theorem lookup_ok {v : Area} (ht : Fits a b t) (h : lookup p t = some v) :
    a ≤ v.lo ∧ v.lo ≤ p ∧ p < v.hi ∧ v.hi ≤ b ∧
    ∀ n, v.vn = some n → 0 < refs n t := by
  induction t generalizing a with
  | nil => contradiction
  | cons w t ih =>
    obtain ⟨l,m,r,s⟩ := ht
    simp only [lookup] at h
    split at h
    · cases h
      refine ⟨l, by omega, by omega, r, ?_⟩
      intro n e
      simp [refs,e]
      omega
    · obtain ⟨d,e,f,g,k⟩ := ih s h
      refine ⟨by omega,e,f,g,?_⟩
      intro n en
      have := k n en
      simp only [refs]
      omega

/-- The additional pin at an interior boundary. -/
def get (n p : Nat) (t : Table) : Nat :=
  match lookup p t with
  | none => 0
  | some v => if v.lo < p ∧ v.vn = some n then 1 else 0

def splitAtPage (p : Nat) : Table → Table × Table
  | [] => ([],[])
  | v :: r =>
    if p ≤ v.lo then ([],v :: r)
    else if v.hi ≤ p then
      let z := splitAtPage p r
      (v :: z.1,z.2)
    else ([{v with hi := p}], {v with lo := p, off := v.off + (p - v.lo)} :: r)

theorem split_ok (ht : Fits a b t) (l : a ≤ p) (r : p ≤ b) (n : Nat) :
    Fits a p (splitAtPage p t).1 ∧ Fits p b (splitAtPage p t).2 ∧
    refs n (splitAtPage p t).1 + refs n (splitAtPage p t).2 =
      refs n t + get n p t := by
  induction t generalizing a with
  | nil => exact ⟨l,r,rfl⟩
  | cons v t ih =>
    obtain ⟨d,e,f,s⟩ := ht
    simp only [splitAtPage]
    split
    · rename_i h
      have g : get n p (v :: t) = 0 := by
        unfold get
        split
        · rfl
        · rename_i w hw
          have := lookup_ok (a := p) (b := b) (t := v :: t) ⟨h,e,f,s⟩ hw
          simp [Nat.not_lt.mpr this.1]
      exact ⟨l,⟨h,e,f,s⟩,by simp [refs,g]⟩
    · split
      · rename_i h
        obtain ⟨x,y,z⟩ := ih s h
        refine ⟨⟨d,e,h,x⟩,y,?_⟩
        have g : get n p (v :: t) = get n p t := by
          simp [get,lookup,Nat.not_lt.mpr h]
        simp only [g,refs]
        omega
      · have h : v.lo < p := by omega
        have k : p < v.hi := by omega
        refine ⟨⟨d,h,Nat.le_refl _,Nat.le_refl _⟩,⟨Nat.le_refl _,k,f,s⟩,?_⟩
        simp [get,lookup,h,Nat.le_of_lt h,k,refs]
        omega

def change (prot : Nat) (t : Table) := t.map fun v => {v with prot}

theorem protect_ok (ht : Fits a b t) (prot n : Nat) :
    Fits a b (change prot t) ∧ refs n (change prot t) = refs n t := by
  induction t generalizing a with
  | nil => exact ⟨ht,rfl⟩
  | cons v t ih =>
    obtain ⟨d,e,f,s⟩ := ht
    obtain ⟨x,y⟩ := ih s
    exact ⟨⟨d,e,f,x⟩,congrArg (_ + ·) y⟩

/-- Empty replacement cuts, one record inserts or replaces. The
    caller supplies the new pins and puts the middle list. -/
theorem splice_ok (ht : Fits 0 top t) (l : p ≤ q) (r : q ≤ top)
    (hu : Fits p q u) (n : Nat) :
    let x := splitAtPage p t
    let y := splitAtPage q x.2
    Fits 0 top (x.1 ++ u ++ y.2) ∧
    refs n (x.1 ++ u ++ y.2) + refs n y.1 =
      refs n t + get n p t + get n q x.2 + refs n u := by
  obtain ⟨d,e,f⟩ := split_ok ht (Nat.zero_le p) (Nat.le_trans l r) n
  obtain ⟨i,j,k⟩ := split_ok e l r n
  exact ⟨join (join d hu) j, by simp only [refs_join]; omega⟩

/- Project one mm onto the faulting page. Step B observes the pinned
   vnode's rounded EOF with the read. A later resize neither revokes
   private copies nor changes that observation. Each attempt has a
   fresh id naming its private allocation lifetime. -/
structure World where
  table : Table
  eof : Nat → Nat   -- pages per vnode
  pte : Option (Nat × Nat)  -- allocation and effective protection

structure Ticket where
  v : Area
  node : Nat
  access : Nat   -- one of R, W, X as a bit index

def allows (v : Area) (k : Nat) : Bool := v.prot.testBit k

def Current (w : World) (p : Nat) (s : Ticket) : Prop :=
  lookup p w.table = some s.v ∧
  s.v.vn = some s.node ∧ allows s.v s.access = true ∧ w.pte = none

instance (w : World) (p : Nat) (s : Ticket) : Decidable (Current w p s) := by
  unfold Current
  infer_instance

def filePage (p : Nat) (s : Ticket) := s.v.off + (p - s.v.lo)

inductive Phase where
  | idle
  | pinned (s : Ticket)
  | reading (s : Ticket)
  | ready (s : Ticket) (ok : Bool) (eof : Nat)
  | done

inductive Lock where
  | mm | files | space

structure Slot where
  held : List Lock := []
  phase : Phase := .idle
  acquired : Option Nat := none
  released : Option Nat := none
  gets : Nat := 0
  puts : Nat := 0
  alloc : Nat := 0
  freed : Nat := 0
  installed : Nat := 0

def Slot.pin (c : Slot) (s : Ticket) : Slot :=
  {c with acquired := some s.node, held := [.mm], phase := .pinned s, gets := c.gets + 1}

def Slot.dropLock (c : Slot) (s : Ticket) : Slot :=
  {c with held := [], phase := .reading s}

def Slot.fetch (c : Slot) (s : Ticket) (ok : Bool) (eof : Nat) : Slot :=
  {c with phase := .ready s ok eof, alloc := c.alloc + 1}

def Slot.finish (c : Slot) (s : Ticket) (keep : Bool) : Slot :=
  {c with phase := .done, released := some s.node, puts := c.puts + 1,
          installed := c.installed + (if keep then 1 else 0),
          freed := c.freed + (if keep then 0 else 1)}

def ownsPin : Phase → Nat
  | .pinned _ | .reading _ | .ready .. => 1
  | _ => 0

def ownsFrame : Phase → Nat
  | .ready .. => 1
  | _ => 0

def Balanced (c : Slot) : Prop :=
  c.gets = c.puts + ownsPin c.phase ∧
  c.alloc = c.freed + c.installed + ownsFrame c.phase ∧
  c.alloc ≤ c.gets ∧ c.gets ≤ 1 ∧
  (c.phase = .idle → c.gets = 0) ∧
  (∀ s, c.phase = .pinned s → c.alloc = 0) ∧
  (∀ s, c.phase = .reading s → c.alloc = 0 ∧ c.held = [])

structure State where
  w : World
  jobs : Nat → Slot
  drops : Nat → Nat

def mapped (w : World) (j : Nat) : Nat :=
  if w.pte.map Prod.fst = some j then 1 else 0

def revoke (m : State) : Nat → Nat :=
  fun j => m.drops j + mapped m.w j

def setJob (m : State) (i : Nat) (c : Slot) (w : World) : State :=
  ⟨w, fun j => if j = i then c else m.jobs j, m.drops⟩

inductive Event where
  | start | unlock | read | oom | install | discard | edit | truncate

/-- Critical sections are atomic. The pinned phase models the local
    lock before release. Interference even there overapproximates
    real runs. A failed read still has a frame to give back. -/
inductive Step (p : Nat) (m : State) (i : Nat) : Event → State → Prop where
  | start (v : Area) (n k : Nat)
      (idle : (m.jobs i).phase = .idle) (empty : m.w.pte = none)
      (found : lookup p m.w.table = some v) (file : v.vn = some n)
      (can : allows v k = true) :
      Step p m i .start (setJob m i
        ((m.jobs i).pin ⟨v,n,k⟩) m.w)
  | unlock (s : Ticket) (h : (m.jobs i).phase = .pinned s) :
      Step p m i .unlock (setJob m i ((m.jobs i).dropLock s) m.w)
  | oom (s : Ticket) (h : (m.jobs i).phase = .reading s) :
      Step p m i .oom (setJob m i
        {m.jobs i with phase := .done, released := some s.node, puts := (m.jobs i).puts + 1} m.w)
  | read (s : Ticket) (ok : Bool) (h : (m.jobs i).phase = .reading s) :
      Step p m i .read (setJob m i ((m.jobs i).fetch s ok (m.w.eof s.node)) m.w)
  | install (s : Ticket) (sz : Nat) (h : (m.jobs i).phase = .ready s true sz)
      (data : filePage p s < sz) (valid : Current m.w p s) :
      Step p m i .install (setJob m i ((m.jobs i).finish s true)
        {m.w with pte := some (i,s.v.prot)})
  | discard (s : Ticket) (ok : Bool) (sz : Nat) (h : (m.jobs i).phase = .ready s ok sz)
      (lost : ¬ (ok = true ∧ filePage p s < sz ∧ Current m.w p s)) :
      Step p m i .discard (setJob m i ((m.jobs i).finish s false) m.w)
  | edit (t : Table) (wf : Fits 0 top t) :
      Step p m i .edit {m with drops := revoke m, w := {m.w with table := t, pte := none}}
  | truncate (n sz : Nat) :
      Step p m i .truncate {m with w := {m.w with eof := fun v => if v = n then sz else m.w.eof v}}

inductive Reach (p : Nat) : State → Prop where
  | init (w : World) (wf : Fits 0 top w.table) (empty : w.pte = none) :
      Reach p ⟨w,(fun _ => {}),fun _ => 0⟩
  | step {m z : State} {i : Nat} {e : Event} :
      Reach p m → Step p m i e z → Reach p z

variable {m z : State} {i j : Nat} {e : Event} {s : Ticket} {sz : Nat} {ok : Bool}

theorem conservation (h : Reach p m) :
    Fits 0 top m.w.table ∧ ∀ j, Balanced (m.jobs j) := by
  induction h with
  | init w wf _ => exact ⟨wf, fun _ => by simp [Balanced,ownsPin,ownsFrame]⟩
  | @step m z i e _ act ih =>
    obtain ⟨wf,b⟩ := ih
    refine ⟨by cases act <;> first | exact wf | assumption, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      have inv := b i
      cases act <;>
        simp_all only [setJob, ite_true, Balanced, Slot.pin, Slot.dropLock,
          Slot.fetch, Slot.finish, ownsPin, ownsFrame] <;> grind
    · cases act <;> simpa [setJob,hj] using b j

/-- Even after arbitrary revocations, each transferred frame is
    either in the PTE or was dropped once at revocation. -/
theorem transfers (h : Reach p m) (j : Nat) :
    (m.jobs j).installed = m.drops j + mapped m.w j := by
  induction h with
  | init w _ empty => simp [mapped,empty]
  | @step a b i e _ act ih =>
    cases act with
    | install t _ _ _ v =>
      have empty := v.2.2.2
      by_cases eq : j = i
      · subst j
        simp [mapped,empty,setJob,Slot.finish] at *
        omega
      · simp [mapped,empty,setJob,Ne.symm eq,eq] at *
        exact ih
    | truncate => exact ih
    | edit => simpa [revoke,mapped] using ih
    | _ =>
      simp only [setJob]
      split <;> simp_all [Slot.pin,Slot.dropLock,Slot.fetch,Slot.finish]

theorem frame_balance (h : Reach p m) (j : Nat) :
    (m.jobs j).alloc = (m.jobs j).freed + m.drops j +
      mapped m.w j + ownsFrame (m.jobs j).phase ∧ (m.jobs j).alloc ≤ 1 := by
  obtain ⟨_,f,l,k,_⟩ := (conservation h).2 j
  rw [transfers h] at f
  omega

theorem pager_unlocked (h : Reach p m) (act : Step p m i .read z) :
    (m.jobs i).held = [] ∧ (m.jobs i).gets = (m.jobs i).puts + 1 := by
  cases act with
  | read s ok r =>
    have := (conservation h).2 i
    simp [Balanced,r,ownsPin] at this
    exact ⟨by grind, this.1⟩

theorem install_safe (r : (m.jobs i).phase = .ready s ok sz)
    (act : Step p m i .install z) :
    Current m.w p s ∧ ok = true ∧ filePage p s < sz ∧
    z.w.pte = some (i,s.v.prot) ∧ (z.jobs i).phase = .done := by
  cases act with
  | install t size h data v =>
    rw [r] at h
    cases h
    exact ⟨v,rfl,data,rfl,by simp [setJob,Slot.finish]⟩

theorem discard_clean (act : Step p m i .discard z) :
    z.w = m.w ∧ (z.jobs i).puts = (m.jobs i).puts + 1 ∧
    (z.jobs i).freed = (m.jobs i).freed + 1 ∧ (z.jobs i).phase = .done := by
  cases act
  simp [setJob,Slot.finish]

theorem terminal (d : (m.jobs i).phase = .done) (act : Step p m j e z) :
    z.jobs i = m.jobs i := by
  by_cases h : i = j
  · subst j
    cases act <;> grind
  · cases act <;> simp [setJob,h]

/-- A trace can include any number of other faults, even across
    unmap and reinsertion of an identical record (ABA). -/
inductive Run (p : Nat) (m : State) : State → Prop where
  | refl : Run p m m
  | next {x y : State} {k : Nat} {ev : Event} :
      Run p m x → Step p x k ev y → Run p m y

/-- Only the covering record matters, even across an arbitrary run. -/
theorem stale_rejected (r : (m.jobs i).phase = .ready s ok sz)
    (changed : lookup p m.w.table ≠ some s.v) : ¬ Step p m i .install z :=
  fun act => changed (install_safe r act).1.1

/-- No edit outside this record and no later size change can
    invalidate a successful private fetch while the PTE stays empty. -/
theorem same_record (v : Current m.w p s)
    (same : lookup p z.w.table = lookup p m.w.table) (empty : z.w.pte = none)
    (r : (z.jobs i).phase = .ready s true sz) (data : filePage p s < sz) :
    ∃ y, Step p z i .install y :=
  ⟨_,.install s sz r data ⟨same.trans v.1,v.2.1,v.2.2.1,empty⟩⟩

/-- The size tested at publication came from this attempt's read. -/
theorem read_snapshot (h : Reach p m) (r : (m.jobs i).phase = .ready s ok sz) :
    ∃ a b, Reach p a ∧ Step p a i .read b ∧ (a.jobs i).phase = .reading s ∧
      (b.jobs i).phase = .ready s ok sz ∧ sz = a.w.eof s.node ∧ Run p b m := by
  induction h with
  | init => contradiction
  | @step a b j e prior act ih =>
    have extend (prev : (a.jobs i).phase = .ready s ok sz) :
        ∃ x y, Reach p x ∧ Step p x i .read y ∧ (x.jobs i).phase = .reading s ∧
          (y.jobs i).phase = .ready s ok sz ∧ sz = x.w.eof s.node ∧ Run p y b := by
      obtain ⟨x,y,hx,read,phase,ready,size,run⟩ := ih prev
      exact ⟨x,y,hx,read,phase,ready,size,.next run act⟩
    by_cases eq : i = j
    · subst j
      have step := act
      cases act with
      | read t success phase =>
        have ready := r
        simp only [setJob,ite_true,Slot.fetch] at r
        cases r
        exact ⟨a,_,prior,step,phase,ready,rfl,.refl⟩
      | _ =>
        apply extend
        simp_all [setJob,Slot.pin,Slot.finish,Slot.dropLock]
    · apply extend
      cases act <;> simpa [setJob,eq] using r

theorem one_shot (d : (m.jobs i).phase = .done) (h : Run p m z) :
    z.jobs i = m.jobs i := by
  induction h with
  | refl => rfl
  | next _ a ih => exact (terminal (by rw [ih,d]) a).trans ih

theorem winner (h : Reach p m) (act : Step p m i .install z) :
    (m.jobs i).installed = 0 ∧ (z.jobs i).installed = 1 ∧
    (z.jobs i).gets = (z.jobs i).puts ∧
    ∃ t size, (m.jobs i).phase = .ready t true size ∧
      filePage p t < size ∧ Current m.w p t ∧ z.w.pte = some (i,t.v.prot) := by
  have inv := (conservation h).2 i
  cases act with
  | install t size r data v =>
    simp [Balanced,r,ownsPin,ownsFrame] at inv
    refine ⟨by omega, ?_, ?_, t, size, r, data, v, rfl⟩ <;>
      simp [setJob, Slot.finish] <;> omega

/-- For a successful read, revalidate before reporting EOF. -/
inductive Result where
  | retry | bus | publish
  deriving DecidableEq

def result (w : World) (p : Nat) (s : Ticket) (sz : Nat) : Result :=
  if Current w p s then
    if filePage p s < sz then .publish else .bus
  else .retry

theorem resolve (r : (m.jobs i).phase = .ready s true sz) :
    if result m.w p s sz = .publish then ∃ y, Step p m i .install y
    else ∃ y, Step p m i .discard y := by
  by_cases v : Current m.w p s
  · by_cases data : filePage p s < sz
    · simp only [result,v,data,ite_true]
      exact ⟨_,.install s sz r data v⟩
    · simp only [result,v,data,ite_true,ite_false,reduceCtorEq]
      exact ⟨_,.discard s true sz r (fun h => data h.2.1)⟩
  · simp only [result,v,ite_false,reduceCtorEq]
    exact ⟨_,.discard s true sz r (fun h => v h.2.2)⟩

theorem eof_bus (r : (m.jobs i).phase = .ready s true sz)
    (eof : sz ≤ filePage p s) :
    result m.w p s sz = (if Current m.w p s then .bus else .retry) ∧
    ¬ Step p m i .install z ∧ ∃ y, Step p m i .discard y :=
  ⟨by simp [result,Nat.not_lt.mpr eof],
    fun act => Nat.not_lt.mpr eof (install_safe r act).2.2.1,
    _,.discard s true sz r (fun h => Nat.not_lt.mpr eof h.2.1)⟩

variable {x : State}

theorem lost_race (win : Step p m j .install z)
    (ready : (z.jobs i).phase = .ready s ok sz) :
    ¬ Step p z i .install x ∧ ∃ y, Step p z i .discard y := by
  have busy : z.w.pte ≠ none := by cases win; simp [setJob]
  have stale : ¬ Current z.w p s := fun h => busy h.2.2.2
  exact ⟨fun h => stale (install_safe ready h).1,
    _,.discard s ok sz ready (fun h => stale h.2.2)⟩

theorem lookup_unique {t : Table} {a b : Nat} {v : Area}
    (wf : Fits a b t) (mem : v ∈ t) (l : v.lo ≤ p) (r : p < v.hi) :
    lookup p t = some v := by
  induction t generalizing a with
  | nil => contradiction
  | cons w t ih =>
    obtain ⟨_,_,_,tail⟩ := wf
    rcases List.mem_cons.mp mem with eq | rest
    · subst w
      simp [lookup,l,r]
    · have h := ih tail rest
      have := lookup_ok tail h
      simp [lookup,show ¬ p < w.hi by omega,h]

/-- The pin came from a mapped record. Each later phase retains
    exactly that snapshot, even if the table has since disappeared. -/
def active : Phase → Option Ticket
  | .pinned t | .reading t | .ready t _ _ => some t
  | _ => none

/-- The put uses the vnode in the saved ticket, even after a
    replacement mapping has taken its place. -/
theorem pin_identity (h : Reach p m) (j : Nat) :
    (m.jobs j).acquired = match active (m.jobs j).phase with
      | some t => some t.node
      | none => (m.jobs j).released := by
  induction h with
  | init => rfl
  | @step a b i e _ act ih =>
    by_cases eq : j = i
    · subst j
      cases act <;>
        simp_all [setJob,active,Slot.pin,Slot.dropLock,Slot.fetch,Slot.finish]
    · cases act <;> simpa [setJob,eq] using ih

def Origin (p : Nat) (t : Ticket) (m : State) : Prop :=
  ∃ a, Run p a m ∧ a.w.pte = none ∧ allows t.v t.access = true ∧ t.v.vn = some t.node ∧
    lookup p a.w.table = some t.v ∧ 0 < refs t.node a.w.table

theorem provenance (h : Reach p m) (live : active (m.jobs i).phase = some s) :
    Origin p s m := by
  induction h with
  | init => contradiction
  | @step a b j e prior act ih =>
    have extend : active (a.jobs i).phase = some s → Origin p s b := by
      intro h
      obtain ⟨x,hx,r⟩ := ih h
      exact ⟨x,.next hx act,r⟩
    by_cases eq : i = j
    · subst j
      have step := act
      cases act with
      | start v n k _ empty found file can =>
        simp [active,setJob,Slot.pin] at live
        subst s
        exact ⟨a,.next .refl step,empty,can,file,found,
          (lookup_ok (conservation prior).1 found).2.2.2.2 n file⟩
      | _ =>
        apply extend
        simp_all [active,setJob,Slot.finish,Slot.fetch,Slot.dropLock]
    · apply extend
      cases act <;> simpa [setJob,eq] using live

theorem byte_bounds {v : Area} (wf : Fits 0 top t) (mem : v ∈ t) :
    v.lo * 4096 % 4096 = 0 ∧ v.hi * 4096 % 4096 = 0 ∧
    v.lo * 4096 < v.hi * 4096 ∧ v.hi * 4096 ≤ 2^47 := by
  suffices ∀ a, Fits a top t → v.lo < v.hi ∧ v.hi ≤ top by
    obtain ⟨l,r⟩ := this 0 wf
    unfold top at r
    omega
  clear wf
  induction t with
  | nil => contradiction
  | cons w u ih =>
    intro a h
    obtain ⟨_,l,r,k⟩ := h
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ And.intro l r
    · exact ih tail _ k

theorem splice_step {l r : Nat} (h : Reach p m)
    (lr : l ≤ r) (rt : r ≤ top) (replacement : Fits l r u) (k : Nat) :
    let left := splitAtPage l m.w.table
    let right := splitAtPage r left.2
    ∃ y, Step p m k .edit y ∧ y.w.table = left.1 ++ u ++ right.2 ∧
      y.w.pte = none := by
  have wf := (splice_ok (conservation h).1 lr rt replacement 0).1
  exact ⟨_,.edit _ wf,rfl,rfl⟩

end Pager

/-- info: 'Pager.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.join
/-- info: 'Pager.refs_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pager.refs_join
/-- info: 'Pager.lookup_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.lookup_ok
/-- info: 'Pager.split_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.split_ok
/-- info: 'Pager.protect_ok' does not depend on any axioms -/
#guard_msgs in #print axioms Pager.protect_ok
/-- info: 'Pager.splice_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.splice_ok
/-- info: 'Pager.conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.conservation
/-- info: 'Pager.transfers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.transfers
/-- info: 'Pager.frame_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.frame_balance
/-- info: 'Pager.pager_unlocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.pager_unlocked
/-- info: 'Pager.install_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.install_safe
/-- info: 'Pager.discard_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.discard_clean
/-- info: 'Pager.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.terminal
/-- info: 'Pager.stale_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.stale_rejected
/-- info: 'Pager.same_record' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pager.same_record
/-- info: 'Pager.read_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.read_snapshot
/-- info: 'Pager.one_shot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.one_shot
/-- info: 'Pager.winner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.winner
/-- info: 'Pager.resolve' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pager.resolve
/-- info: 'Pager.eof_bus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.eof_bus
/-- info: 'Pager.lost_race' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.lost_race
/-- info: 'Pager.lookup_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.lookup_unique
/-- info: 'Pager.pin_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pager.pin_identity
/-- info: 'Pager.provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.provenance
/-- info: 'Pager.byte_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.byte_bounds
/-- info: 'Pager.splice_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pager.splice_step
