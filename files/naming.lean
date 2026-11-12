-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# files/naming.lean

What a path names, and that the walk's way of reading one arrives
there. No program is here: the two sides are functions and relations
on a path's bytes, a directory tree and a mount table.

* `World`: the tree and the table as the walk reads them. `isdir`
  and `child` are the filesystem's (vnode_ops.lookup, of ".." too);
  `isroot v` says `v` is the root of the mount it is in
  (`mount_rooted_at`), `up v` is the vnode that mount covers and
  `down v` the root of the mount that covers `v` (`mount_covering`).
* `Names`: the reference kernel's rules (fs/namei.c: link_path_walk,
  follow_dotdot and choose_mountpoint, traverse_mounts), over the
  path's components. A component is a maximal run of bytes that are
  not '/'; "." stays; ".." at the caller's root stays, at a mount's
  root goes to the mountpoint under the lowest mount stacked there
  and from it to its parent, and stays when there is no mountpoint
  or it is the caller's root; a name is looked up; what is arrived
  at is followed down through every mount stacked on it; a component
  under what is no directory is ENOTDIR; a name over NAME_MAX is
  ENAMETOOLONG in a directory; a path that ends in '/' after a
  component must arrive at a directory. An absolute path starts at
  the caller's root. The empty path names where it starts: ENOENT
  for it is the system call's, before any walk.
* `walkP`: the walk as files/vnode.lean's `walkS` and `stepS` make
  it from files/path.lean's readers, on the text: one mount crossed
  down, one climbed up, no stop at the caller's root on the climb.
* `Boot`: what makes the two the same, facts of this kernel while no
  system call mounts: no mount is on the root of a mount, a
  mountpoint is covered, the caller's root is covered by nothing,
  and a filesystem's root is its own "..".
* `walk_names`: under `Boot`, `Names … (walkP …)`.

The cases the reference kernel is asked are user/t_file.c's
("names"); test/diff compares the answers.
-/

set_option warningAsError true

namespace Files.Naming

/-- The walk's own errors, and the filesystem's. -/
inductive Err
  | notdir
  | toolong
  | fs (e : Nat)
  deriving DecidableEq

abbrev Res := Except Err Nat

/-- The directory tree and the mount table. -/
structure World where
  isdir : Nat → Bool
  child : Nat → List Nat → Res
  isroot : Nat → Bool
  up : Nat → Option Nat
  down : Nat → Option Nat

def DOT : List Nat := [46]
def DOTDOT : List Nat := [46, 46]
def NAME_MAX : Nat := 255

/-! ## The text -/

/-- The components and, first, the one still open at the front. -/
def split : List Nat → List Nat × List (List Nat)
  | [] => ([], [])
  | b :: s =>
    if b = 47 then ([], if (split s).1 = [] then (split s).2 else (split s).1 :: (split s).2)
    else (b :: (split s).1, (split s).2)

/-- A path's components: the maximal runs of bytes that are not '/'. -/
def comps (s : List Nat) : List (List Nat) :=
  if (split s).1 = [] then (split s).2 else (split s).1 :: (split s).2

/-- The last byte is a '/'. -/
def endsSlash : List Nat → Bool
  | [] => false
  | [b] => b == 47
  | _ :: s => endsSlash s

/-- The bytes before the first '/'. -/
def word : List Nat → List Nat
  | [] => []
  | b :: s => if b = 47 then [] else b :: word s

/-- From the first '/' on. -/
def afterWord : List Nat → List Nat
  | [] => []
  | b :: s => if b = 47 then b :: s else afterWord s

/-- Past the leading '/'s. -/
def skip : List Nat → List Nat
  | [] => []
  | b :: s => if b = 47 then skip s else b :: s

theorem comps_nil : comps [] = [] := rfl

theorem comps_slash (s : List Nat) : comps (47 :: s) = comps s := by
  simp [comps, split]

theorem split_fst (s : List Nat) : (split s).1 = word s := by
  induction s with
  | nil => rfl
  | cons b s ih => by_cases h : b = 47 <;> simp [split, word, h, ih]

theorem split_snd (s : List Nat) : (split s).2 = comps (afterWord s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases h : b = 47
    · subst h; simp [split, afterWord, comps]
    · simp [split, afterWord, h, ih]

/-- A path that begins with a component is that component and then
what the rest names. -/
theorem comps_word (b : Nat) (s : List Nat) (h : b ≠ 47) :
    comps (b :: s) = word (b :: s) :: comps (afterWord (b :: s)) := by
  have h1 := split_fst (b :: s)
  have h2 := split_snd (b :: s)
  have hw : word (b :: s) ≠ [] := by simp [word, h]
  simp only [comps, h1, h2, hw, ite_false]

theorem comps_skip (s : List Nat) : comps (skip s) = comps s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases h : b = 47
    · subst h; simp [skip, comps_slash, ih]
    · simp [skip, h]

theorem skip_head (s : List Nat) : skip s = [] ∨ ∃ b t, skip s = b :: t ∧ b ≠ 47 := by
  induction s with
  | nil => exact .inl rfl
  | cons b s ih =>
    by_cases h : b = 47
    · simpa [skip, h] using ih
    · exact .inr ⟨b, s, by simp [skip, h], h⟩

theorem skip_length (s : List Nat) : (skip s).length ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih => by_cases h : b = 47 <;> simp [skip, h] <;> omega

theorem afterWord_length (b : Nat) (s : List Nat) (h : b ≠ 47) :
    (afterWord (b :: s)).length ≤ s.length := by
  have : ∀ s : List Nat, (afterWord s).length ≤ s.length := fun s => by
    induction s with
    | nil => exact Nat.le_refl _
    | cons c s ih => by_cases hc : c = 47 <;> simp [afterWord, hc] <;> omega
  simpa [afterWord, h] using this s

theorem ends_afterWord (s : List Nat) (h : afterWord s ≠ []) : endsSlash s = endsSlash (afterWord s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases hb : b = 47
    · simp [afterWord, hb]
    · have hs : afterWord s ≠ [] := by simpa [afterWord, hb] using h
      have : s ≠ [] := fun e => hs (by simp [e, afterWord])
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil this
      simp only [endsSlash, afterWord, hb, ite_false]; exact ih hs

theorem ends_skip (s : List Nat) (h : skip s ≠ []) : endsSlash s = endsSlash (skip s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases hb : b = 47
    · have hs : skip s ≠ [] := by simpa [skip, hb] using h
      have : s ≠ [] := fun e => hs (by simp [e, skip])
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil this
      simp only [endsSlash, skip, hb, ite_true]; exact ih hs
    · simp [skip, hb]

theorem ends_slashes (s : List Nat) (h : skip s = []) (hs : s ≠ []) : endsSlash s = true := by
  induction s with
  | nil => exact absurd rfl hs
  | cons b s ih =>
    by_cases hb : b = 47
    · have h' : skip s = [] := by simpa [skip, hb] using h
      cases s with
      | nil => simp [endsSlash, hb]
      | cons c t => simp only [endsSlash]; exact ih h' (by simp)
    · simp [skip, hb] at h

theorem ends_word (s : List Nat) (h : afterWord s = []) : endsSlash s = false := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases hb : b = 47
    · simp [afterWord, hb] at h
    · have h' : afterWord s = [] := by simpa [afterWord, hb] using h
      cases s with
      | nil => simp [endsSlash, hb]
      | cons c t => simp only [endsSlash]; exact ih h'

/-! ## The reference kernel's rules -/

/-- Down through every mount stacked on a vnode. -/
inductive Top (W : World) : Nat → Nat → Prop
  | here {v : Nat} : W.down v = none → Top W v v
  | step {v r t : Nat} : W.down v = some r → Top W r t → Top W v t

/-- From the root of a mount, the mountpoint under the lowest of the
mounts stacked there; none at the top of the namespace, and none when
the climb meets the caller's root. -/
inductive Mountpoint (W : World) (root : Nat) : Nat → Option Nat → Prop
  | top {v : Nat} : W.up v = none → Mountpoint W root v none
  | root {v c : Nat} : W.up v = some c → c = root → Mountpoint W root v none
  | found {v c : Nat} : W.up v = some c → c ≠ root → W.isroot c = false → Mountpoint W root v (some c)
  | more {v c : Nat} {r : Option Nat} :
      W.up v = some c → c ≠ root → W.isroot c = true → Mountpoint W root c r → Mountpoint W root v r

/-- What was looked up, followed down. -/
inductive Crossed (W : World) : Res → Res → Prop
  | err {e : Err} : Crossed W (.error e) (.error e)
  | ok {v t : Nat} : Top W v t → Crossed W (.ok v) (.ok t)

/-- One component from a vnode. -/
inductive One (W : World) (root : Nat) : Nat → List Nat → Res → Prop
  | notdir {dir : Nat} {name : List Nat} : W.isdir dir = false → One W root dir name (.error .notdir)
  | self {dir : Nat} : W.isdir dir = true → One W root dir DOT (.ok dir)
  | at_root {dir t : Nat} : W.isdir dir = true → dir = root → Top W dir t → One W root dir DOTDOT (.ok t)
  | up_in {dir : Nat} {r : Res} : W.isdir dir = true → dir ≠ root → W.isroot dir = false →
      Crossed W (W.child dir DOTDOT) r → One W root dir DOTDOT r
  | up_stay {dir t : Nat} : W.isdir dir = true → dir ≠ root → W.isroot dir = true →
      Mountpoint W root dir none → Top W dir t → One W root dir DOTDOT (.ok t)
  | up_out {dir c : Nat} {r : Res} : W.isdir dir = true → dir ≠ root → W.isroot dir = true →
      Mountpoint W root dir (some c) → Crossed W (W.child c DOTDOT) r → One W root dir DOTDOT r
  | name {dir : Nat} {name : List Nat} {r : Res} : W.isdir dir = true → name ≠ DOT → name ≠ DOTDOT →
      Crossed W (W.child dir name) r → One W root dir name r

/-- The components in order. -/
inductive Resolve (W : World) (root : Nat) : Nat → List (List Nat) → Res → Prop
  | nil {cur : Nat} : Resolve W root cur [] (.ok cur)
  | long_dir {cur : Nat} {w : List Nat} {ws : List (List Nat)} : NAME_MAX < w.length → W.isdir cur = true →
      Resolve W root cur (w :: ws) (.error .toolong)
  | long_notdir {cur : Nat} {w : List Nat} {ws : List (List Nat)} : NAME_MAX < w.length →
      W.isdir cur = false → Resolve W root cur (w :: ws) (.error .notdir)
  | fail {cur : Nat} {w : List Nat} {ws : List (List Nat)} {e : Err} : w.length ≤ NAME_MAX →
      One W root cur w (.error e) → Resolve W root cur (w :: ws) (.error e)
  | step {cur v : Nat} {w : List Nat} {ws : List (List Nat)} {r : Res} : w.length ≤ NAME_MAX →
      One W root cur w (.ok v) → Resolve W root v ws r → Resolve W root cur (w :: ws) r

/-- A path that must arrive at a directory, and did not. -/
def fin (W : World) (mustDir : Bool) : Res → Res
  | .ok v => if mustDir = true ∧ W.isdir v = false then .error .notdir else .ok v
  | .error e => .error e

/-- What the path `s` names for a caller whose root is `root`, from
`start`. -/
inductive Names (W : World) (root start : Nat) (s : List Nat) : Res → Prop
  | mk {r : Res} : Resolve W root (if s.head? = some 47 then root else start) (comps s) r →
      Names W root start s (fin W (decide (comps s ≠ []) && endsSlash s) r)

/-! ## The walk -/

/-- `vfs_step`: `step_kind`'s four answers, the climb out of a mount,
the lookup, the mount over what was found. -/
def stepL (W : World) (root dir : Nat) (name : List Nat) : Res :=
  if W.isdir dir = false then .error .notdir
  else if name = DOT then .ok dir
  else if name = DOTDOT ∧ dir = root then .ok dir
  else
    match W.child (if name = DOTDOT ∧ W.isroot dir = true then (W.up dir).getD dir else dir) name with
    | .error e => .error e
    | .ok w => .ok ((W.down w).getD w)

/-- `vfs_walk`'s loop, from the cursor on: `path_component`'s
answers, the step, `path_wants_dir` after the last. -/
def walkL (W : World) (root : Nat) : Nat → Nat → List Nat → Res
  | 0, cur, _ => .ok cur
  | n + 1, cur, s =>
    if s = [] then .ok cur
    else if NAME_MAX < (word s).length then .error (if W.isdir cur = true then .toolong else .notdir)
    else
      match stepL W root cur (word s) with
      | .error e => .error e
      | .ok v =>
        if skip (afterWord s) = [] then
          (if afterWord s ≠ [] ∧ W.isdir v = false then .error .notdir else .ok v)
        else walkL W root n v (skip (afterWord s))

/-- `vfs_walk`: `path_begin`, then the loop. -/
def walkP (W : World) (root start : Nat) (s : List Nat) : Res :=
  walkL W root (s.length + 1) (if s.head? = some 47 then root else start) (skip s)

/-! ## Where they agree -/

/-- The mount table of a kernel in which nothing mounts after boot,
and the filesystem's side of "..". -/
structure Boot (W : World) (root : Nat) : Prop where
  /-- No mount is on the root of a mount. -/
  flat : ∀ v, W.isroot v = true → W.down v = none
  /-- What covers a vnode is the root of a mount. -/
  rooted : ∀ v r, W.down v = some r → W.isroot r = true
  /-- A mountpoint is covered. -/
  covered : ∀ v c, W.up v = some c → W.down c ≠ none
  /-- The caller's root is covered by nothing. -/
  root_open : W.down root = none
  /-- The root of the namespace is its own parent. -/
  fsroot : ∀ v, W.isroot v = true → W.up v = none → W.isdir v = true → W.child v DOTDOT = .ok v

variable {W : World} {root : Nat}

theorem top_one (h : Boot W root) (v : Nat) : Top W v ((W.down v).getD v) := by
  cases hd : W.down v with
  | none => exact .here hd
  | some r => exact .step hd (.here (h.flat r (h.rooted v r hd)))

theorem crossed_one (h : Boot W root) (x : Res) :
    Crossed W x (match x with | .error e => .error e | .ok w => .ok ((W.down w).getD w)) := by
  cases x with
  | error e => exact .err
  | ok w => exact .ok (top_one h w)

/-- A step of the walk is a step by the reference kernel's rules. -/
theorem stepL_one (h : Boot W root) (dir : Nat) (name : List Nat) :
    One W root dir name (stepL W root dir name) := by
  unfold stepL
  by_cases hd : W.isdir dir = false
  · simp only [hd, ite_true]; exact .notdir hd
  have hd' : W.isdir dir = true := by simpa using hd
  simp only [hd]
  by_cases h1 : name = DOT
  · subst h1; simp only [ite_true]; exact .self hd'
  simp only [h1, ite_false]
  by_cases h2 : name = DOTDOT
  · subst h2
    by_cases hr : dir = root
    · simp only [hr, and_self, ite_true]
      exact .at_root (hr ▸ hd') rfl (.here h.root_open)
    simp only [hr, and_false, ite_false, true_and]
    by_cases hm : W.isroot dir = true
    · simp only [hm, ite_true]
      cases hu : W.up dir with
      | none =>
        simp only [Option.getD_none, h.fsroot dir hm hu hd', h.flat dir hm]
        exact .up_stay hd' hr hm (.top hu) (.here (h.flat dir hm))
      | some c =>
        simp only [Option.getD_some]
        have hc := h.covered dir c hu
        have hcr : c ≠ root := fun e => hc (e ▸ h.root_open)
        have hci : W.isroot c = false := by
          cases hx : W.isroot c with
          | false => rfl
          | true => exact absurd (h.flat c hx) hc
        exact .up_out hd' hr hm (.found hu hcr hci) (crossed_one h _)
    · have hm' : W.isroot dir = false := by simpa using hm
      simp only [hm]
      exact .up_in hd' hr hm' (crossed_one h _)
  · simp only [h2, false_and, ite_false]
    exact .name hd' h1 h2 (crossed_one h _)

/-- The loop, from a cursor at a component or at the end. -/
theorem walkL_resolve (h : Boot W root) :
    ∀ (n cur : Nat) (s : List Nat), s.length ≤ n → (s = [] ∨ ∃ b t, s = b :: t ∧ b ≠ 47) →
      ∃ r, Resolve W root cur (comps s) r ∧ walkL W root (n + 1) cur s = fin W (endsSlash s) r := by
  intro n
  induction n with
  | zero =>
    intro cur s hl _
    have : s = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst this
    exact ⟨_, .nil, by simp [walkL, fin, endsSlash]⟩
  | succ n ih =>
    intro cur s hl hs
    rcases hs with rfl | ⟨b, t, rfl, hb⟩
    · exact ⟨_, .nil, by simp [walkL, fin, endsSlash]⟩
    rw [comps_word b t hb]
    have hne : (b :: t) ≠ [] := by simp
    unfold walkL
    simp only [hne, ite_false]
    by_cases hlong : NAME_MAX < (word (b :: t)).length
    · simp only [hlong, ite_true]
      by_cases hd : W.isdir cur = true
      · exact ⟨_, .long_dir hlong hd, by simp [hd, fin]⟩
      · have hd' : W.isdir cur = false := by simpa using hd
        exact ⟨_, .long_notdir hlong hd', by simp [hd', fin]⟩
    simp only [hlong, ite_false]
    have hone := stepL_one h cur (word (b :: t))
    cases hst : stepL W root cur (word (b :: t)) with
    | error e =>
      rw [hst] at hone
      exact ⟨_, .fail (Nat.le_of_not_lt hlong) hone, by simp [fin]⟩
    | ok v =>
      rw [hst] at hone
      simp only
      by_cases hrest : skip (afterWord (b :: t)) = []
      · simp only [hrest, ite_true]
        refine ⟨.ok v, .step (Nat.le_of_not_lt hlong) hone ?_, ?_⟩
        · rw [← comps_skip, hrest]; exact .nil
        · by_cases ha : afterWord (b :: t) = []
          · simp [ha, fin, ends_word _ ha]
          · simp [ha, fin, ends_afterWord _ ha, ends_slashes _ hrest ha]
      · simp only [hrest, ite_false]
        have ha : afterWord (b :: t) ≠ [] := fun e => hrest (by simp [e, skip])
        have hlen : (skip (afterWord (b :: t))).length ≤ n := by
          have := skip_length (afterWord (b :: t))
          have := afterWord_length b t hb
          simp only [List.length_cons] at hl
          omega
        obtain ⟨r, hr, hw⟩ := ih v (skip (afterWord (b :: t))) hlen (by
          rcases skip_head (afterWord (b :: t)) with e | e
          · exact absurd e hrest
          · exact .inr e)
        refine ⟨r, .step (Nat.le_of_not_lt hlong) hone ?_, ?_⟩
        · rw [← comps_skip]; exact hr
        · rw [hw, ends_afterWord _ ha, ends_skip _ hrest]

/-- The walk arrives where the path names, with the error the
reference kernel answers. -/
theorem walk_names (h : Boot W root) (start : Nat) (s : List Nat) :
    Names W root start s (walkP W root start s) := by
  obtain ⟨r, hr, hw⟩ := walkL_resolve h s.length (if s.head? = some 47 then root else start) (skip s)
    (skip_length s) (skip_head s)
  rw [comps_skip] at hr
  have := Names.mk (start := start) hr
  unfold walkP
  rw [hw]
  by_cases hk : skip s = []
  · have hc : comps s = [] := by rw [← comps_skip, hk]; rfl
    simpa [hk, hc, endsSlash] using this
  · have hc : comps s ≠ [] := by
      rw [← comps_skip]
      rcases skip_head s with e | ⟨b, t, e, hb⟩
      · exact absurd e hk
      · rw [e, comps_word b t hb]; simp
    simpa [hc, ends_skip s hk] using this

/-- info: 'Files.Naming.walk_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_names

end Files.Naming
