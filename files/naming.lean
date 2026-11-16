-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# files/naming.lean

What a path names, with symbolic links, and that the walk's way of
reading one arrives there. No program is here: the two sides are
functions and relations on a path's bytes, a directory tree, the
links' texts and a mount table.

* `World`: the tree and the table as the walk reads them. `isdir`
  and `child` are the filesystem's (vnode_ops.lookup, of ".." too);
  `link v` is the text of the symbolic link `v` (its target's bytes),
  none for what is no link; `isroot v` says `v` is the root of the
  mount it is in (`mount_rooted_at`), `up v` is the vnode that mount
  covers and `down v` the root of the mount that covers `v`
  (`mount_covering`).
* `Names`: the reference kernel's rules, to be read against Linux's
  path_resolution(7) and fs/namei.c (link_path_walk, walk_component,
  step_into and pick_link, follow_dotdot and choose_mountpoint,
  traverse_mounts, lookup_last, complete_walk), over the path's
  components. The rules, one a constructor of `One` or `Resolve`:
  - A component is a maximal run of bytes that are not '/'. An
    absolute path starts at the caller's root, any other where the
    caller says (`Names.mk`). The empty path names where it starts:
    ENOENT for it is the system call's, before any walk.
  - "." stays (`One.self`). ".." at the caller's root stays; at a
    mount's root it goes to the mountpoint under the lowest mount
    stacked there and from it to its parent, and stays when there is
    no mountpoint or it is the caller's root (`One.at_root`, `up_in`,
    `up_stay`, `up_out`). A name is looked up (`One.name`). What is
    arrived at is followed down through every mount stacked on it
    (`Crossed`). A component under what is no directory is ENOTDIR
    (`One.notdir`); a name over NAME_MAX is ENAMETOOLONG in a
    directory (`Resolve.long_dir`, `long_notdir`).
  - Symbolic links (path_resolution(7), "Symbolic links"; pick_link).
    Where a component arrives at a link and components come after
    it, the link is followed: resolution goes on over the target's
    components and then the rest, from the caller's root where the
    target begins with '/' and else from the directory the link was
    found in (`Resolve.link`). So ".." after a link is the target's
    parent. Where the link is the last component it is followed
    only if the lookup follows (`f`): the caller asked (stat, not
    lstat), or the path ends in '/' (lookup_last: a trailing slash
    sets LOOKUP_FOLLOW); otherwise the link itself is the answer
    (`Resolve.step`). The last component of a link's target is last
    exactly when nothing comes after the link, so the rule is one
    rule: a target read in the middle is followed to its end
    (Linux's nested walk, walk_component with no WALK_TRAILING).
  - The limit (path_resolution(7): "the maximum number of symbolic
    links followed"; pick_link's total_link_count): at most
    SYMLINK_MAX = 40 links are followed in one lookup; where a
    forty-first would be, the answer is ELOOP (`Resolve.loop`). A
    loop of links ends so.
  - A slash that asks for a directory (`d`; complete_walk's
    LOOKUP_DIRECTORY): a path that ends in '/' after a component
    must arrive at a directory, ENOTDIR otherwise (`Resolve.nil`,
    `fin`); and so must a lookup that follows, as its last component,
    a link whose target ends in '/' after a component (lookup_last
    again, on the target's text). A slash at the end of a target read
    in the middle asks nothing by itself: the component after it
    does, by `One.notdir`.
  What the rules leave out. A link under a mount: `One` crosses the
  mounts first and then the link is looked at, Linux's order
  (step_into), but no mount can be made on this kernel after boot and
  the one there is covers no link, so the case is not judged. "." and
  "..": Linux never follows there (handle_dots); here the rule is the
  same for every component, and never fires at one, because what "."
  and ".." arrive at is a directory and a link is none (the modes).
  An empty target: neither kernel's image can hold one
  (tools/mkinitrd.py and files/initramfs.c refuse it; Linux refuses
  to make one), and the rule read at one says what pick_link does,
  nothing: resolution goes on from the directory. Linux bounds the
  nesting of links too (the frames, 40); with one constant for both
  the nesting never binds first, so the limit here is Linux's.
* `walkP`: the walk as files/vnode.lean's `walkRunS` and `stepS`
  make it from files/path.lean's readers and files/vfs.c's frames, on
  the text: one mount crossed down, one climbed up, no stop at the
  caller's root on the climb; the texts being read a stack (the
  current one and the rest of each below it), the count of links
  followed, and `dir`, zero or one more than the depth at which a
  last component before a slash asked for a directory (vfs.c's
  `walk_link`). It is defined by recursion on what is left: a link
  followed raises the count, which SYMLINK_MAX bounds, and every
  other turn of the loop shortens the texts or closes one. That the
  definition is accepted is the theorem that the walk, as a function
  of the texts, ends; `walkT` counts its turns and `walkT_le` bounds
  them by the path's length, SYMLINK_MAX and the longest target.
* `Boot`: what makes the two the same, facts of this kernel while no
  system call mounts: no mount is on the root of a mount, a
  mountpoint is covered, the caller's root is covered by nothing,
  and a filesystem's root is its own "..".
* `walk_names`: under `Boot`, `Names … (walkP …)`, for both values
  of `follow`, ELOOP and the errors included.
* The walk to the parent (`vfs_lookup_parent`), at the end of the
  file: `ParentOf`, the rule (filename_parentat); `walkZ`, the loop
  for either walk; `parent_names` and `parent_tail`.

The cases the reference kernel is asked are user/t_file.c's ("names")
and user/t_link.c's; test/diff compares the answers.
files/walk_judge.py runs `Resolve`'s rules themselves over the
judge's image and sets them against the reference kernel's lines.
-/

set_option warningAsError true

namespace Files.Naming

/-- The walk's own errors, and the filesystem's. -/
inductive Err
  | notdir
  | toolong
  | loop
  | fs (e : Nat)
  deriving DecidableEq

abbrev Res := Except Err Nat

/-- The directory tree, the links' texts and the mount table. -/
structure World where
  isdir : Nat → Bool
  child : Nat → List Nat → Res
  link : Nat → Option (List Nat)
  isroot : Nat → Bool
  up : Nat → Option Nat
  down : Nat → Option Nat

def DOT : List Nat := [46]
def DOTDOT : List Nat := [46, 46]
def NAME_MAX : Nat := 255
/-- The most links one lookup follows (Linux's MAXSYMLINKS). -/
def SYMLINK_MAX : Nat := 40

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

/-- A lookup that must arrive at a directory, and did not. -/
def fin (W : World) (mustDir : Bool) : Res → Res
  | .ok v => if mustDir = true ∧ W.isdir v = false then .error .notdir else .ok v
  | .error e => .error e

/-- The path ends in a slash after a component. -/
def slashed (s : List Nat) : Bool := decide (comps s ≠ []) && endsSlash s

/-- The components in order: from `cur`, with `n` links followed so
far; `f` says whether a link that is the last component is followed,
`d` whether a slash has asked that the lookup arrive at a directory. -/
inductive Resolve (W : World) (root : Nat) (f : Bool) : Nat → List (List Nat) → Nat → Bool → Res → Prop
  | nil {cur n : Nat} {d : Bool} : Resolve W root f cur [] n d (fin W d (.ok cur))
  | long_dir {cur n : Nat} {d : Bool} {w : List Nat} {ws : List (List Nat)} : NAME_MAX < w.length →
      W.isdir cur = true → Resolve W root f cur (w :: ws) n d (.error .toolong)
  | long_notdir {cur n : Nat} {d : Bool} {w : List Nat} {ws : List (List Nat)} : NAME_MAX < w.length →
      W.isdir cur = false → Resolve W root f cur (w :: ws) n d (.error .notdir)
  | fail {cur n : Nat} {d : Bool} {w : List Nat} {ws : List (List Nat)} {e : Err} : w.length ≤ NAME_MAX →
      One W root cur w (.error e) → Resolve W root f cur (w :: ws) n d (.error e)
  /-- What the component arrives at is no link, or is a link that is
  the last component of a lookup that does not follow: go on from it. -/
  | step {cur v n : Nat} {d : Bool} {w : List Nat} {ws : List (List Nat)} {r : Res} : w.length ≤ NAME_MAX →
      One W root cur w (.ok v) → (W.link v = none ∨ (ws = [] ∧ f = false)) →
      Resolve W root f v ws n d r → Resolve W root f cur (w :: ws) n d r
  /-- A link, with components after it or as the last of a lookup that
  follows, below the limit: the target's components and then the rest,
  from the caller's root or from the directory the link is in. -/
  | link {cur v n : Nat} {d : Bool} {w t : List Nat} {ws : List (List Nat)} {r : Res} : w.length ≤ NAME_MAX →
      One W root cur w (.ok v) → W.link v = some t → (ws ≠ [] ∨ f = true) → n < SYMLINK_MAX →
      Resolve W root f (if t.head? = some 47 then root else cur) (comps t ++ ws) (n + 1)
        (d || (decide (ws = []) && slashed t)) r →
      Resolve W root f cur (w :: ws) n d r
  /-- The same link at the limit. -/
  | loop {cur v n : Nat} {d : Bool} {w t : List Nat} {ws : List (List Nat)} : w.length ≤ NAME_MAX →
      One W root cur w (.ok v) → W.link v = some t → (ws ≠ [] ∨ f = true) → SYMLINK_MAX ≤ n →
      Resolve W root f cur (w :: ws) n d (.error .loop)

/-- What the path `s` names for a caller whose root is `root`, from
`start`; `follow` says whether a symbolic link that is the path's last
component is followed (stat) or is itself the answer (lstat). -/
inductive Names (W : World) (root start : Nat) (follow : Bool) (s : List Nat) : Res → Prop
  | mk {r : Res} :
      Resolve W root (follow || slashed s) (if s.head? = some 47 then root else start) (comps s) 0 (slashed s) r →
      Names W root start follow s r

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

/-- What is left to read: the text at the cursor and the rest of each
text below it, a NUL each. -/
def size (s : List Nat) (stk : List (List Nat)) : Nat := s.length + (stk.map (fun r => r.length + 1)).sum

/-- vfs.c's `walk_link`, its answer for a link: the component is not
the last of its text, or the caller follows, or a slash comes after
it, or a link's text is being read. -/
def followsAt (follow : Bool) (s : List Nat) (stk : List (List Nat)) : Prop :=
  skip (afterWord s) ≠ [] ∨ follow = true ∨ (skip (afterWord s) = [] ∧ afterWord s ≠ []) ∨ stk ≠ []

instance (follow : Bool) (s : List Nat) (stk : List (List Nat)) : Decidable (followsAt follow s stk) := by
  unfold followsAt; infer_instance

/-- vfs.c's `walk_link`, what it leaves in `wf->dir`: forgotten once a
component of a text below the asking one is walked; set where the
component is its text's last and a slash comes after it. -/
def dirAfter (s : List Nat) (stk : List (List Nat)) (dir : Nat) : Nat :=
  if (skip (afterWord s) = [] ∧ afterWord s ≠ []) ∧ (if dir ≠ 0 ∧ stk.length + 1 < dir then 0 else dir) = 0
  then stk.length + 1
  else (if dir ≠ 0 ∧ stk.length + 1 < dir then 0 else dir)

theorem rest_lt (s : List Nat) (h : s ≠ []) : (skip (afterWord s)).length < s.length := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil h
  by_cases hb : b = 47
  · have := skip_length t
    simp [afterWord, skip, hb]; omega
  · have := skip_length (afterWord (b :: t))
    have := afterWord_length b t hb
    simp only [List.length_cons]; omega

/-- `vfs_walk_run`'s loop, from the cursor on: at a text's end
`walk_pop`, and with no frame open the answer (`walk_wants_dir`);
else `path_component`'s answers, the step, `walk_link`, and for a
link to follow the count and `walk_push`. `s` is the text at the
cursor, `stk` the rest of each text below, newest first, `nl` the
links followed. -/
def walkL (W : World) (root : Nat) (follow : Bool) (cur : Nat) (s : List Nat) (stk : List (List Nat))
    (nl dir : Nat) : Res :=
  if _ : s = [] then
    match stk with
    | [] => if dir ≠ 0 ∧ W.isdir cur = false then .error .notdir else .ok cur
    | r :: stk' => walkL W root follow cur r stk' nl dir
  else if NAME_MAX < (word s).length then .error (if W.isdir cur = true then .toolong else .notdir)
  else
    match stepL W root cur (word s) with
    | .error e => .error e
    | .ok v =>
      match W.link v with
      | none => walkL W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir)
      | some t =>
        if followsAt follow s stk then
          if _ : SYMLINK_MAX ≤ nl then .error .loop
          else walkL W root follow (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk)
            (nl + 1) (dirAfter s stk dir)
        else walkL W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir)
termination_by (SYMLINK_MAX - nl, size s stk)
decreasing_by
  · exact Prod.Lex.right _ (by have hs : s = [] := by assumption
                               subst hs; simp [size])
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)
  · exact Prod.Lex.left _ _ (by have : ¬ SYMLINK_MAX ≤ nl := by assumption
                                omega)
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)

/-- `vfs_walk`: `walk_init`, `path_begin`, then the loop. -/
def walkP (W : World) (root start : Nat) (follow : Bool) (s : List Nat) : Res :=
  walkL W root follow (if s.head? = some 47 then root else start) (skip s) [] 0 0

/-- The loop's turns, by the same recursion. -/
def walkT (W : World) (root : Nat) (follow : Bool) (cur : Nat) (s : List Nat) (stk : List (List Nat))
    (nl dir : Nat) : Nat :=
  if _ : s = [] then
    match stk with
    | [] => 1
    | r :: stk' => walkT W root follow cur r stk' nl dir + 1
  else if NAME_MAX < (word s).length then 1
  else
    match stepL W root cur (word s) with
    | .error _ => 1
    | .ok v =>
      match W.link v with
      | none => walkT W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir) + 1
      | some t =>
        if followsAt follow s stk then
          if _ : SYMLINK_MAX ≤ nl then 1
          else walkT W root follow (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk)
            (nl + 1) (dirAfter s stk dir) + 1
        else walkT W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir) + 1
termination_by (SYMLINK_MAX - nl, size s stk)
decreasing_by
  · exact Prod.Lex.right _ (by have hs : s = [] := by assumption
                               subst hs; simp [size])
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)
  · exact Prod.Lex.left _ _ (by have : ¬ SYMLINK_MAX ≤ nl := by assumption
                                omega)
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)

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

/-! ## The walk's state against the rules' -/

/-- Nothing, or a component first: where a cursor stands. -/
def nsl (s : List Nat) : Prop := s = [] ∨ ∃ b t, s = b :: t ∧ b ≠ 47

/-- The components still to come from the texts below. -/
def flat : List (List Nat) → List (List Nat)
  | [] => []
  | r :: rs => comps r ++ flat rs

/-- The text the lookup was given, what is left of it. -/
def bottom : List Nat → List (List Nat) → List Nat
  | s, [] => s
  | _, r :: rs => bottom r rs

def allNil : List (List Nat) → Bool
  | [] => true
  | r :: rs => decide (r = []) && allNil rs

/-- Whether the lookup must arrive at a directory, read from the
texts below: the lowest text with anything left decides, by its own
last slash or by an asking not above it. -/
def Dstk : List (List Nat) → Nat → Bool
  | [], _ => false
  | r :: rs, dir => if allNil rs then (decide (dir ≠ 0 ∧ dir ≤ rs.length + 1) || endsSlash r) else Dstk rs dir

/-- The rules' `d` at a state of the walk. -/
def Dq (s : List Nat) (stk : List (List Nat)) (dir : Nat) : Bool :=
  if allNil stk then (decide (dir ≠ 0 ∧ (dir ≤ stk.length + 1 ∨ s = [])) || endsSlash s) else Dstk stk dir

/-- The rules' `f` at a state of the walk. -/
def Fq (follow : Bool) (s : List Nat) (stk : List (List Nat)) (dir : Nat) : Bool :=
  follow || decide (dir = 1) || endsSlash (bottom s stk)

theorem nsl_skip (s : List Nat) : nsl (skip s) := skip_head s

theorem comps_ne {s : List Nat} (hn : nsl s) (hs : s ≠ []) : comps s ≠ [] := by
  rcases hn with e | ⟨b, t, rfl, hb⟩
  · exact absurd e hs
  · rw [comps_word b t hb]; simp

theorem comps_step {s : List Nat} (hn : nsl s) (hs : s ≠ []) :
    comps s = word s :: comps (skip (afterWord s)) := by
  rcases hn with e | ⟨b, t, rfl, hb⟩
  · exact absurd e hs
  · rw [comps_word b t hb, comps_skip]

theorem flat_nil {stk : List (List Nat)} (h : ∀ r ∈ stk, nsl r) : flat stk = [] ↔ allNil stk = true := by
  induction stk with
  | nil => simp [flat, allNil]
  | cons r rs ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hr := h r (List.mem_cons_self ..)
    by_cases e : r = []
    · subst e; simpa [flat, allNil, comps_nil] using ih'
    · have := comps_ne hr e
      simp [flat, allNil, e, this]

theorem bottom_allNil {s : List Nat} : ∀ {stk : List (List Nat)}, stk ≠ [] → allNil stk = true → bottom s stk = []
  | [], h, _ => absurd rfl h
  | [r], _, h => by simpa [allNil, bottom] using h
  | r :: r' :: rs, _, h => by
    have h' : allNil (r' :: rs) = true := by
      simp only [allNil, Bool.and_eq_true] at h ⊢; exact h.2
    simpa [bottom] using bottom_allNil (s := r) (stk := r' :: rs) (by simp) h'

theorem slashed_skip (t : List Nat) : slashed t = endsSlash (skip t) := by
  unfold slashed
  by_cases hk : skip t = []
  · have hc : comps t = [] := by rw [← comps_skip, hk]; rfl
    simp [hk, hc, endsSlash]
  · have hc : comps t ≠ [] := by rw [← comps_skip]; exact comps_ne (nsl_skip t) hk
    simp [hc, ends_skip t hk]

theorem ends_rest {s : List Nat} (hr : skip (afterWord s) ≠ []) :
    endsSlash (skip (afterWord s)) = endsSlash s := by
  have ha : afterWord s ≠ [] := fun e => hr (by simp [e, skip])
  rw [ends_afterWord _ ha, ends_skip _ hr]

theorem ends_last {s : List Nat} (hr : skip (afterWord s) = []) : endsSlash s = decide (afterWord s ≠ []) := by
  by_cases ha : afterWord s = []
  · simp [ha, ends_word _ ha]
  · simp [ha, ends_afterWord _ ha, ends_slashes _ hr ha]

/-! `dirAfter`, case by case. -/

theorem da_low (s : List Nat) (stk : List (List Nat)) (dir k : Nat) (hk : k < stk.length) :
    (dirAfter s stk dir ≠ 0 ∧ dirAfter s stk dir ≤ k + 1) ↔ (dir ≠ 0 ∧ dir ≤ k + 1) := by
  unfold dirAfter
  by_cases h0 : dir = 0 <;> by_cases h2 : stk.length + 1 < dir <;>
    by_cases h1 : (skip (afterWord s) = [] ∧ afterWord s ≠ []) <;> simp [h0, h1, h2] <;> omega

theorem da_more (s : List Nat) (stk : List (List Nat)) (dir : Nat) (hr : skip (afterWord s) ≠ []) :
    dirAfter s stk dir = (if dir ≠ 0 ∧ stk.length + 1 < dir then 0 else dir) := by
  unfold dirAfter; simp [hr]

theorem da_top (s : List Nat) (stk : List (List Nat)) (dir : Nat) (hr : skip (afterWord s) ≠ []) :
    (dirAfter s stk dir ≠ 0 ∧ dirAfter s stk dir ≤ stk.length + 1) ↔ (dir ≠ 0 ∧ dir ≤ stk.length + 1) := by
  rw [da_more s stk dir hr]
  by_cases h0 : dir = 0 <;> by_cases h2 : stk.length + 1 < dir <;> simp [h0, h2] <;> omega

theorem da_last (s : List Nat) (stk : List (List Nat)) (dir : Nat) (hr : skip (afterWord s) = []) :
    (dirAfter s stk dir ≠ 0 ↔ (afterWord s ≠ [] ∨ (dir ≠ 0 ∧ dir ≤ stk.length + 1))) ∧
    dirAfter s stk dir ≤ stk.length + 1 := by
  unfold dirAfter
  by_cases h0 : dir = 0 <;> by_cases h2 : stk.length + 1 < dir <;>
    by_cases h1 : afterWord s = [] <;> simp [h0, h1, h2, hr] <;> omega

theorem da_one (s : List Nat) (stk : List (List Nat)) (dir : Nat) :
    dirAfter s stk dir = 1 ↔
      (dir = 1 ∨ (stk = [] ∧ skip (afterWord s) = [] ∧ afterWord s ≠ [])) := by
  unfold dirAfter
  cases stk with
  | nil =>
    by_cases h0 : dir = 0 <;> by_cases h2 : 1 < dir <;>
      by_cases h1 : (skip (afterWord s) = [] ∧ afterWord s ≠ []) <;> simp [h0, h1, h2] <;> omega
  | cons r rs =>
    by_cases h0 : dir = 0 <;> by_cases h2 : rs.length + 1 + 1 < dir <;>
      by_cases h1 : (skip (afterWord s) = [] ∧ afterWord s ≠ []) <;> simp [h0, h1, h2] <;> omega

/-! `d` and `f` along the walk. -/

theorem Dstk_dir {dir dir' : Nat} : ∀ (stk : List (List Nat)), allNil stk = false →
    (∀ k, k < stk.length → ((dir' ≠ 0 ∧ dir' ≤ k + 1) ↔ (dir ≠ 0 ∧ dir ≤ k + 1))) → Dstk stk dir' = Dstk stk dir
  | [], h, _ => by simp [allNil] at h
  | r :: rs, h, hd => by
    unfold Dstk
    by_cases ha : allNil rs = true
    · have := hd rs.length (by simp)
      simp [ha, this]
    · have ha' : allNil rs = false := by simpa using ha
      simp only [ha', Bool.false_eq_true, ite_false]
      exact Dstk_dir rs ha' (fun k hk => hd k (by simp only [List.length_cons]; omega))

theorem Dq_pop (r : List Nat) (stk : List (List Nat)) (dir : Nat) : Dq [] (r :: stk) dir = Dq r stk dir := by
  unfold Dq
  by_cases ha : allNil stk = true
  · by_cases e : r = []
    · subst e; simp [allNil, ha, endsSlash]
    · simp [allNil, ha, e, Dstk]
  · have ha' : allNil stk = false := by simpa using ha
    simp [allNil, ha', Dstk]

theorem Dq_step {s : List Nat} (stk : List (List Nat)) (dir : Nat) (hs : s ≠ []) :
    Dq (skip (afterWord s)) stk (dirAfter s stk dir) = Dq s stk dir := by
  unfold Dq
  by_cases ha : allNil stk = true
  · simp only [ha, ite_true]
    by_cases hr : skip (afterWord s) = []
    · obtain ⟨h1, h2⟩ := da_last s stk dir hr
      rw [hr, ends_last hr]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, endsSlash, or_true, and_true, hs, or_false,
        Bool.false_eq_true]
      rw [h1]; constructor <;> intro h <;> rcases h with h | h <;> simp [h]
    · have h1 := da_top s stk dir hr
      rw [ends_rest hr, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hr, hs, or_false]
      rw [h1]
  · have ha' : allNil stk = false := by simpa using ha
    simp only [ha', Bool.false_eq_true, ite_false]
    exact Dstk_dir stk ha' (fun k hk => da_low s stk dir k hk)

theorem Dq_push {s : List Nat} (stk : List (List Nat)) (dir : Nat) (t : List Nat) (hs : s ≠ [])
    (hstk : ∀ r ∈ stk, nsl r) :
    Dq (skip t) (skip (afterWord s) :: stk) (dirAfter s stk dir) =
      (Dq s stk dir || (decide (comps (skip (afterWord s)) ++ flat stk = []) && slashed t)) := by
  by_cases ha : allNil stk = true
  · by_cases hr : skip (afterWord s) = []
    · obtain ⟨h1, h2⟩ := da_last s stk dir hr
      have hf : flat stk = [] := (flat_nil hstk).2 ha
      unfold Dq
      rw [hr, ends_last hr, slashed_skip, Bool.eq_iff_iff]
      simp only [allNil, ha, hf, comps_nil, decide_true, Bool.and_self, ite_true, Bool.or_eq_true,
        decide_eq_true_eq, List.length_cons, List.append_nil, Bool.true_and, hs, or_false]
      have h3 : dirAfter s stk dir ≤ stk.length + 1 + 1 := by omega
      simp only [h3, true_or, and_true]
      rw [h1]; constructor <;> intro h <;> rcases h with h | h
      · rcases h with h | h <;> simp [h]
      · simp [h]
      · rcases h with h | h <;> simp [h]
      · simp [h]
    · have h1 := da_top s stk dir hr
      have hc : comps (skip (afterWord s)) ≠ [] := comps_ne (nsl_skip _) hr
      unfold Dq
      rw [Bool.eq_iff_iff]
      simp only [allNil, ha, hr, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Dstk, ite_true,
        Bool.or_eq_true, decide_eq_true_eq, ends_rest hr, hs, or_false, List.append_eq_nil_iff, hc, false_and]
      rw [h1]
  · have ha' : allNil stk = false := by simpa using ha
    have hf : flat stk ≠ [] := fun e => ha ((flat_nil hstk).1 e)
    unfold Dq
    simp only [allNil, ha', Bool.and_false, Bool.false_eq_true, ite_false, Dstk, List.append_eq_nil_iff, hf,
      and_false, decide_false, Bool.false_and, Bool.or_false]
    exact Dstk_dir stk ha' (fun k hk => da_low s stk dir k hk)

theorem Fq_step (follow : Bool) {s : List Nat} (stk : List (List Nat)) (dir : Nat) :
    Fq follow (skip (afterWord s)) stk (dirAfter s stk dir) = Fq follow s stk dir := by
  unfold Fq
  cases stk with
  | nil =>
    have h1 := da_one s [] dir
    rw [Bool.eq_iff_iff]
    simp only [bottom, Bool.or_eq_true, decide_eq_true_eq, h1, true_and]
    by_cases hr : skip (afterWord s) = []
    · rw [hr, ends_last hr]; simp only [endsSlash, true_and, decide_eq_true_eq, Bool.false_eq_true, or_false]
      by_cases hf : follow = true <;> by_cases hd : dir = 1 <;> by_cases ha : afterWord s = [] <;>
        simp [hf, hd, ha]
    · rw [ends_rest hr]; simp [hr]
  | cons r rs =>
    have h1 := da_one s (r :: rs) dir
    rw [Bool.eq_iff_iff]
    simp [bottom, h1]

theorem follows_iff (follow : Bool) {s : List Nat} (stk : List (List Nat)) (dir : Nat)
    (hstk : ∀ r ∈ stk, nsl r) (i1 : dir = 1 → bottom s stk = [])
    (i2 : stk ≠ [] → bottom s stk = [] → follow = true ∨ dir = 1) (hs : s ≠ []) :
    followsAt follow s stk ↔ (comps (skip (afterWord s)) ++ flat stk ≠ [] ∨ Fq follow s stk dir = true) := by
  unfold followsAt
  by_cases hr : skip (afterWord s) = []
  · cases stk with
    | nil =>
      have hd : dir ≠ 1 := fun e => hs (i1 e)
      simp [hr, flat, Fq, bottom, comps_nil, hd, ends_last hr]
    | cons r rs =>
      by_cases ha : allNil (r :: rs) = true
      · have hb := bottom_allNil (s := s) (stk := r :: rs) (by simp) ha
        have := i2 (by simp) hb
        simp only [hr, ne_eq, not_true_eq_false, true_and, reduceCtorEq, not_false_eq_true, or_true, true_iff]
        right; unfold Fq; rcases this with h | h <;> simp [h]
      · have hf : flat (r :: rs) ≠ [] := fun e => ha ((flat_nil hstk).1 e)
        simp [hr, comps_nil, hf]
  · have hc : comps (skip (afterWord s)) ≠ [] := comps_ne (nsl_skip _) hr
    simp [hr, hc]

theorem i1_step {s : List Nat} (stk : List (List Nat)) (dir : Nat) (hs : s ≠ [])
    (i1 : dir = 1 → bottom s stk = []) :
    dirAfter s stk dir = 1 → bottom (skip (afterWord s)) stk = [] := by
  intro h
  rcases (da_one s stk dir).1 h with e | ⟨e, hr, _⟩
  · cases stk with
    | nil => exact absurd (i1 e) hs
    | cons r rs => exact i1 e
  · subst e; exact hr

theorem i2_step (follow : Bool) {s : List Nat} (stk : List (List Nat)) (dir : Nat)
    (i2 : stk ≠ [] → bottom s stk = [] → follow = true ∨ dir = 1) :
    stk ≠ [] → bottom (skip (afterWord s)) stk = [] → follow = true ∨ dirAfter s stk dir = 1 := by
  intro hne hb
  cases stk with
  | nil => exact absurd rfl hne
  | cons r rs =>
    rcases i2 hne hb with h | h
    · exact .inl h
    · exact .inr ((da_one s _ dir).2 (.inl h))

theorem i2_push (follow : Bool) {s : List Nat} (stk : List (List Nat)) (dir : Nat)
    (i2 : stk ≠ [] → bottom s stk = [] → follow = true ∨ dir = 1) (hf : followsAt follow s stk) :
    bottom (skip (afterWord s)) stk = [] → follow = true ∨ dirAfter s stk dir = 1 := by
  intro hb
  cases stk with
  | nil =>
    have hr : skip (afterWord s) = [] := hb
    rcases hf with h | h | h | h
    · exact absurd hr h
    · exact .inl h
    · exact .inr ((da_one s [] dir).2 (.inr ⟨rfl, h⟩))
    · exact absurd rfl h
  | cons r rs => exact i2_step follow (r :: rs) dir i2 (by simp) hb

/-- The loop, from any state the walk is in: the answer is the rules'
for the components still to come. -/
theorem walkL_resolve (h : Boot W root) (follow : Bool) :
    ∀ (a b cur : Nat) (s : List Nat) (stk : List (List Nat)) (nl dir : Nat),
      SYMLINK_MAX - nl ≤ a → size s stk ≤ b → nsl s → (∀ r ∈ stk, nsl r) →
      (dir = 1 → bottom s stk = []) → (stk ≠ [] → bottom s stk = [] → follow = true ∨ dir = 1) →
      Resolve W root (Fq follow s stk dir) cur (comps s ++ flat stk) nl (Dq s stk dir)
        (walkL W root follow cur s stk nl dir) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro cur s stk nl dir ha hb hn hstk i1 i2
  by_cases hs : s = []
  · subst hs
    cases stk with
    | nil =>
      rw [walkL.eq_def]
      have : Resolve W root (Fq follow [] [] dir) cur [] nl (Dq [] [] dir) (fin W (Dq [] [] dir) (.ok cur)) := .nil
      simpa [comps_nil, flat, fin, Dq, allNil, endsSlash] using this
    | cons r stk' =>
      rw [walkL.eq_def]
      simp only [dite_true, comps_nil, List.nil_append, flat]
      rw [Dq_pop]
      exact ihb (size r stk') (by simp [size] at hb ⊢; omega) cur r stk' nl dir ha (Nat.le_refl _)
        (hstk r (List.mem_cons_self ..)) (fun x hx => hstk x (List.mem_cons_of_mem _ hx)) i1
        (fun _ hb' => i2 (by simp) hb')
  have hlt := rest_lt s hs
  have hsz : size (skip (afterWord s)) stk < b := by simp [size] at hb ⊢; omega
  rw [walkL.eq_def, comps_step hn hs]
  simp only [hs, dite_false, List.cons_append]
  by_cases hlong : NAME_MAX < (word s).length
  · simp only [hlong, ite_true]
    by_cases hd : W.isdir cur = true
    · simpa [hd] using Resolve.long_dir (f := Fq follow s stk dir) (n := nl) (d := Dq s stk dir)
        (ws := comps (skip (afterWord s)) ++ flat stk) hlong hd
    · have hd' : W.isdir cur = false := by simpa using hd
      simpa [hd'] using Resolve.long_notdir (f := Fq follow s stk dir) (n := nl) (d := Dq s stk dir)
        (ws := comps (skip (afterWord s)) ++ flat stk) hlong hd'
  simp only [hlong, ite_false]
  have hle := Nat.le_of_not_lt hlong
  have hone := stepL_one h cur (word s)
  cases hst : stepL W root cur (word s) with
  | error e => rw [hst] at hone; exact .fail hle hone
  | ok v =>
    rw [hst] at hone
    simp only
    have go : Resolve W root (Fq follow s stk dir) v (comps (skip (afterWord s)) ++ flat stk) nl (Dq s stk dir)
        (walkL W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir)) := by
      have := ihb (size (skip (afterWord s)) stk) hsz v (skip (afterWord s)) stk nl (dirAfter s stk dir) ha
        (Nat.le_refl _) (nsl_skip _) hstk (i1_step stk dir hs i1) (i2_step follow stk dir i2)
      rwa [Fq_step, Dq_step stk dir hs] at this
    cases hl : W.link v with
    | none => exact .step hle hone (.inl hl) go
    | some t =>
      simp only
      have hiff := follows_iff follow stk dir hstk i1 i2 hs
      by_cases hf : followsAt follow s stk
      · simp only [hf, ite_true]
        have hf' := hiff.1 hf
        by_cases hnl : SYMLINK_MAX ≤ nl
        · simp only [hnl, dite_true]
          exact .loop hle hone hl hf' hnl
        · simp only [hnl, dite_false]
          refine .link hle hone hl hf' (Nat.lt_of_not_le hnl) ?_
          have := iha (SYMLINK_MAX - (nl + 1)) (by omega) (size (skip t) (skip (afterWord s) :: stk))
            (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk) (nl + 1)
            (dirAfter s stk dir) (Nat.le_refl _) (Nat.le_refl _) (nsl_skip _)
            (fun x hx => by
              rcases List.mem_cons.1 hx with e | e
              · rw [e]; exact nsl_skip _
              · exact hstk x e)
            (i1_step stk dir hs i1) (fun _ hb' => i2_push follow stk dir i2 hf hb')
          rw [Dq_push stk dir t hs hstk] at this
          have hF : Fq follow (skip t) (skip (afterWord s) :: stk) (dirAfter s stk dir) = Fq follow s stk dir :=
            Fq_step follow stk dir
          rw [hF, comps_skip] at this
          simpa [flat, List.append_assoc] using this
      · simp only [hf, ite_false]
        have hf' : ¬ (comps (skip (afterWord s)) ++ flat stk ≠ [] ∨ Fq follow s stk dir = true) :=
          fun x => hf (hiff.2 x)
        refine .step hle hone (.inr ⟨?_, ?_⟩) go
        · exact Classical.byContradiction (fun x => hf' (.inl x))
        · cases hq : Fq follow s stk dir with
          | false => rfl
          | true => exact absurd (.inr hq) hf'

/-- The walk arrives where the path names, with the error the
reference kernel answers: for a lookup that follows a last link and
for one that does not. -/
theorem walk_names (h : Boot W root) (start : Nat) (follow : Bool) (s : List Nat) :
    Names W root start follow s (walkP W root start follow s) := by
  have := walkL_resolve h follow _ _ (if s.head? = some 47 then root else start) (skip s) [] 0 0
    (Nat.le_refl _) (Nat.le_refl _) (nsl_skip s) (by simp) (by simp) (by simp)
  refine .mk ?_
  have hF : Fq follow (skip s) [] 0 = (follow || slashed s) := by simp [Fq, bottom, slashed_skip]
  have hD : Dq (skip s) [] 0 = slashed s := by simp [Dq, allNil, slashed_skip]
  rw [hF, hD, comps_skip] at this
  simpa [flat, walkP] using this

/-- info: 'Files.Naming.walk_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_names

/-! ## The walk ends -/

/-- The loop's turns are bounded by what is left to read and, for
each link that may still be followed, the longest target and its
frame. -/
theorem walkT_le_aux (W : World) (root : Nat) (follow : Bool) (L : Nat)
    (hL : ∀ v t, W.link v = some t → t.length ≤ L) :
    ∀ (a b cur : Nat) (s : List Nat) (stk : List (List Nat)) (nl dir : Nat),
      SYMLINK_MAX - nl ≤ a → size s stk ≤ b →
      walkT W root follow cur s stk nl dir ≤ size s stk + (SYMLINK_MAX - nl) * (L + 1) + 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro cur s stk nl dir ha hb
  by_cases hs : s = []
  · subst hs
    cases stk with
    | nil => rw [walkT.eq_def]; simp
    | cons r stk' =>
      rw [walkT.eq_def]
      simp only [dite_true]
      have := ihb (size r stk') (by simp [size] at hb ⊢; omega) cur r stk' nl dir ha (Nat.le_refl _)
      simp [size] at this ⊢; omega
  have hlt := rest_lt s hs
  have hsz : size (skip (afterWord s)) stk < size s stk := by simp [size]; omega
  rw [walkT.eq_def]
  simp only [hs, dite_false]
  by_cases hlong : NAME_MAX < (word s).length
  · simp [hlong]
  simp only [hlong, ite_false]
  cases hst : stepL W root cur (word s) with
  | error e => simp
  | ok v =>
    simp only
    have go := fun d' => ihb (size (skip (afterWord s)) stk) (by omega) v (skip (afterWord s)) stk nl d' ha
      (Nat.le_refl _)
    cases hl : W.link v with
    | none => have := go (dirAfter s stk dir); simp only; omega
    | some t =>
      simp only
      by_cases hf : followsAt follow s stk
      · simp only [hf, ite_true]
        by_cases hnl : SYMLINK_MAX ≤ nl
        · simp [hnl]
        · simp only [hnl, dite_false]
          have := iha (SYMLINK_MAX - (nl + 1)) (by omega) (size (skip t) (skip (afterWord s) :: stk))
            (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk) (nl + 1)
            (dirAfter s stk dir) (Nat.le_refl _) (Nat.le_refl _)
          have ht := hL v t hl
          have hk := skip_length t
          have hm : (SYMLINK_MAX - nl) * (L + 1) = (SYMLINK_MAX - (nl + 1)) * (L + 1) + (L + 1) := by
            have : SYMLINK_MAX - nl = (SYMLINK_MAX - (nl + 1)) + 1 := by omega
            rw [this, Nat.succ_mul]
          have hz : size (skip t) (skip (afterWord s) :: stk) ≤ size s stk + L := by
            simp [size]; omega
          omega
      · simp only [hf, ite_false]
        have := go (dirAfter s stk dir); omega

/-- The walk's loop turns at most the path's length, and for each of
the SYMLINK_MAX links it may follow the longest target's length and
one more (the frame's closing), and one more times. -/
theorem walkT_le (W : World) (root start : Nat) (follow : Bool) (s : List Nat) (L : Nat)
    (hL : ∀ v t, W.link v = some t → t.length ≤ L) :
    walkT W root follow (if s.head? = some 47 then root else start) (skip s) [] 0 0 ≤
      s.length + SYMLINK_MAX * (L + 1) + 1 := by
  have := walkT_le_aux W root follow L hL _ _ (if s.head? = some 47 then root else start) (skip s) [] 0 0
    (Nat.le_refl _) (Nat.le_refl _)
  have hk := skip_length s
  simp [size] at this; omega

/-! ## The walk to the parent

`vfs_lookup_parent`'s walk (`want_last` zero) does not look the
path's last component up: it answers the directory the component
would be looked up in and hands the component out as a name.

* `lastTail`, `lastName`: the text handed out. `lastTail s` is `s`
  from its last component on (the component and the slashes after
  it; nothing when the path has no component), `lastName s` the
  component.
* `ParentOf`: the directory by the reference kernel's rule
  (fs/namei.c, filename_parentat: link_path_walk over all but the
  last component, each followed if it is a symbolic link, each a
  directory): what the components before the last name by `Resolve`
  with `f` and `d` both true. The last component is not looked up
  and not followed; "." and ".." there are names like any other. A
  last name over NAME_MAX is ENAMETOOLONG in a directory (`pfin`:
  the reference kernel answers it from the filesystem's lookup). A
  path with no component answers where it starts.
* `walkZ`, `walkPz`: the walk for either caller, `walkL` with one
  more arm: with `par` (the walk to the parent) and no frame open, a
  component that is its text's last is not stepped; the answer is
  where the walk stands, if a directory, and the text from there on.
  The second component is that text, empty where none is handed out.
  `walkZ_false`: without `par` it is `walkL`.
* `parent_names`, `parent_tail`: under `Boot`, `walkPz true` answers
  `ParentOf` and hands out `lastTail`.
-/

/-- A cursor's text from its last component on: the component and the
slashes after it. Of a text that begins with a component or is empty
(`skip` of anything). -/
def lastTail (s : List Nat) : List Nat :=
  if _ : s = [] then []
  else if skip (afterWord s) = [] then s
  else lastTail (skip (afterWord s))
termination_by s.length
decreasing_by exact rest_lt s (by assumption)

/-- The path's last component; empty when it has none. -/
def lastName (s : List Nat) : List Nat := word (lastTail (skip s))

/-- The parent's answer once the way there is resolved: a last name
too long is ENAMETOOLONG in a directory. -/
def pfin (name : List Nat) : Res → Res
  | .ok v => if NAME_MAX < name.length then .error .toolong else .ok v
  | .error e => .error e

/-- The directory the path's last component would be looked up in,
for a caller whose root is `root`, from `start`. -/
inductive ParentOf (W : World) (root start : Nat) (s : List Nat) : Res → Prop
  /-- No component: where the path starts. -/
  | none : comps s = [] → ParentOf W root start s (.ok (if s.head? = some 47 then root else start))
  /-- What the components before the last name, every link followed,
  and it must be a directory. -/
  | some {r : Res} : comps s ≠ [] →
      Resolve W root true (if s.head? = some 47 then root else start) (comps s).dropLast 0 true r →
      ParentOf W root start s (pfin (lastName s) r)

/-- `vfs_walk_run`'s loop for either walk. -/
def walkZ (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur : Nat) (s : List Nat)
    (stk : List (List Nat)) (nl dir : Nat) : Res × List Nat :=
  if _ : s = [] then
    match stk with
    | [] => (if dir ≠ 0 ∧ W.isdir cur = false then .error .notdir else .ok cur, [])
    | r :: stk' => walkZ par W root follow cur r stk' nl dir
  else if NAME_MAX < (word s).length then (.error (if W.isdir cur = true then .toolong else .notdir), [])
  else if par = true ∧ stk = [] ∧ skip (afterWord s) = [] then
    (if W.isdir cur = true then .ok cur else .error .notdir, s)
  else
    match stepL W root cur (word s) with
    | .error e => (.error e, [])
    | .ok v =>
      match W.link v with
      | none => walkZ par W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir)
      | some t =>
        if followsAt follow s stk then
          if _ : SYMLINK_MAX ≤ nl then (.error .loop, [])
          else walkZ par W root follow (if t.head? = some 47 then root else cur) (skip t)
            (skip (afterWord s) :: stk) (nl + 1) (dirAfter s stk dir)
        else walkZ par W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir)
termination_by (SYMLINK_MAX - nl, size s stk)
decreasing_by
  · exact Prod.Lex.right _ (by have hs : s = [] := by assumption
                               subst hs; simp [size])
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)
  · exact Prod.Lex.left _ _ (by have : ¬ SYMLINK_MAX ≤ nl := by assumption
                                omega)
  · exact Prod.Lex.right _ (by have := rest_lt s (by assumption); simp [size]; omega)

/-- `vfs_walk` for either walk. -/
def walkPz (par : Bool) (W : World) (root start : Nat) (follow : Bool) (s : List Nat) : Res × List Nat :=
  walkZ par W root follow (if s.head? = some 47 then root else start) (skip s) [] 0 0

theorem walkZ_false (W : World) (root : Nat) (follow : Bool) :
    ∀ (a b cur : Nat) (s : List Nat) (stk : List (List Nat)) (nl dir : Nat),
      SYMLINK_MAX - nl ≤ a → size s stk ≤ b →
      walkZ false W root follow cur s stk nl dir = (walkL W root follow cur s stk nl dir, []) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro cur s stk nl dir ha hb
  by_cases hs : s = []
  · subst hs
    cases stk with
    | nil => rw [walkZ.eq_def, walkL.eq_def]; simp
    | cons r stk' =>
      rw [walkZ.eq_def, walkL.eq_def]
      simp only [dite_true]
      exact ihb (size r stk') (by simp [size] at hb ⊢; omega) cur r stk' nl dir ha (Nat.le_refl _)
  have hlt := rest_lt s hs
  have hsz : size (skip (afterWord s)) stk < b := by simp [size] at hb ⊢; omega
  rw [walkZ.eq_def, walkL.eq_def]
  simp only [hs, dite_false]
  by_cases hlong : NAME_MAX < (word s).length
  · simp [hlong]
  simp only [hlong, ite_false, Bool.false_eq_true, false_and]
  cases hst : stepL W root cur (word s) with
  | error e => rfl
  | ok v =>
    simp only
    have go := fun d' => ihb _ hsz v (skip (afterWord s)) stk nl d' ha (Nat.le_refl _)
    cases hl : W.link v with
    | none => exact go _
    | some t =>
      simp only
      by_cases hf : followsAt follow s stk
      · simp only [hf, ite_true]
        by_cases hnl : SYMLINK_MAX ≤ nl
        · simp [hnl]
        · simp only [hnl, dite_false]
          exact iha (SYMLINK_MAX - (nl + 1)) (by omega) _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
      · simp only [hf, ite_false]; exact go _

theorem walkPz_false (W : World) (root start : Nat) (follow : Bool) (s : List Nat) :
    walkPz false W root start follow s = (walkP W root start follow s, []) :=
  walkZ_false W root follow _ _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem lastTail_last {s : List Nat} (hs : s ≠ []) (hr : skip (afterWord s) = []) : lastTail s = s := by
  rw [lastTail]; simp [hs, hr]

theorem lastTail_more {s : List Nat} (hs : s ≠ []) (hr : skip (afterWord s) ≠ []) :
    lastTail s = lastTail (skip (afterWord s)) := by
  rw [lastTail]; simp [hs, hr]

theorem flat_bottom {s : List Nat} : ∀ {stk : List (List Nat)}, stk ≠ [] → (∀ r ∈ stk, nsl r) →
    bottom s stk ≠ [] → flat stk ≠ []
  | [], h, _, _ => absurd rfl h
  | [r], _, hn, hb => by
    have : comps r ≠ [] := comps_ne (hn r (List.mem_cons_self ..)) hb
    simpa [flat] using this
  | r :: r' :: rs, _, hn, hb => by
    have := flat_bottom (s := r) (stk := r' :: rs) (by simp)
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hb
    simp only [flat, ne_eq, List.append_eq_nil_iff, not_and] at this ⊢
    intro _; exact this

/-- The parent's loop, from any state the walk is in: the directory
is the rules' for the components to come but the path's last, and
the text handed out is the path's from its last component on. -/
theorem walkZ_parent (h : Boot W root) (follow : Bool) :
    ∀ (a b cur : Nat) (s : List Nat) (stk : List (List Nat)) (nl dir : Nat),
      SYMLINK_MAX - nl ≤ a → size s stk ≤ b → nsl s → (∀ r ∈ stk, nsl r) → bottom s stk ≠ [] →
      ∃ r, Resolve W root true cur (comps s ++ flat stk).dropLast nl true r ∧
        (walkZ true W root follow cur s stk nl dir).1 = pfin (word (lastTail (bottom s stk))) r ∧
        (∀ d, (walkZ true W root follow cur s stk nl dir).1 = .ok d →
          (walkZ true W root follow cur s stk nl dir).2 = lastTail (bottom s stk)) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro cur s stk nl dir ha hb hn hstk hbot
  by_cases hs : s = []
  · subst hs
    cases stk with
    | nil => exact absurd rfl hbot
    | cons r stk' =>
      rw [walkZ.eq_def]
      simp only [dite_true, comps_nil, List.nil_append, flat]
      exact ihb (size r stk') (by simp [size] at hb ⊢; omega) cur r stk' nl dir ha (Nat.le_refl _)
        (hstk r (List.mem_cons_self ..)) (fun x hx => hstk x (List.mem_cons_of_mem _ hx)) hbot
  have hlt := rest_lt s hs
  have hsz : size (skip (afterWord s)) stk < b := by simp [size] at hb ⊢; omega
  by_cases hterm : stk = [] ∧ skip (afterWord s) = []
  · -- the path's last component
    obtain ⟨rfl, hr⟩ := hterm
    have hc : comps s = [word s] := by rw [comps_step hn hs, hr]; rfl
    have hlt' : lastTail (bottom s []) = s := lastTail_last hs hr
    refine ⟨fin W true (.ok cur), by simpa [hc, flat] using (Resolve.nil (W := W) (root := root) (f := true)
      (cur := cur) (n := nl) (d := true)), ?_, ?_⟩
    · rw [walkZ.eq_def, hlt']
      simp only [hs, dite_false, hr, and_self, ite_true]
      by_cases hlong : NAME_MAX < (word s).length <;> by_cases hd : W.isdir cur = true <;>
        simp [hlong, hd, fin, pfin]
    · intro d
      rw [walkZ.eq_def, hlt']
      simp only [hs, dite_false, hr, and_self, ite_true]
      by_cases hlong : NAME_MAX < (word s).length <;> simp [hlong]
  -- a component to walk
  have hmore : comps (skip (afterWord s)) ++ flat stk ≠ [] := by
    by_cases hk : stk = []
    · have hr : skip (afterWord s) ≠ [] := fun e => hterm ⟨hk, e⟩
      simp [comps_ne (nsl_skip _) hr]
    · have := flat_bottom hk hstk hbot
      simp [this]
  have hfa : followsAt follow s stk := by
    by_cases hk : stk = []
    · exact .inl (fun e => hterm ⟨hk, e⟩)
    · exact .inr (.inr (.inr hk))
  have hbot' : bottom (skip (afterWord s)) stk ≠ [] := by
    cases stk with
    | nil => exact fun e => hterm ⟨rfl, e⟩
    | cons r rs => exact hbot
  have hlast : lastTail (bottom (skip (afterWord s)) stk) = lastTail (bottom s stk) := by
    cases stk with
    | nil => exact (lastTail_more hs (fun e => hterm ⟨rfl, e⟩)).symm
    | cons r rs => rfl
  have hdl : (comps s ++ flat stk).dropLast = word s :: (comps (skip (afterWord s)) ++ flat stk).dropLast := by
    rw [comps_step hn hs, List.cons_append]
    obtain ⟨x, xs, e⟩ := List.exists_cons_of_ne_nil hmore
    rw [e]; rfl
  rw [walkZ.eq_def, hdl]
  simp only [hs, dite_false, hterm, and_false, ite_false]
  by_cases hlong : NAME_MAX < (word s).length
  · simp only [hlong, ite_true]
    by_cases hd : W.isdir cur = true
    · exact ⟨_, .long_dir hlong hd, by simp [hd, pfin], by simp⟩
    · have hd' : W.isdir cur = false := by simpa using hd
      exact ⟨_, .long_notdir hlong hd', by simp [hd', pfin], by simp⟩
  simp only [hlong, ite_false]
  have hle := Nat.le_of_not_lt hlong
  have hone := stepL_one h cur (word s)
  cases hst : stepL W root cur (word s) with
  | error e => rw [hst] at hone; exact ⟨_, .fail hle hone, by simp [pfin], by simp⟩
  | ok v =>
    rw [hst] at hone
    simp only
    cases hl : W.link v with
    | none =>
      simp only
      obtain ⟨r, h1, h2, h3⟩ := ihb (size (skip (afterWord s)) stk) hsz v (skip (afterWord s)) stk nl
        (dirAfter s stk dir) ha (Nat.le_refl _) (nsl_skip _) hstk hbot'
      rw [hlast] at h2 h3
      exact ⟨r, .step hle hone (.inl hl) h1, h2, h3⟩
    | some t =>
      simp only [hfa, ite_true]
      by_cases hnl : SYMLINK_MAX ≤ nl
      · simp only [hnl, dite_true]
        exact ⟨_, .loop hle hone hl (.inr rfl) hnl, by simp [pfin], by simp⟩
      · simp only [hnl, dite_false]
        obtain ⟨r, h1, h2, h3⟩ := iha (SYMLINK_MAX - (nl + 1)) (by omega)
          (size (skip t) (skip (afterWord s) :: stk))
          (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk) (nl + 1)
          (dirAfter s stk dir) (Nat.le_refl _) (Nat.le_refl _) (nsl_skip _)
          (fun x hx => by
            rcases List.mem_cons.1 hx with e | e
            · rw [e]; exact nsl_skip _
            · exact hstk x e) hbot'
        have hb2 : bottom (skip t) (skip (afterWord s) :: stk) = bottom (skip (afterWord s)) stk := rfl
        rw [hb2, hlast] at h2 h3
        refine ⟨r, .link hle hone hl (.inr rfl) (Nat.lt_of_not_le hnl) ?_, h2, h3⟩
        have e : (comps (skip t) ++ flat (skip (afterWord s) :: stk)).dropLast =
            comps t ++ (comps (skip (afterWord s)) ++ flat stk).dropLast := by
          rw [comps_skip, flat, List.dropLast_append_of_ne_nil hmore]
        rw [e] at h1
        simpa using h1

/-- The walk to the parent answers the directory the reference
kernel's rules name. -/
theorem parent_names (h : Boot W root) (start : Nat) (follow : Bool) (s : List Nat) :
    ParentOf W root start s (walkPz true W root start follow s).1 := by
  by_cases hc : comps s = []
  · have hk : skip s = [] := by
      refine Classical.byContradiction (fun hne => ?_)
      exact comps_ne (nsl_skip s) hne (by rw [comps_skip]; exact hc)
    have : (walkPz true W root start follow s).1 = .ok (if s.head? = some 47 then root else start) := by
      unfold walkPz; rw [hk, walkZ.eq_def]; simp
    rw [this]; exact .none hc
  · have hk : skip s ≠ [] := fun e => hc (by rw [← comps_skip, e]; rfl)
    obtain ⟨r, h1, h2, _⟩ := walkZ_parent h follow _ _ (if s.head? = some 47 then root else start) (skip s) [] 0 0
      (Nat.le_refl _) (Nat.le_refl _) (nsl_skip s) (by simp) hk
    have e : (walkPz true W root start follow s).1 = pfin (lastName s) r := h2
    rw [e]
    refine .some hc ?_
    simpa [flat, comps_skip] using h1

/-- And hands out the path's text from its last component on. -/
theorem parent_tail (h : Boot W root) (start : Nat) (follow : Bool) (s : List Nat) (d : Nat)
    (hd : (walkPz true W root start follow s).1 = .ok d) :
    (walkPz true W root start follow s).2 = lastTail (skip s) := by
  by_cases hk : skip s = []
  · unfold walkPz; rw [hk, walkZ.eq_def, lastTail]; simp
  · obtain ⟨r, _, _, h3⟩ := walkZ_parent h follow _ _ (if s.head? = some 47 then root else start) (skip s) [] 0 0
      (Nat.le_refl _) (Nat.le_refl _) (nsl_skip s) (by simp) hk
    exact h3 d hd

end Files.Naming
