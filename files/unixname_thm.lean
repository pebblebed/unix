-- Copyright 2026 Pebblebed Management Company, LLC.
import files.unixname_step

/-!
# files/unixname_thm.lean

What files/unixname.lean's invariant says of a run (PLAN.md, n2f.2).
Of every state reached, any number of CPUs, each forever claiming and
binding a record, setting its backlog, closing it, making pairs,
connecting them to any key and accepting from any record:

* `name_mutex`: two CPUs inside sections of the name lock are one.
* `name_unique`: no two published records have one key. A bind that
  finds its key published answers EADDRINUSE and publishes nothing
  (`bind_publishes`: at the publication no record has the key).
* `pair_count`: a pair's count is the references kept elsewhere, the
  cells that name it and what the CPUs hold: a connection waiting in
  a queue is a counted holder. Whence `queued_live` (a pair a cell
  names is not freed, whatever its client did meanwhile),
  `held_live`, and `freed_unqueued` (at count zero no cell names the
  pair).
* `enqueue_fills`, `enqueue_refused`, `accept_empties`,
  `drain_empties`: the enqueue's compare-and-swap of an empty cell
  leaves the cell with the connection and answers 0, and of a taken
  cell changes nothing; an accept's and a drain's exchange leave the
  cell empty and the CPU with what it held. With `pair_count`: a
  connection queued is taken once.
* `connect_lands`: at its enqueue a connect names a cell of a record
  that is claimed and published under the key it asked for: never a
  free record's cell, never a record unpublished by a close (a
  connect racing the listener's close is before its unpublication or
  finds no name).
* `free_empty`: a free record has no name, no backlog and every cell
  empty: the close's drain left nothing, and nothing came after it.
* `unixname_tso`: the program has no plain store, so every state an
  x86-TSO run reaches is one a sequentially consistent run reaches
  with every buffer empty, and the theorems hold of it.

Relied on, not proved here: the adaptive lock is its specification
(concurrency/adaptive_spec.lean); a name is its key (files/
unixname.lean, "A name is a key"); the test's discipline is the
callers' (files/unix_glue.c: a record is bound, listened on, closed
and freed by the socket that claimed it, the close with no other
call on that socket in flight; a token is not 0 and is one socket's);
a count does not wrap. Not stated: that an accept takes the
connection that waited longest (the least stamp among the cells, by
the text of the scan under the lock; files/unixname_sim.py checks it
on executions); any bound in steps (every loop here is a scan of the
pool or of a record's cells, UNIX_NAMES_MAX or UNIX_BACKLOG_MAX
passes).
-/

set_option warningAsError true

namespace Files.Unixname
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- Two CPUs inside sections of the name lock are one. -/
theorem name_mutex {s : Sys n} (hr : Reach prog (init n) s) (c c' : Fin n)
    (hc : holding (s.cpu c)) (hc' : holding (s.cpu c')) : c = c' :=
  mutex (Inv_reach hr) c c' hc hc'

/-- No two published records have one key. -/
theorem name_unique {s : Sys n} (hr : Reach prog (init n) s) (i j : Nat) (hi1 : 1 ≤ i) (hi : i ≤ 64)
    (hj1 : 1 ≤ j) (hj : j ≤ 64) (he : s.g "nkey" i = s.g "nkey" j) (hnz : s.g "nkey" i ≠ 0) : i = j :=
  (Inv_reach hr).uq i j hi1 hi hj1 hj he hnz

/-- At a bind's publication no record has the key. -/
theorem bind_publishes {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 40)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 64) : s.g "nkey" j ≠ (s.cpu k).l "key" :=
  ((Inv_reach hr).cpu k).b40 hp j hj1 (by omega)

/-- A pair's count is the references kept elsewhere, the cells that
name it and what the CPUs hold. -/
theorem pair_count {s : Sys n} (hr : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "refs" x = s.g "ext" x + countBelow s.g "q" x 2080 + cpuSum s.cpu (holds x) :=
  (Inv_reach hr).eq x hx

/-- A pair a cell names is not freed: its count is at least one. -/
theorem queued_live {s : Sys n} (hr : Reach prog (init n) s) (i x : Nat) (hi : i < 2080) (hx : x ≠ 0)
    (hc : s.g "q" i = x) : 1 ≤ s.g "refs" x := by
  have h1 := pair_count hr x hx
  have h2 := countBelow_pos s.g "q" x 2080 i hi hc
  omega

/-- A pair a CPU holds is not freed. -/
theorem held_live {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (x : Nat) (hx : x ≠ 0) :
    holds x (s.cpu k) ≤ s.g "refs" x :=
  (Inv_reach hr).held_le k x hx

/-- At count zero no cell names the pair, no CPU holds it and none is
kept elsewhere. -/
theorem freed_unqueued {s : Sys n} (hr : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0)
    (hz : s.g "refs" x = 0) :
    s.g "ext" x = 0 ∧ (∀ i, i < 2080 → s.g "q" i ≠ x) ∧ ∀ k, holds x (s.cpu k) = 0 := by
  have h1 := pair_count hr x hx
  refine ⟨by omega, fun i hi hc => ?_, fun k => ?_⟩
  · have := queued_live hr i x hi hx hc; omega
  · have := held_live hr k x hx; omega

/-- A connect's enqueue names a cell of a record that is claimed and
published under the key asked for, inside the pool. -/
theorem connect_lands {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 191) :
    ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") / 32 = (s.cpu k).l "r" ∧
      (s.cpu k).l "r" * 32 + (s.cpu k).l "fj" < 2080 ∧
      s.g "nkey" ((s.cpu k).l "r") = (s.cpu k).l "key" ∧ (s.cpu k).l "key" ≠ 0 ∧
      s.g "nst" ((s.cpu k).l "r") ≠ 0 := by
  have h := Inv_reach hr
  have hrn := (h.cpu k).rnz (by omega)
  obtain ⟨hkey, hr64⟩ := (h.cpu k).cf (by omega) hrn
  have hknz := (h.cpu k).knz (by omega)
  have hfj := (h.cpu k).cfj2 (by omega)
  refine ⟨by omega, by omega, hkey, hknz, fun h0 => ?_⟩
  have := (h.dead _ h0).1
  rw [hkey] at this; exact hknz this

/-- A free record has no name, no backlog and every cell empty. -/
theorem free_empty {s : Sys n} (hr : Reach prog (init n) s) (r : Nat) (h0 : s.g "nst" r = 0) :
    s.g "nkey" r = 0 ∧ s.g "nbl" r = 0 ∧ ∀ i, i / 32 = r → s.g "q" i = 0 :=
  (Inv_reach hr).dead r h0

set_option maxRecDepth 100000 in
/-- The enqueue's compare-and-swap of an empty cell leaves the cell
with the connection and answers 0. -/
theorem enqueue_fills (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 191)
    (he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") = 0) :
    (step prog s k v).g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") = (s.cpu k).l "e" ∧
      ((step prog s k v).cpu k).l "ok" = 0 := by
  step_simp hp prog_eq
  simp [Store.set_def, he]

set_option maxRecDepth 100000 in
/-- A cell that is taken answers the enqueue with what it holds and
is left as it was: the caller keeps its connection. -/
theorem enqueue_refused (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 191)
    (he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") ≠ 0) :
    (step prog s k v).g = s.g ∧ ((step prog s k v).cpu k).l "ok" ≠ 0 := by
  step_simp hp prog_eq
  simp [he]

set_option maxRecDepth 100000 in
/-- An accept's exchange leaves the cell empty and the CPU with what
the cell held. -/
theorem accept_empties (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 236) :
    (step prog s k v).g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "bj") = 0 ∧
      ((step prog s k v).cpu k).l "e" = s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "bj") := by
  step_simp hp prog_eq
  simp [Store.set_def]

set_option maxRecDepth 100000 in
/-- A drain's exchange likewise. -/
theorem drain_empties (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 97) :
    (step prog s k v).g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "j") = 0 ∧
      ((step prog s k v).cpu k).l "e" = s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "j") := by
  rcases hp with hp | hp
  · step_simp hp prog_eq
    simp [Store.set_def]
  · step_simp hp prog_eq
    simp [Store.set_def]

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem unixname_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem name_unique_tso {T : SysT n} (h : ReachT prog (initT n) T) (i j : Nat) (hi1 : 1 ≤ i) (hi : i ≤ 64)
    (hj1 : 1 ≤ j) (hj : j ≤ 64) (he : T.g "nkey" i = T.g "nkey" j) (hnz : T.g "nkey" i ≠ 0) : i = j :=
  name_unique (unixname_tso h).1 i j hi1 hi hj1 hj he hnz

theorem pair_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : x ≠ 0) :
    T.g "refs" x = T.g "ext" x + countBelow T.g "q" x 2080 + cpuSum T.cpu (holds x) :=
  pair_count (unixname_tso h).1 x hx

theorem free_empty_tso {T : SysT n} (h : ReachT prog (initT n) T) (r : Nat) (h0 : T.g "nst" r = 0) :
    T.g "nkey" r = 0 ∧ T.g "nbl" r = 0 ∧ ∀ i, i / 32 = r → T.g "q" i = 0 :=
  free_empty (unixname_tso h).1 r h0

/-- info: 'Files.Unixname.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Unixname.connect_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms connect_lands
/-- info: 'Files.Unixname.unixname_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unixname_tso

end Files.Unixname
