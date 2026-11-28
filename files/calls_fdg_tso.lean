-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_inv
import files.calls_fdg_ctab

/-!
# files/calls_fdg_tso.lean

The descriptor calls joined to the growing table, with the lock's
real bodies, under x86-TSO (PLAN.md, c26b; over files/fdg.lean).

The argument is files/fdg_foot.lean's, which is of any program with the
table's text in it and a map onto the table's places: its `Setup` wants
the check of every instruction through the map (`key`: here of `progR`'s
5200 through the composed map `mc`, both pc maps read from their tries,
a hundred pcs a kernel evaluation) and every reachable state beside a
state of the logical program (files/calls_fdg_inv.lean's `beside`). That
is `setup`; nothing of the footprint is argued again. The check passing
says of the call layer that the calls' own instructions store nothing
plainly and leave no window of the table's, so the words stored plainly
are the table's and the storages', and the windows are the table's own
sections at mapped places.

## What is proved

For every TSO-reachable state `T` of `progR`, any number of CPUs:

* `calls_tso`: `T.view`, every store buffer drained, is reachable
  under SC, so every theorem of files/calls_fdg_inv.lean holds of it;
* `storage_pending_tso`, `table_pending_tso`, `count_pending_tso`,
  `unprot_tso`: what may be pending (a storage's word of a storage in
  the CPU's footprint and no other's; a table's storage or size
  likewise; a new table's count), and that every other word is in
  memory as the view has it;
* `access_out_tso`: no instruction loads or stores a word of a
  storage that is not out, in memory;
* `open_file_count_tso`, `freed_unheld_tso`: the file count in memory
  is the slots naming it in the logical state the view stands beside
  plus the references held, a CPU inside a call among the holders;
* `call_live_tso`, `call_holds_hf_tso`, `call_holds_ab_tso`: a call's
  file's count in memory is at least one while the call holds it;
* `resv_own_at_tso`: fd_commit's and fd_unreserve's stores in
  sys_pipe2's three are to a slot whose mark is set in the view (a
  mark is stored plainly, and memory has it once the storing CPU's
  buffer drains, which its release does before another CPU can take
  the lock) and which this CPU alone holds reserved.

The chunks were written by files/calls_fdg_regen.py, which was
retired with the fixed table's family (PLAN.md, x-delete-fd-lean);
edit this file.
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model
open Files.Fdg (heldF heldR heldT SB isP)
open Files.Fdg.Foot (Setup protW sfoot tfoot)
open Files.CallsFdg (markStores holdsHf holdsAB CJ)

variable {n : Nat}

/-- The composed map with both pc maps read from their tries
(files/calls_fdg_tab.lean's `m_eq`, files/calls_fdg_inv_tab.lean's
`rc_eq`): the same map, for the kernel's evaluation only. -/
def mcF : RMap :=
  { keepW := CallsFdg.mF.keepW, keepL := CallsFdg.mF.keepL,
    φ := fun p => CallsFdg.mF.φ (rcF.φ p) }

theorem mc_eq : mc = mcF := by
  unfold mc mcF
  rw [CallsFdg.m_eq, rc_eq]

/-- The check at one pc of the literal program. -/
def chkAt (p : Nat) : Bool :=
  match progRL[p]? with
  | some ins => Fdg.insCheck mc.φ p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_chkAt (lo n : Nat)
    (h : seqAll (fun p ins => Fdg.insCheck mc.φ p ins) lo ((progRL.drop lo).take n) = true) :
    (List.range' lo n).all chkAt = true :=
  all_range'_seq (L := progRL) (f := fun p ins => Fdg.insCheck mc.φ p ins)
    (fun p a hc => by simp only [chkAt, hc]) (fun p hc => by simp only [chkAt, hc]) h

/-- A chunk: down the list, the composed map read from the tries. -/
macro "jchk" : tactic =>
  `(tactic| (refine all_chkAt _ _ ?_
             simp only [Fdg.insCheck, Fdg.chkWin, Fdg.chkWinA, Fdg.refsSt, Fdg.chkWinN, Fdg.nsBr,
               Fdg.ntBr, Fdg.pubSt, Fdg.chkN2, Fdg.n2Br, Fdg.chkStor, Fdg.chkP, Fdg.chkT,
               Fdg.chkRefs, mc_eq]
             decide +kernel))

set_option maxRecDepth 100000 in
theorem jchk0 : (List.range' 0 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk1 : (List.range' 100 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk2 : (List.range' 200 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk3 : (List.range' 300 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk4 : (List.range' 400 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk5 : (List.range' 500 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk6 : (List.range' 600 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk7 : (List.range' 700 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk8 : (List.range' 800 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk9 : (List.range' 900 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk10 : (List.range' 1000 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk11 : (List.range' 1100 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk12 : (List.range' 1200 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk13 : (List.range' 1300 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk14 : (List.range' 1400 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk15 : (List.range' 1500 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk16 : (List.range' 1600 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk17 : (List.range' 1700 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk18 : (List.range' 1800 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk19 : (List.range' 1900 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk20 : (List.range' 2000 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk21 : (List.range' 2100 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk22 : (List.range' 2200 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk23 : (List.range' 2300 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk24 : (List.range' 2400 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk25 : (List.range' 2500 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk26 : (List.range' 2600 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk27 : (List.range' 2700 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk28 : (List.range' 2800 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk29 : (List.range' 2900 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk30 : (List.range' 3000 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk31 : (List.range' 3100 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk32 : (List.range' 3200 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk33 : (List.range' 3300 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk34 : (List.range' 3400 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk35 : (List.range' 3500 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk36 : (List.range' 3600 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk37 : (List.range' 3700 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk38 : (List.range' 3800 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk39 : (List.range' 3900 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk40 : (List.range' 4000 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk41 : (List.range' 4100 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk42 : (List.range' 4200 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk43 : (List.range' 4300 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk44 : (List.range' 4400 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk45 : (List.range' 4500 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk46 : (List.range' 4600 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk47 : (List.range' 4700 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk48 : (List.range' 4800 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk49 : (List.range' 4900 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk50 : (List.range' 5000 100).all chkAt = true := by jchk
set_option maxRecDepth 100000 in
theorem jchk51 : (List.range' 5100 100).all chkAt = true := by jchk

set_option maxRecDepth 100000 in
theorem key (pc : Nat) (ins : Instr) (hins : progR[pc]? = some ins) :
    Fdg.insCheck mc.φ pc ins = true := by
  rw [progR_eq] at hins
  have hp : pc < 5200 := by
    have := (List.getElem?_eq_some_iff.1 hins).1
    rw [progRL_length] at this
    exact this
  have hmem : ∀ lo len, lo ≤ pc → pc < lo + len → pc ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  have hc : chkAt pc = true := by
    by_cases h0 : pc < 100
    · exact List.all_eq_true.1 jchk0 pc (hmem 0 100 (by omega) (by omega))
    by_cases h1 : pc < 200
    · exact List.all_eq_true.1 jchk1 pc (hmem 100 100 (by omega) (by omega))
    by_cases h2 : pc < 300
    · exact List.all_eq_true.1 jchk2 pc (hmem 200 100 (by omega) (by omega))
    by_cases h3 : pc < 400
    · exact List.all_eq_true.1 jchk3 pc (hmem 300 100 (by omega) (by omega))
    by_cases h4 : pc < 500
    · exact List.all_eq_true.1 jchk4 pc (hmem 400 100 (by omega) (by omega))
    by_cases h5 : pc < 600
    · exact List.all_eq_true.1 jchk5 pc (hmem 500 100 (by omega) (by omega))
    by_cases h6 : pc < 700
    · exact List.all_eq_true.1 jchk6 pc (hmem 600 100 (by omega) (by omega))
    by_cases h7 : pc < 800
    · exact List.all_eq_true.1 jchk7 pc (hmem 700 100 (by omega) (by omega))
    by_cases h8 : pc < 900
    · exact List.all_eq_true.1 jchk8 pc (hmem 800 100 (by omega) (by omega))
    by_cases h9 : pc < 1000
    · exact List.all_eq_true.1 jchk9 pc (hmem 900 100 (by omega) (by omega))
    by_cases h10 : pc < 1100
    · exact List.all_eq_true.1 jchk10 pc (hmem 1000 100 (by omega) (by omega))
    by_cases h11 : pc < 1200
    · exact List.all_eq_true.1 jchk11 pc (hmem 1100 100 (by omega) (by omega))
    by_cases h12 : pc < 1300
    · exact List.all_eq_true.1 jchk12 pc (hmem 1200 100 (by omega) (by omega))
    by_cases h13 : pc < 1400
    · exact List.all_eq_true.1 jchk13 pc (hmem 1300 100 (by omega) (by omega))
    by_cases h14 : pc < 1500
    · exact List.all_eq_true.1 jchk14 pc (hmem 1400 100 (by omega) (by omega))
    by_cases h15 : pc < 1600
    · exact List.all_eq_true.1 jchk15 pc (hmem 1500 100 (by omega) (by omega))
    by_cases h16 : pc < 1700
    · exact List.all_eq_true.1 jchk16 pc (hmem 1600 100 (by omega) (by omega))
    by_cases h17 : pc < 1800
    · exact List.all_eq_true.1 jchk17 pc (hmem 1700 100 (by omega) (by omega))
    by_cases h18 : pc < 1900
    · exact List.all_eq_true.1 jchk18 pc (hmem 1800 100 (by omega) (by omega))
    by_cases h19 : pc < 2000
    · exact List.all_eq_true.1 jchk19 pc (hmem 1900 100 (by omega) (by omega))
    by_cases h20 : pc < 2100
    · exact List.all_eq_true.1 jchk20 pc (hmem 2000 100 (by omega) (by omega))
    by_cases h21 : pc < 2200
    · exact List.all_eq_true.1 jchk21 pc (hmem 2100 100 (by omega) (by omega))
    by_cases h22 : pc < 2300
    · exact List.all_eq_true.1 jchk22 pc (hmem 2200 100 (by omega) (by omega))
    by_cases h23 : pc < 2400
    · exact List.all_eq_true.1 jchk23 pc (hmem 2300 100 (by omega) (by omega))
    by_cases h24 : pc < 2500
    · exact List.all_eq_true.1 jchk24 pc (hmem 2400 100 (by omega) (by omega))
    by_cases h25 : pc < 2600
    · exact List.all_eq_true.1 jchk25 pc (hmem 2500 100 (by omega) (by omega))
    by_cases h26 : pc < 2700
    · exact List.all_eq_true.1 jchk26 pc (hmem 2600 100 (by omega) (by omega))
    by_cases h27 : pc < 2800
    · exact List.all_eq_true.1 jchk27 pc (hmem 2700 100 (by omega) (by omega))
    by_cases h28 : pc < 2900
    · exact List.all_eq_true.1 jchk28 pc (hmem 2800 100 (by omega) (by omega))
    by_cases h29 : pc < 3000
    · exact List.all_eq_true.1 jchk29 pc (hmem 2900 100 (by omega) (by omega))
    by_cases h30 : pc < 3100
    · exact List.all_eq_true.1 jchk30 pc (hmem 3000 100 (by omega) (by omega))
    by_cases h31 : pc < 3200
    · exact List.all_eq_true.1 jchk31 pc (hmem 3100 100 (by omega) (by omega))
    by_cases h32 : pc < 3300
    · exact List.all_eq_true.1 jchk32 pc (hmem 3200 100 (by omega) (by omega))
    by_cases h33 : pc < 3400
    · exact List.all_eq_true.1 jchk33 pc (hmem 3300 100 (by omega) (by omega))
    by_cases h34 : pc < 3500
    · exact List.all_eq_true.1 jchk34 pc (hmem 3400 100 (by omega) (by omega))
    by_cases h35 : pc < 3600
    · exact List.all_eq_true.1 jchk35 pc (hmem 3500 100 (by omega) (by omega))
    by_cases h36 : pc < 3700
    · exact List.all_eq_true.1 jchk36 pc (hmem 3600 100 (by omega) (by omega))
    by_cases h37 : pc < 3800
    · exact List.all_eq_true.1 jchk37 pc (hmem 3700 100 (by omega) (by omega))
    by_cases h38 : pc < 3900
    · exact List.all_eq_true.1 jchk38 pc (hmem 3800 100 (by omega) (by omega))
    by_cases h39 : pc < 4000
    · exact List.all_eq_true.1 jchk39 pc (hmem 3900 100 (by omega) (by omega))
    by_cases h40 : pc < 4100
    · exact List.all_eq_true.1 jchk40 pc (hmem 4000 100 (by omega) (by omega))
    by_cases h41 : pc < 4200
    · exact List.all_eq_true.1 jchk41 pc (hmem 4100 100 (by omega) (by omega))
    by_cases h42 : pc < 4300
    · exact List.all_eq_true.1 jchk42 pc (hmem 4200 100 (by omega) (by omega))
    by_cases h43 : pc < 4400
    · exact List.all_eq_true.1 jchk43 pc (hmem 4300 100 (by omega) (by omega))
    by_cases h44 : pc < 4500
    · exact List.all_eq_true.1 jchk44 pc (hmem 4400 100 (by omega) (by omega))
    by_cases h45 : pc < 4600
    · exact List.all_eq_true.1 jchk45 pc (hmem 4500 100 (by omega) (by omega))
    by_cases h46 : pc < 4700
    · exact List.all_eq_true.1 jchk46 pc (hmem 4600 100 (by omega) (by omega))
    by_cases h47 : pc < 4800
    · exact List.all_eq_true.1 jchk47 pc (hmem 4700 100 (by omega) (by omega))
    by_cases h48 : pc < 4900
    · exact List.all_eq_true.1 jchk48 pc (hmem 4800 100 (by omega) (by omega))
    by_cases h49 : pc < 5000
    · exact List.all_eq_true.1 jchk49 pc (hmem 4900 100 (by omega) (by omega))
    by_cases h50 : pc < 5100
    · exact List.all_eq_true.1 jchk50 pc (hmem 5000 100 (by omega) (by omega))
    exact List.all_eq_true.1 jchk51 pc (hmem 5100 100 (by omega) (by omega))
  simpa only [chkAt, hins] using hc

/-- `progR` with the composed map is a program files/fdg_foot.lean's
argument is of. -/
theorem setup : Setup progR mc :=
  ⟨key, fun _ h => by obtain ⟨a, j⟩ := beside h; exact ⟨a, j.ci⟩⟩

/-! ## The theorems -/

/-- **The program under TSO.** Every state it reaches under TSO has,
with its store buffers drained, a state it reaches under SC. -/
theorem calls_tso {T : SysT n} (h : ReachT progR (initT n) T) : Reach progR (init n) T.view :=
  Fdg.Foot.tso setup h

/-- A word not stored plainly is in memory as the view has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progR (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x :=
  Fdg.Foot.unprot_tso setup h hw x

/-- A pending store to a storage's word is to a storage that is out,
in the storing CPU's footprint and in no other's. -/
theorem storage_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : isP e.1) :
    ∃ x, x ≠ 0 ∧ x * 1024 ≤ e.2.1 ∧ e.2.1 < x * 1024 + 1024 ∧ T.g "slive" x = 1 ∧
      ∀ j', j' ≠ j → ¬ sfoot mc T.view j' x :=
  Fdg.Foot.storage_pending_tso setup h j e he hn

/-- A pending store to a table's storage or size is to a table in the
storing CPU's footprint and in no other's. -/
theorem table_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "stor" ∨ e.1 = "cap") :
    tfoot mc T.view j e.2.1 ∧ ∀ j', j' ≠ j → ¬ tfoot mc T.view j' e.2.1 :=
  Fdg.Foot.table_pending_tso setup h j e he hn

/-- A pending store to a count is the allocator's, of a table no
other CPU has a share of. -/
theorem count_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧
    ∀ c, c ≠ j → (heldT (mc.abs (T.cpu c))).count e.2.1 = 0 :=
  Fdg.Foot.count_pending_tso setup h j e he hn

/-- No instruction loads or stores a word of a storage that is not
out, in memory, when it is about to run. -/
theorem access_out_tso {T : SysT n} (h : ReachT progR (initT n) T) (k : Fin n)
    {ins : Instr} {r : Ref} (hins : progR[(T.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (T.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ T.g "slive" x = 1 :=
  Fdg.Foot.access_out_tso setup h k hins hrf hn

theorem fcnt_unprot : ¬ protW "fcnt" := by simp [protW, isP]

/-- The open-file count in memory. -/
theorem open_file_count_tso {T : SysT n} (h : ReachT progR (initT n) T) :
    ∃ a : Sys n, CJ mc T.view a ∧ ∀ x, 1 ≤ x → T.g "fcnt" x =
      countBelow a.g "slot" x SB + cpuSum T.cpu (fun c => (heldF (mc.abs c)).count x) := by
  obtain ⟨a, j, hc⟩ := open_file_count (calls_tso h)
  refine ⟨a, j, fun x hx => ?_⟩
  rw [← unprot_tso h fcnt_unprot x]; exact hc x hx

/-- No CPU holds a file whose count in memory is zero. -/
theorem freed_unheld_tso {T : SysT n} (h : ReachT progR (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "fcnt" x = 0) (c : Fin n) : x ∉ heldF (mc.abs (T.cpu c)) :=
  freed_unheld (calls_tso h) x hx (by rw [unprot_tso h fcnt_unprot x]; exact hz) c

/-- The file a call holds is not freed under it, in memory. -/
theorem call_live_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : mc.φ (T.cpu c).pc = 733) : 1 ≤ T.g "fcnt" ((T.cpu c).l "f") := by
  rw [← unprot_tso h fcnt_unprot]; exact call_live (calls_tso h) c hp

/-- sys_dup's and sys_fcntl's file likewise. -/
theorem call_holds_hf_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsHf (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "hf" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "hf" ≠ 0 ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "hf") := by
  rw [← unprot_tso h fcnt_unprot]; exact call_holds_hf (calls_tso h) c hp

/-- sys_pipe2's two files likewise. -/
theorem call_holds_ab_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsAB (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "fa" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "fb" ∈ heldF (mc.abs (T.cpu c)) ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "fa") ∧ 1 ≤ T.g "fcnt" ((T.cpu c).l "fb") := by
  rw [← unprot_tso h fcnt_unprot, ← unprot_tso h fcnt_unprot]
  exact call_holds_ab (calls_tso h) c hp

/-- fd_commit's and fd_unreserve's stores are to a slot marked in the
view and reserved by this CPU alone. -/
theorem resv_own_at_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : mc.φ (T.cpu c).pc ∈ markStores) :
    (T.cpu c).l "fd" < 1024 ∧
    T.view.g "prsv" (T.view.g "stor" ((T.cpu c).l "fdt") * 1024 + (T.cpu c).l "fd") = 1 ∧
    ∃ a : Sys n, CJ mc T.view a ∧
      1 ≤ (heldR (a.cpu c)).count ((T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd") ∧
      ∀ c', c' ≠ c → (T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd" ∉ heldR (a.cpu c') :=
  resv_own_at (calls_tso h) c hp

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdgC.calls_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls_tso
/-- info: 'Files.CallsFdgC.open_file_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_tso
/-- info: 'Files.CallsFdgC.call_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live_tso
/-- info: 'Files.CallsFdgC.resv_own_at_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at_tso
/-- info: 'Files.CallsFdgC.access_out_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms access_out_tso

end Files.CallsFdgC
