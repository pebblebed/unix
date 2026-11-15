-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fd_inv
import files.fd_tso

/-!
# files/calls_fd_tso.lean

The descriptor calls joined to the table's program, with the lock's
real bodies, under x86-TSO (PLAN.md, grain c18; model/DRF.lean's
footprint form): files/fd_tso.lean's argument, made of `progR`
(files/calls_fd_inv_tab.lean) with its windows read through the
composed map `mc` (files/calls_fd_inv.lean), so that what
files/calls_fd_inv.lean proves under SC holds of every state the
program reaches under TSO, up to the store buffers.

## The argument

It is fd_tso.lean's, word for word, with `mc` for fd_inv.lean's
`rmap` and `joined_inv` for its `refines`. The words stored plainly
are fd.lean's (a table's slots, flags and marks, a new table's count),
since the calls' own instructions store nothing: their primitives'
bodies are loads, choices and ghosts, and the lock's real bodies
write their own words by read-modify-writes. The footprint of a CPU
(`Pend`) is fd_tso.lean's, by the abstract place the composed map
gives it (`own`): in a section of a table's lock, the copy's scan or
the teardown's, that table's slots, flags and marks; after the
allocator's store, the count of a table of which it holds the only
share (`Sole`). The check of the text (`insCheck`) is fd_tso.lean's
with `mc` for the pc map: every plain store is to one of those four
words; no context is switched; each window is left only by a draining
instruction and the local naming its table is not assigned inside it
(`chkWin`); a slot, flag or mark is named by one of fd.lean's six
pairs of locals at that pair's places (`chkSlot`); a count is
accessed only at fd.lean's places for it (`chkRefs`). The windows are
fd.lean's own sections: the seventeen in the arms are fd.lean's at
mapped places, so they need nothing of the call layer. It was run by
evaluation before anything was stated of it, and held at every one of
the 4107 instructions as first written. The facts the footprint's
apartness needs (`Inv.excl`, `Inv.tcount`, `Inv.refs_ge2`, the
per-CPU clauses) are fd.lean's, read across `joined_inv`.

## What is proved

For every TSO-reachable state `T` of `progR`, any number of CPUs:

* `calls_tso`: `T.view`, every store buffer drained, is reachable
  under SC, so every theorem of files/calls_fd_inv.lean holds of it;
* `slot_pending_tso`, `count_pending_tso`, `unprot_tso`: what may be
  pending, and that every other word is in memory as the view has it;
* `open_file_count_tso`, `freed_unnamed_tso`: the file count in
  memory is the slots naming it, pending stores applied, plus the
  references held, a CPU inside a call among the holders;
* `call_live_tso`, `call_holds_hf_tso`, `call_holds_ab_tso`: a call's
  file's count in memory is at least one while the call holds it;
* `resv_own_at_tso`: fd_commit's and fd_unreserve's stores in
  sys_pipe2's three are to a slot reserved by this CPU alone, of the
  view (a mark is stored plainly, and memory has it once the storing
  CPU's buffer drains, which its release does before another CPU can
  take the lock).

What it rests on beyond files/calls_fd_inv.lean: fd_tso.lean's (the
allocator's free drains, one thread per CPU, no preemption inside a
window, the C compiler, as in model/DRF.lean).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.CallsFdC
open Model
open Files.Fd (inL inN inF slotRef slotRef_eval sSrc sNt sFi sFd sOld sNew chkStore chkCtx
  isStoreOne_eq isStore_ne ownA ownA_stake held_new protW heldT heldF heldR stake tearing refsOf
  count_tab count_pos_of_mem ptDropped allocWin LocOK Inv SB)
open Files.CallsFd (m inCall roundAt markStores holdsHf holdsAB)

variable {n : Nat}

/-! ## Reading fd.lean's program through the composed map -/

theorem heldT_mproj (c : Cpu) : heldT (m.proj c) = heldT c := rfl
theorem heldF_mproj (c : Cpu) : heldF (m.proj c) = heldF c := rfl
theorem stake_mproj (c : Cpu) (t : Nat) : stake (m.proj c) t ↔ stake c t := Iff.rfl

theorem local_abs {s a : Sys n} (hc : ∀ c, mc.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n)
    (x : String) (hx : m.keepL x = true) : (s.cpu c).l x = (a.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, mc, hx] using this

/-- The share count, with the lock's real bodies: a table's count is
the shares held, and the one in the test's box. -/
theorem table_count {s : Sys n} (h : Reach progR (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) +
      cpuSum s.cpu (fun c => (heldT (mc.abs c)).count t) := by
  obtain ⟨a, hi, hw, hc⟩ := joined_inv h
  rw [hw "refs" t rfl, hw "box" 0 rfl, hi.tcount t ht]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldT_mproj])).symm

/-! ## The per-instruction check -/

/-- A window is left only by a draining instruction, and the local
that names its table is not assigned inside it. -/
def chkWin (W : Nat → Bool) (y : String) (pc : Nat) (ins : Instr) : Bool :=
  !W (mc.φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => W (mc.φ p)) && ins.def? != some y)

/-- An access to a slot or a flag names it by one of six pairs of
locals, at that pair's pcs. -/
def chkSlot (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "slot" || r.name == "cloex" || r.name == "resv") ||
      ((r == slotRef r.name "src" "i" && sSrc (mc.φ pc)) ||
       (r == slotRef r.name "nt" "i" && sNt (mc.φ pc)) ||
       (r == slotRef r.name "fdt" "i" && sFi (mc.φ pc)) ||
       (r == slotRef r.name "fdt" "fd" && sFd (mc.φ pc)) ||
       (r == slotRef r.name "fdt" "oldfd" && sOld (mc.φ pc)) ||
       (r == slotRef r.name "fdt" "newfd" && sNew (mc.φ pc)))

/-- An access to a count is the allocator's store of 1 to `nt`'s, or
is to `fdt`'s at the get or in the put's decrement, and is no store. -/
def chkRefs (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "refs") ||
      ((r == refsOf (.var "nt") && (mc.φ pc == 10 || mc.φ pc == 24) &&
          mc.φ (pc + 1) == mc.φ pc + 1 && Fd.Instr.isStoreOne ins) ||
       (r == refsOf (.var "fdt") &&
          (mc.φ pc == 63 || mc.φ pc == 421 || mc.φ pc == 422 || mc.φ pc == 425) &&
          !Fd.Instr.isStore ins))

def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkStore ins && chkCtx ins && chkWin inL "l" pc ins && chkWin inN "nt" pc ins &&
  chkWin inF "fdt" pc ins && chkSlot pc ins && chkRefs pc ins

/-- The composed map with both pc maps read from their tries
(files/calls_fd_tab.lean's `m_eq`, files/calls_fd_inv_tab.lean's
`rc_eq`): the same map, for the kernel's evaluation only. -/
def mcF : RMap :=
  { keepW := CallsFd.mF.keepW, keepL := CallsFd.mF.keepL, φ := fun p => CallsFd.mF.φ (rcF.φ p) }

theorem mc_eq : mc = mcF := by
  unfold mc mcF
  rw [CallsFd.m_eq, rc_eq]

/-- A chunk: down its segment, the composed map read from the tries. -/
macro "tso_chunk" : tactic =>
  `(tactic| (show segAll (fun pc ins => insCheck pc ins) _ _ = true
             simp only [insCheck, chkWin, chkSlot, chkRefs, mc_eq]
             decide +kernel))

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation down its segment of the listing (files/calls_fd_inv_tab.lean,
`segAll`). Each read the composed map by a walk of up to 1477 steps
down files/calls_fd_tab.lean's `phiT` at every lookup: 0.7 s for the
first chunk, 6 s for the last ones (PLAN.md, X14). -/

set_option maxRecDepth 100000 in
theorem chk0 : segAll insCheck ((progRL.drop 0).take 100) 0 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk1 : segAll insCheck ((progRL.drop 100).take 100) 100 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk2 : segAll insCheck ((progRL.drop 200).take 100) 200 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk3 : segAll insCheck ((progRL.drop 300).take 100) 300 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk4 : segAll insCheck ((progRL.drop 400).take 100) 400 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk5 : segAll insCheck ((progRL.drop 500).take 100) 500 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk6 : segAll insCheck ((progRL.drop 600).take 100) 600 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk7 : segAll insCheck ((progRL.drop 700).take 100) 700 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk8 : segAll insCheck ((progRL.drop 800).take 100) 800 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk9 : segAll insCheck ((progRL.drop 900).take 100) 900 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk10 : segAll insCheck ((progRL.drop 1000).take 100) 1000 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk11 : segAll insCheck ((progRL.drop 1100).take 100) 1100 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk12 : segAll insCheck ((progRL.drop 1200).take 100) 1200 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk13 : segAll insCheck ((progRL.drop 1300).take 100) 1300 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk14 : segAll insCheck ((progRL.drop 1400).take 100) 1400 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk15 : segAll insCheck ((progRL.drop 1500).take 100) 1500 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk16 : segAll insCheck ((progRL.drop 1600).take 100) 1600 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk17 : segAll insCheck ((progRL.drop 1700).take 100) 1700 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk18 : segAll insCheck ((progRL.drop 1800).take 100) 1800 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk19 : segAll insCheck ((progRL.drop 1900).take 100) 1900 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk20 : segAll insCheck ((progRL.drop 2000).take 100) 2000 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk21 : segAll insCheck ((progRL.drop 2100).take 100) 2100 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk22 : segAll insCheck ((progRL.drop 2200).take 100) 2200 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk23 : segAll insCheck ((progRL.drop 2300).take 100) 2300 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk24 : segAll insCheck ((progRL.drop 2400).take 100) 2400 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk25 : segAll insCheck ((progRL.drop 2500).take 100) 2500 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk26 : segAll insCheck ((progRL.drop 2600).take 100) 2600 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk27 : segAll insCheck ((progRL.drop 2700).take 100) 2700 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk28 : segAll insCheck ((progRL.drop 2800).take 100) 2800 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk29 : segAll insCheck ((progRL.drop 2900).take 100) 2900 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk30 : segAll insCheck ((progRL.drop 3000).take 100) 3000 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk31 : segAll insCheck ((progRL.drop 3100).take 100) 3100 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk32 : segAll insCheck ((progRL.drop 3200).take 100) 3200 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk33 : segAll insCheck ((progRL.drop 3300).take 100) 3300 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk34 : segAll insCheck ((progRL.drop 3400).take 100) 3400 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk35 : segAll insCheck ((progRL.drop 3500).take 100) 3500 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk36 : segAll insCheck ((progRL.drop 3600).take 100) 3600 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk37 : segAll insCheck ((progRL.drop 3700).take 100) 3700 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk38 : segAll insCheck ((progRL.drop 3800).take 100) 3800 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk39 : segAll insCheck ((progRL.drop 3900).take 100) 3900 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk40 : segAll insCheck ((progRL.drop 4000).take 100) 4000 = true := by
  tso_chunk
set_option maxRecDepth 100000 in
theorem chk41 : segAll insCheck ((progRL.drop 4100).take 7) 4100 = true := by
  tso_chunk

set_option maxRecDepth 100000 in
theorem key (pc : Nat) (ins : Instr) (hins : progR[pc]? = some ins) : insCheck pc ins = true := by
  rw [progR_eq] at hins
  have hp : pc < 4107 := by
    have := (List.getElem?_eq_some_iff.1 hins).1
    rw [progRL_length] at this
    exact this
  by_cases h0 : pc < 100
  · exact segAll_at chk0 (by omega) (by omega) hins
  by_cases h1 : pc < 200
  · exact segAll_at chk1 (by omega) (by omega) hins
  by_cases h2 : pc < 300
  · exact segAll_at chk2 (by omega) (by omega) hins
  by_cases h3 : pc < 400
  · exact segAll_at chk3 (by omega) (by omega) hins
  by_cases h4 : pc < 500
  · exact segAll_at chk4 (by omega) (by omega) hins
  by_cases h5 : pc < 600
  · exact segAll_at chk5 (by omega) (by omega) hins
  by_cases h6 : pc < 700
  · exact segAll_at chk6 (by omega) (by omega) hins
  by_cases h7 : pc < 800
  · exact segAll_at chk7 (by omega) (by omega) hins
  by_cases h8 : pc < 900
  · exact segAll_at chk8 (by omega) (by omega) hins
  by_cases h9 : pc < 1000
  · exact segAll_at chk9 (by omega) (by omega) hins
  by_cases h10 : pc < 1100
  · exact segAll_at chk10 (by omega) (by omega) hins
  by_cases h11 : pc < 1200
  · exact segAll_at chk11 (by omega) (by omega) hins
  by_cases h12 : pc < 1300
  · exact segAll_at chk12 (by omega) (by omega) hins
  by_cases h13 : pc < 1400
  · exact segAll_at chk13 (by omega) (by omega) hins
  by_cases h14 : pc < 1500
  · exact segAll_at chk14 (by omega) (by omega) hins
  by_cases h15 : pc < 1600
  · exact segAll_at chk15 (by omega) (by omega) hins
  by_cases h16 : pc < 1700
  · exact segAll_at chk16 (by omega) (by omega) hins
  by_cases h17 : pc < 1800
  · exact segAll_at chk17 (by omega) (by omega) hins
  by_cases h18 : pc < 1900
  · exact segAll_at chk18 (by omega) (by omega) hins
  by_cases h19 : pc < 2000
  · exact segAll_at chk19 (by omega) (by omega) hins
  by_cases h20 : pc < 2100
  · exact segAll_at chk20 (by omega) (by omega) hins
  by_cases h21 : pc < 2200
  · exact segAll_at chk21 (by omega) (by omega) hins
  by_cases h22 : pc < 2300
  · exact segAll_at chk22 (by omega) (by omega) hins
  by_cases h23 : pc < 2400
  · exact segAll_at chk23 (by omega) (by omega) hins
  by_cases h24 : pc < 2500
  · exact segAll_at chk24 (by omega) (by omega) hins
  by_cases h25 : pc < 2600
  · exact segAll_at chk25 (by omega) (by omega) hins
  by_cases h26 : pc < 2700
  · exact segAll_at chk26 (by omega) (by omega) hins
  by_cases h27 : pc < 2800
  · exact segAll_at chk27 (by omega) (by omega) hins
  by_cases h28 : pc < 2900
  · exact segAll_at chk28 (by omega) (by omega) hins
  by_cases h29 : pc < 3000
  · exact segAll_at chk29 (by omega) (by omega) hins
  by_cases h30 : pc < 3100
  · exact segAll_at chk30 (by omega) (by omega) hins
  by_cases h31 : pc < 3200
  · exact segAll_at chk31 (by omega) (by omega) hins
  by_cases h32 : pc < 3300
  · exact segAll_at chk32 (by omega) (by omega) hins
  by_cases h33 : pc < 3400
  · exact segAll_at chk33 (by omega) (by omega) hins
  by_cases h34 : pc < 3500
  · exact segAll_at chk34 (by omega) (by omega) hins
  by_cases h35 : pc < 3600
  · exact segAll_at chk35 (by omega) (by omega) hins
  by_cases h36 : pc < 3700
  · exact segAll_at chk36 (by omega) (by omega) hins
  by_cases h37 : pc < 3800
  · exact segAll_at chk37 (by omega) (by omega) hins
  by_cases h38 : pc < 3900
  · exact segAll_at chk38 (by omega) (by omega) hins
  by_cases h39 : pc < 4000
  · exact segAll_at chk39 (by omega) (by omega) hins
  by_cases h40 : pc < 4100
  · exact segAll_at chk40 (by omega) (by omega) hins
  exact segAll_at chk41 (by omega) (by omega) hins

theorem key' {pc : Nat} {ins : Instr} (hins : progR[pc]? = some ins) :
    chkStore ins = true ∧ chkCtx ins = true ∧ chkWin inL "l" pc ins = true ∧
    chkWin inN "nt" pc ins = true ∧ chkWin inF "fdt" pc ins = true ∧ chkSlot pc ins = true ∧
    chkRefs pc ins = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## What the check says -/

theorem store_name {pc : Nat} {r : Ref} {e : Expr} (hins : progR[pc]? = some (Instr.store r e)) :
    r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv" ∨ r.name = "refs" := by
  have h := (key' hins).1
  simpa [chkStore, or_assoc] using h

theorem no_ctx {pc : Nat} {ins : Instr} (hins : progR[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have h := (key' hins).2.1
  constructor
  · intro a b he; subst he; simp [chkCtx] at h
  · intro t p he; subst he; simp [chkCtx] at h

theorem win_keep {W : Nat → Bool} {y : String} {pc : Nat} {ins : Instr}
    (h : chkWin W y pc ins = true) (hin : W (mc.φ pc) = true) (hd : ins.drains = false) :
    (∀ p ∈ ins.nextPcs pc, W (mc.φ p) = true) ∧ ins.def? ≠ some y := by
  simp only [chkWin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · rw [hin] at h; exact absurd h (by decide)
  · rw [hd] at h; exact absurd h (by decide)
  · exact ⟨fun p hp => List.all_eq_true.1 h.1 p hp, h.2⟩

/-- An access to a slot or a flag: the pair of locals and the pcs. -/
theorem slot_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progR[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv") :
    (r = slotRef r.name "src" "i" ∧ sSrc (mc.φ pc) = true) ∨
    (r = slotRef r.name "nt" "i" ∧ sNt (mc.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "i" ∧ sFi (mc.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "fd" ∧ sFd (mc.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "oldfd" ∧ sOld (mc.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "newfd" ∧ sNew (mc.φ pc) = true) := by
  have h := (key' hins).2.2.2.2.2.1
  have hb : (r.name == "slot" || r.name == "cloex" || r.name == "resv") = true := by
    rcases hn with h' | h' | h' <;> simp [h']
  simp only [chkSlot, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- An access to a count: the allocator's store, or the get's and the
put's on `fdt`. -/
theorem refs_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progR[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    (r = refsOf (.var "nt") ∧ (mc.φ pc = 10 ∨ mc.φ pc = 24) ∧ mc.φ (pc + 1) = mc.φ pc + 1 ∧
      ∃ r', ins = Instr.store r' (.lit 1)) ∨
    (r = refsOf (.var "fdt") ∧
      (mc.φ pc = 63 ∨ mc.φ pc = 421 ∨ mc.φ pc = 422 ∨ mc.φ pc = 425) ∧
      ∀ r' e, ins ≠ Instr.store r' e) := by
  have h := (key' hins).2.2.2.2.2.2
  have hb : (r.name == "refs") = true := by simp [hn]
  simp only [chkRefs, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2, h3, isStoreOne_eq h4⟩
  · refine Or.inr ⟨h1, ?_, isStore_ne h3⟩
    rcases h2 with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## The footprint -/

/-- The same of a concrete CPU, through the pc map. -/
def own (c : Cpu) (t : Nat) : Prop :=
  (inL (mc.φ c.pc) = true ∧ c.l "l" = t) ∨ (inN (mc.φ c.pc) = true ∧ c.l "nt" = t) ∨
  (inF (mc.φ c.pc) = true ∧ c.l "fdt" = t)

/-- The table `x` has one share, and CPU `j` holds one. -/
def Sole (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  1 ≤ x ∧ s.g "refs" x = 1 ∧ 1 ≤ (heldT (mc.abs (s.cpu j))).count x

/-- The words CPU `j`'s buffer may hold in state `s`: the slots and
flags of a table it owns, and the count of a table it alone shares. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  ((w = "slot" ∨ w = "cloex" ∨ w = "resv") ∧ ∃ t, own (s.cpu j) t ∧ t * 1024 ≤ x ∧ x < t * 1024 + 1024) ∨
  (w = "refs" ∧ Sole s j x)

/-! ## Facts of the concrete program, through the refinement -/

theorem abs_pc {s a : Sys n} (hc : ∀ c, mc.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n) :
    (a.cpu c).pc = mc.φ (s.cpu c).pc := by
  have := congrArg (fun q => q.pc) (hc c)
  simpa [RMap.abs, RMap.proj] using this.symm

theorem heldT_abs {s a : Sys n} (hc : ∀ c, mc.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n) :
    heldT (mc.abs (s.cpu c)) = heldT (a.cpu c) := by
  rw [hc c]; exact heldT_mproj _

theorem own_iff {s a : Sys n} (hc : ∀ c, mc.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n)
    (t : Nat) : own (s.cpu c) t ↔ ownA (a.cpu c) t := by
  unfold own ownA
  rw [abs_pc hc c, local_abs hc c "l" rfl, local_abs hc c "nt" rfl,
    local_abs hc c "fdt" rfl]

/-- No two CPUs own one table: `Inv.excl`, through the refinement. -/
theorem own_excl {s : Sys n} (hr : Reach progR (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : own (s.cpu i) t) (hj : own (s.cpu j) t) : False := by
  obtain ⟨a, hI, -, hc⟩ := joined_inv hr
  exact hI.excl i j t hij (ownA_stake (hI.loc i) ((own_iff hc i t).1 hi))
    (ownA_stake (hI.loc j) ((own_iff hc j t).1 hj))

/-- An access to a slot or a flag is to a table its CPU owns, at an
index below FD_MAX. -/
theorem acc_slot {s : Sys n} (hr : Reach progR (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progR[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv") :
    ∃ t i, own (s.cpu k) t ∧ i < 1024 ∧ r.eval (s.cpu k) = t * 1024 + i := by
  obtain ⟨a, hI, -, hc⟩ := joined_inv hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  have fin : ∀ T I, r = slotRef r.name T I → m.keepL T = true → m.keepL I = true →
      ownA (a.cpu k) ((a.cpu k).l T) → (a.cpu k).l I < 1024 →
      ∃ t i, own (s.cpu k) t ∧ i < 1024 ∧ r.eval (s.cpu k) = t * 1024 + i := by
    intro T I hr' hT hI' ho hb
    refine ⟨(s.cpu k).l T, (s.cpu k).l I, ?_, ?_, ?_⟩
    · rw [own_iff hc, local_abs hc k T hT]; exact ho
    · rw [local_abs hc k I hI']; exact hb
    · rw [hr']; exact slotRef_eval _ _ _ _
  rcases slot_site hins hrf hn with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · rw [← hpc] at hp; simp only [sSrc, decide_eq_true_eq] at hp
    refine fin "src" "i" e rfl rfl (Or.inl ⟨?_, hl.lSrc (by omega)⟩) (hl.iCp2 (by omega))
    simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sNt, decide_eq_true_eq] at hp
    refine fin "nt" "i" e rfl rfl (Or.inr (Or.inl ⟨?_, rfl⟩)) (hl.iCp2 (by omega))
    simp only [inN, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sFi, decide_eq_true_eq] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lIn (by omega)⟩) (hl.iIn2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lCe (by omega)⟩) (hl.iCe2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inr (Or.inr ⟨?_, rfl⟩)) (hl.iTd2 (by omega))
      simp only [inF, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR2 (by omega)⟩) (hl.iR2b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lIn (by omega)⟩) (hl.iIn2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sFd, decide_eq_true_eq] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lLu (by omega)⟩) (hl.fdLu (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCl (by omega)⟩) (hl.fdCl (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lGc (by omega)⟩) (hl.fdGc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lSc (by omega)⟩) (hl.fdSc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lLu (by omega)⟩)
        (hl.fdLu (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lGc (by omega)⟩)
        (hl.fdGc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lSc (by omega)⟩)
        (hl.fdSc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRb (by omega); have := hl.rbB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRb (by omega); have := hl.rbB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sOld, decide_eq_true_eq] at hp
    refine fin "fdt" "oldfd" e rfl rfl (Or.inl ⟨?_, hl.lDp (by omega)⟩) (hl.fdDp (by omega)).1
    simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sNew, decide_eq_true_eq] at hp
    refine fin "fdt" "newfd" e rfl rfl (Or.inl ⟨?_, hl.lDp (by omega)⟩) (hl.fdDp (by omega)).2
    simp only [inL, decide_eq_true_eq]; omega

/-- A window's owner still owns its table after an instruction that
does not drain. -/
theorem own_keep {s : Sys n} (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progR[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t : Nat}
    (h : own (s.cpu k) t) : own ((step progR s k v).cpu k) t := by
  have hs := (no_ctx hins).1
  have hpc := step_pc_mem (prog := progR) s k v hins hs
  obtain ⟨-, -, hL, hN, hF, -, -⟩ := key' hins
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · obtain ⟨h1, h2⟩ := win_keep hL hp hd
    exact Or.inl ⟨h1 _ hpc, by rw [step_keeps_local progR s k v hins hs h2]; exact e⟩
  · obtain ⟨h1, h2⟩ := win_keep hN hp hd
    exact Or.inr (Or.inl ⟨h1 _ hpc, by rw [step_keeps_local progR s k v hins hs h2]; exact e⟩)
  · obtain ⟨h1, h2⟩ := win_keep hF hp hd
    exact Or.inr (Or.inr ⟨h1 _ hpc, by rw [step_keeps_local progR s k v hins hs h2]; exact e⟩)

/-- An access to a table's count is the allocator's store to a table
whose count is zero, or is by a CPU that holds a share of the table. -/
theorem refs_acc {s : Sys n} (hr : Reach progR (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progR[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    s.g "refs" (r.eval (s.cpu k)) = 0 ∨
    1 ≤ (heldT (mc.abs (s.cpu k))).count (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := joined_inv hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins hrf hn with ⟨e, hp, -, -⟩ | ⟨e, hp, -⟩
  · left
    have ev : r.eval (s.cpu k) = (a.cpu k).l "nt" := by
      rw [e]; exact local_abs hc k "nt" rfl
    rw [ev, hw "refs" _ rfl]
    rw [← hpc] at hp
    exact ((hI.glob k).alT (by unfold allocWin; omega)).2.1
  · right
    have ev : r.eval (s.cpu k) = (a.cpu k).l "fdt" := by
      rw [e]; exact local_abs hc k "fdt" rfl
    rw [ev, heldT_abs hc k]
    rw [← hpc] at hp
    rcases hp with hp | hp
    · rw [hl.fdtSh hp]; exact count_tab (by omega)
    · rw [hl.fdtPt (by omega)]
      apply count_pos_of_mem
      have hnd : ¬ ptDropped (a.cpu k) := by unfold ptDropped; omega
      simp [heldT, hnd]

/-- Two CPUs cannot each hold a share of a table whose count is one. -/
theorem two_holders {s : Sys n} (hr : Reach progR (init n) s) {i j : Fin n} (hij : i ≠ j) {x : Nat}
    (h1 : 1 ≤ x) (hrefs : s.g "refs" x = 1) (hi : 1 ≤ (heldT (mc.abs (s.cpu i))).count x)
    (hj : 1 ≤ (heldT (mc.abs (s.cpu j))).count x) : False := by
  obtain ⟨a, hI, hw, hc⟩ := joined_inv hr
  rw [heldT_abs hc] at hi hj
  have := hI.refs_ge2 h1 hij
  rw [← hw "refs" x rfl, hrefs] at this
  omega

/-- After the allocator's count store the table is its maker's alone. -/
theorem sole_stored {s : Sys n} (hr : Reach progR (init n) s) (k : Fin n) (v : Nat) {r : Ref}
    {e : Expr} (hins : progR[(s.cpu k).pc]? = some (Instr.store r e)) (hn : r.name = "refs") :
    Sole (step progR s k v) k (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := joined_inv hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins rfl hn with ⟨er, hp, hnext, r', hst⟩ | ⟨-, -, hns⟩
  · have ee : e = .lit 1 := by injection hst
    have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [ev, local_abs hc k "nt" rfl]
      have := hl.ntNZ (by rw [hpc]; omega)
      omega
    · rw [step_store s k v hins, ee]
      simp [Store.set_def, hn, Expr.eval]
    · rw [step_store s k v hins, ev]
      simp only [upd_same]
      apply count_pos_of_mem
      exact held_new (c := mc.abs { s.cpu k with pc := (s.cpu k).pc + 1 })
        (by show mc.φ ((s.cpu k).pc + 1) = 11 ∨ mc.φ ((s.cpu k).pc + 1) = 25; omega)
  · exact absurd rfl (hns r e)

/-- The sole holder stays the sole holder across its own instructions
that do not drain: its count is the table's whole count, which only a
read-modify-write moves. -/
theorem sole_own {s : Sys n} (hr : Reach progR (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progR[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat}
    (h : Sole s k x) : Sole (step progR s k v) k x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  have hr' : Reach progR (init n) (step progR s k v) := Reach.next k v hr
  obtain ⟨a, hI, hw, hc⟩ := joined_inv hr
  obtain ⟨a', hI', hw', hc'⟩ := joined_inv hr'
  have hrefs' : (step progR s k v).g "refs" x = 1 := by
    by_cases hx : ∃ r e, ins = Instr.store r e ∧ r.name = "refs" ∧ r.eval (s.cpu k) = x
    · obtain ⟨r, e, rfl, hn, ev⟩ := hx
      rcases refs_site hins rfl hn with ⟨-, -, -, r', hst⟩ | ⟨-, -, hns⟩
      · have ee : e = .lit 1 := by injection hst
        rw [step_store s k v hins, ee]
        simp [Store.set_def, hn, ev, Expr.eval]
      · exact absurd rfl (hns r e)
    · rw [step_g_frame progR s k v hins (fun r hwr hh => hx ?_), hrefs]
      obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
      exact ⟨r, e, rfl, hh.1.symm, hh.2.symm⟩
  have hbox' : (step progR s k v).g "box" 0 = s.g "box" 0 := by
    apply step_g_frame progR s k v hins
    intro r hwr hh
    obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
    rcases store_name hins with h | h | h | h <;> rw [h] at hh <;> exact absurd hh.1 (by decide)
  refine ⟨h1, hrefs', ?_⟩
  rw [heldT_abs hc k] at hcnt
  rw [heldT_abs hc' k]
  have e := hI.tcount x h1
  have e' := hI'.tcount x h1
  rw [← hw "refs" x rfl, hrefs] at e
  rw [← hw' "refs" x rfl, hrefs', ← hw' "box" 0 rfl, hbox', hw "box" 0 rfl] at e'
  have hge := cpuSum_ge a.cpu (fun c => (heldT c).count x) k
  have hbox : a.g "box" 0 ≠ x := by
    intro hb; simp only [hb, ite_true] at e; omega
  simp only [hbox, ite_false] at e e'
  apply Classical.byContradiction
  intro hz
  have hall : ∀ c, (heldT (a'.cpu c)).count x = 0 := by
    intro c
    by_cases hck : c = k
    · rw [hck]; omega
    · have hsame : heldT (a'.cpu c) = heldT (a.cpu c) := by
        rw [← heldT_abs hc' c, ← heldT_abs hc c, step_cpu_ne s k c v hck]
      rw [hsame]
      have := cpuSum_ge2 a.cpu (fun c => (heldT c).count x) hck
      omega
  have := cpuSum_eq_zero (cpu := a'.cpu) (h := fun c => (heldT c).count x) hall
  omega

/-- No other CPU's step moves a sole holder's count: one that wrote
it would hold a share too. -/
theorem sole_other {s : Sys n} (hr : Reach progR (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {x : Nat} (h : Sole s j x) : Sole (step progR s k v) j x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  refine ⟨h1, ?_, by rw [step_cpu_ne s k j v hjk]; exact hcnt⟩
  rcases hins : progR[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact hrefs
  · rw [step_g_frame progR s k v hins (fun r hwr hh => ?_), hrefs]
    rcases refs_acc hr k hins (Instr.wref_ref hwr) hh.1.symm with h0 | hc1
    · rw [← hh.2, hrefs] at h0; omega
    · rw [← hh.2] at hc1
      exact two_holders hr hjk h1 hrefs hcnt hc1

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint : Footprint (n := n) progR protW Pend where
  plain := fun _ _ _ h => store_name h
  pendProt := fun _ _ _ _ h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · exact Or.inl ⟨hw, t, own_keep k v hins hdr ho, h1, h2⟩
    · exact Or.inr ⟨hw, sole_own hr k v hins hdr hsole⟩
  keepOther := fun s hr k j v hjk w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · refine Or.inl ⟨hw, t, ?_, h1, h2⟩
      rw [step_cpu_ne s k j v hjk]; exact ho
    · exact Or.inr ⟨hw, sole_other hr hjk v hsole⟩
  stored := fun s hr k v r e hins => by
    rcases store_name hins with hn | hn | hn | hn
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inl hn)
      exact Or.inl ⟨Or.inl hn, t, own_keep k v hins rfl ho, by omega, by omega⟩
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inr (Or.inl hn))
      exact Or.inl ⟨Or.inr (Or.inl hn), t, own_keep k v hins rfl ho, by omega, by omega⟩
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inr (Or.inr hn))
      exact Or.inl ⟨Or.inr (Or.inr hn), t, own_keep k v hins rfl ho, by omega, by omega⟩
    · exact Or.inr ⟨hn, sole_stored hr k v hins hn⟩
  apartPend := fun s hr i j hij w x hi hj => by
    rcases hi with ⟨hwi, t, hoi, a1, a2⟩ | ⟨hwi, hsi⟩ <;>
      rcases hj with ⟨hwj, t', hoj, b1, b2⟩ | ⟨hwj, hsj⟩
    · have : t = t' := by omega
      subst this; exact own_excl hr hij hoi hoj
    · subst hwj; rcases hwi with h | h | h <;> exact absurd h (by decide)
    · subst hwi; rcases hwj with h | h | h <;> exact absurd h (by decide)
    · exact two_holders hr hij hsi.1 hsi.2.1 hsi.2.2 hsj.2.2
  apartAcc := fun s hr i j hij ins r hins hrf _ hp => by
    rcases hp with ⟨hw, t', hoj, b1, b2⟩ | ⟨hw, hsj⟩
    · obtain ⟨t, idx, hoi, hidx, ev⟩ := acc_slot hr i hins hrf hw
      rw [ev] at b1 b2
      have : t = t' := by omega
      subst this; exact own_excl hr hij hoi hoj
    · rcases refs_acc hr i hins hrf hw with h0 | h1
      · rw [hsj.2.1] at h0; omega
      · exact two_holders hr hij hsj.1 hsj.2.1 h1 hsj.2.2

/-! ## The theorems -/

/-- Every state the joined program with the lock's real bodies reaches
under TSO has, with its store buffers drained, a state it reaches
under SC. -/
theorem calls_tso {T : SysT n} (h : ReachT progR (initT n) T) : Reach progR (init n) T.view :=
  (drf_tso_foot footprint h).1

/-- A store pending to a slot, a flag or a mark is to a table its CPU
has a stake in. -/
theorem slot_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "slot" ∨ e.1 = "cloex" ∨ e.1 = "resv") :
    ∃ t, stake (mc.abs (T.cpu j)) t ∧ t * 1024 ≤ e.2.1 ∧ e.2.1 < t * 1024 + 1024 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  obtain ⟨a, hI, -, hc⟩ := joined_inv hr
  rcases hb j e he with ⟨-, t, ho, h1, h2⟩ | ⟨hw, -⟩
  · refine ⟨t, ?_, h1, h2⟩
    have hc' : mc.abs (T.cpu j) = m.proj (a.cpu j) := hc j
    rw [hc', stake_mproj]
    exact ownA_stake (hI.loc j) ((own_iff hc j t).1 ho)
  · rcases hn with h' | h' | h' <;> rw [hw] at h' <;> exact absurd h' (by decide)

/-- A store pending to a table's count is to a table whose only share
is its CPU's. -/
theorem count_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧ T.view.g "box" 0 ≠ e.2.1 ∧
    ∀ c, c ≠ j → (heldT (mc.abs (T.cpu c))).count e.2.1 = 0 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  rcases hb j e he with ⟨hw, -⟩ | ⟨-, h1, hrefs, hcnt⟩
  · rcases hw with h' | h' | h' <;> rw [hn] at h' <;> exact absurd h' (by decide)
  · have e' := table_count hr e.2.1 h1
    rw [hrefs] at e'
    have hge := cpuSum_ge T.view.cpu (fun c => (heldT (mc.abs c)).count e.2.1) j
    have hj : 1 ≤ (heldT (mc.abs (T.view.cpu j))).count e.2.1 := hcnt
    refine ⟨hrefs, fun hbx => ?_, fun c hcj => ?_⟩
    · simp only [hbx, ite_true] at e'; omega
    · have := cpuSum_ge2 T.view.cpu (fun c => (heldT (mc.abs c)).count e.2.1) hcj
      have hc0 : (heldT (mc.abs (T.view.cpu c))).count e.2.1 = 0 := by omega
      exact hc0

/-- A word the program does not store plainly is in memory as the view
has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progR (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ footprint.pendProt _ _ _ _ (hb j e he))

theorem fcnt_unprot : ¬ protW "fcnt" := by unfold protW; decide

/-- The open-file count under TSO: the count in memory is the slots
naming the file, pending stores applied, plus the references held, a
CPU inside a call among the holders. -/
theorem open_file_count_tso {T : SysT n} (h : ReachT progR (initT n) T) (x : Nat) (hx : 1 ≤ x) :
    T.g "fcnt" x = countBelow T.view.g "slot" x SB +
      cpuSum T.cpu (fun c => (heldF (mc.abs c)).count x) := by
  rw [← unprot_tso h fcnt_unprot x]
  exact open_file_count (calls_tso h) x hx

/-- A file whose count in memory is zero is named by no slot, pending
stores applied, and held by no CPU, inside a call or out. -/
theorem freed_unnamed_tso {T : SysT n} (h : ReachT progR (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "fcnt" x = 0) :
    (∀ j, j < SB → T.view.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldF (mc.abs (T.cpu c)) :=
  freed_unnamed (calls_tso h) x hx (by rw [unprot_tso h fcnt_unprot x]; exact hz)

/-- Under TSO, the file a call holds has its count in memory at least
one from the test that found it to the put. -/
theorem call_live_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hlt : rc.φ (T.cpu c).pc < roundAt) (hp : mc.φ (T.cpu c).pc = 450) :
    1 ≤ T.g "fcnt" ((T.cpu c).l "f") := by
  rw [← unprot_tso h fcnt_unprot _]
  exact call_live (calls_tso h) c hlt hp

/-- Under TSO, inside sys_dup or sys_fcntl, the file held has its
count in memory at least one. -/
theorem call_holds_hf_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsHf (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "hf" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "hf" ≠ 0 ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "hf") := by
  rw [← unprot_tso h fcnt_unprot _]
  exact call_holds_hf (calls_tso h) c hp

/-- Under TSO, inside sys_pipe2 and its second half, both files held
have their counts in memory at least one. -/
theorem call_holds_ab_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsAB (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "fa" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "fb" ∈ heldF (mc.abs (T.cpu c)) ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "fa") ∧ 1 ≤ T.g "fcnt" ((T.cpu c).l "fb") := by
  rw [← unprot_tso h fcnt_unprot ((T.cpu c).l "fa"), ← unprot_tso h fcnt_unprot ((T.cpu c).l "fb")]
  exact call_holds_ab (calls_tso h) c hp

/-- Under TSO, of the view: at fd_commit's and fd_unreserve's stores in
sys_pipe2's three, the slot is held reserved by this CPU alone. -/
theorem resv_own_at_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : mc.φ (T.cpu c).pc ∈ markStores) :
    (T.cpu c).l "fd" < 1024 ∧
    T.view.g "resv" ((T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd") = 1 ∧
    1 ≤ (heldR (mc.abs (T.cpu c))).count ((T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd") ∧
    ∀ c', c' ≠ c → (T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd" ∉ heldR (mc.abs (T.cpu c')) :=
  resv_own_at (calls_tso h) c hp

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdC.calls_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls_tso
/-- info: 'Files.CallsFdC.open_file_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_tso
/-- info: 'Files.CallsFdC.call_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live_tso
/-- info: 'Files.CallsFdC.resv_own_at_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at_tso

end Files.CallsFdC
