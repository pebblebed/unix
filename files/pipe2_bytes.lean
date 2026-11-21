-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_ring_step

/-!
# files/pipe2_bytes.lean

The pipe's second program (files/pipe2.lean): the third layer of its
invariant of every reachable state, and what it says of the bytes, as
files/pipe_bytes.lean is the first program's (PLAN.md, p3, step 2b).

`RI_step`: one step keeps files/pipe2_ring.lean's `RI`, given the layers
under it; `RI_reach`: `RI` of every state reachable from `init`.
`hist[k * 3 + p]` is the proof's record of the `k`th byte ever written
to pipe `p`, `wtot` and `rtot` its counts of bytes written and read.
Whence:

* `ring_clean`: outside the windows a pipe's head and len are in range,
  `wtot = rtot + len`, the ring holds, in order from head, the
  history's bytes from `rtot`, and the records, at most PIPE_RECS from
  a slot in range, have lengths summing to len, each at most its fill,
  each fill at most PIPE_BUF;
* `write_bytes`: a writer about to leave its section has put the `k`
  bytes of its buffer from `done` into the history from where `wtot`
  stood, and `wtot` is `k` more;
* `peek_bytes`: a peek that answers `r` bytes has put in the chunk the
  `r` bytes of the history from `rtot + off`, the piece's;
  `peek_takes_nothing`: no instruction of the peek writes a pipe's word;
* `commit_bytes`: at a commit's store of `rtot`, the `m` bytes it takes
  from `rtot` are the bytes the caller copied out since its last
  commit, in order;
* `efault_keeps`: a read whose copy out faulted has committed nothing of
  its open piece: the bytes it copied out since its last commit are
  still the pipe's next, held;
* `read_bytes`: a socket's pipe_read out of its loop has in
  its buffer the `got` bytes of the history ending at `rtot`;
* `hist_stable`: no step changes an entry of the history below `wtot`,
  and `wtot` does not go down. So the bytes read are the bytes written,
  in order, each once;
* `write_atomic`: a write of at most PIPE_BUF bytes goes in in one
  section, whole.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`), under sequential consistency.
-/

set_option warningAsError true
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

set_option maxRecDepth 4000 in
/-- **One step keeps the ring's invariant.** -/
theorem RI_step (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat) :
    RI (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet3_table hins
  simp only [Bool.or_eq_true, (hI.cpu k).alive, Bool.false_eq_true, or_false] at hq
  rcases hq with hq | hq
  · simp only [special3, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact RI.s10 hI hJ hD h k v e
    · exact RI.s11 hI hJ hD h k v e
    · exact RI.s12 hI hJ hD h k v e
    · exact RI.s13 hI hJ hD h k v e
    · exact RI.s14 hI hJ hD h k v e
    · exact RI.s15 hI hJ hD h k v e
    · exact RI.s53 hI hJ hD h k v e
    · exact RI.s54 hI hJ hD h k v e
    · exact RI.s55 hI hJ hD h k v e
    · exact RI.s56 hI hJ hD h k v e
    · exact RI.s58 hI hJ hD h k v e
    · exact RI.s59 hI hJ hD h k v e
    · exact RI.s70 hI hJ hD h k v e
    · exact RI.s71 hI hJ hD h k v e
    · exact RI.s73 hI hJ hD h k v e
    · exact RI.s74 hI hJ hD h k v e
    · exact RI.s75 hI hJ hD h k v e
    · exact RI.s76 hI hJ hD h k v e
    · exact RI.s78 hI hJ hD h k v e
    · exact RI.s79 hI hJ hD h k v e
    · exact RI.s80 hI hJ hD h k v e
    · exact RI.s81 hI hJ hD h k v e
    · exact RI.s82 hI hJ hD h k v e
    · exact RI.s94 hI hJ hD h k v e
    · exact RI.s95 hI hJ hD h k v e
    · exact RI.s96 hI hJ hD h k v e
    · exact RI.s97 hI hJ hD h k v e
    · exact RI.s98 hI hJ hD h k v e
    · exact RI.s99 hI hJ hD h k v e
    · exact RI.s101 hI hJ hD h k v e
    · exact RI.s102 hI hJ hD h k v e
    · exact RI.s103 hI hJ hD h k v e
    · exact RI.s105 hI hJ hD h k v e
    · exact RI.s106 hI hJ hD h k v e
    · exact RI.s107 hI hJ hD h k v e
    · exact RI.s108 hI hJ hD h k v e
    · exact RI.s109 hI hJ hD h k v e
    · exact RI.s110 hI hJ hD h k v e
    · exact RI.s112 hI hJ hD h k v e
    · exact RI.s113 hI hJ hD h k v e
    · exact RI.s114 hI hJ hD h k v e
    · exact RI.s118 hI hJ hD h k v e
    · exact RI.s121 hI hJ hD h k v e
    · exact RI.s123 hI hJ hD h k v e
    · exact RI.s126 hI hJ hD h k v e
    · exact RI.s132 hI hJ hD h k v e
    · exact RI.s155 hI hJ hD h k v e
    · exact RI.s159 hI hJ hD h k v e
    · exact RI.s163 hI hJ hD h k v e
    · exact RI.s164 hI hJ hD h k v e
    · exact RI.s165 hI hJ hD h k v e
    · exact RI.s166 hI hJ hD h k v e
    · exact RI.s167 hI hJ hD h k v e
    · exact RI.s168 hI hJ hD h k v e
    · exact RI.s170 hI hJ hD h k v e
    · exact RI.s173 hI hJ hD h k v e
    · exact RI.s174 hI hJ hD h k v e
    · exact RI.s175 hI hJ hD h k v e
    · exact RI.s185 hI hJ hD h k v e
    · exact RI.s186 hI hJ hD h k v e
    · exact RI.s187 hI hJ hD h k v e
    · exact RI.s188 hI hJ hD h k v e
    · exact RI.s189 hI hJ hD h k v e
    · exact RI.s190 hI hJ hD h k v e
    · exact RI.s191 hI hJ hD h k v e
    · exact RI.s192 hI hJ hD h k v e
    · exact RI.s193 hI hJ hD h k v e
    · exact RI.s194 hI hJ hD h k v e
    · exact RI.s195 hI hJ hD h k v e
    · exact RI.s196 hI hJ hD h k v e
    · exact RI.s197 hI hJ hD h k v e
    · exact RI.s202 hI hJ hD h k v e
    · exact RI.s217 hI hJ hD h k v e
    · exact RI.s220 hI hJ hD h k v e
    · exact RI.s222 hI hJ hD h k v e
    · exact RI.s225 hI hJ hD h k v e
    · exact RI.s226 hI hJ hD h k v e
    · exact RI.s227 hI hJ hD h k v e
    · exact RI.s260 hI hJ hD h k v e
    · exact RI.s276 hI hJ hD h k v e
    · exact RI.s277 hI hJ hD h k v e
    · exact RI.s278 hI hJ hD h k v e
    · exact RI.s279 hI hJ hD h k v e
    · exact RI.s280 hI hJ hD h k v e
    · exact RI.s281 hI hJ hD h k v e
    · exact RI.s327 hI hJ hD h k v e
    · exact RI.s328 hI hJ hD h k v e
    · exact RI.s350 hI hJ hD h k v e
    · exact RI.s351 hI hJ hD h k v e
    · exact RI.s352 hI hJ hD h k v e
    · exact RI.s353 hI hJ hD h k v e
    · exact RI.s354 hI hJ hD h k v e
    · exact RI.s356 hI hJ hD h k v e
    · exact RI.s357 hI hJ hD h k v e
    · exact RI.s358 hI hJ hD h k v e
    · exact RI.s359 hI hJ hD h k v e
    · exact RI.s360 hI hJ hD h k v e
    · exact RI.s361 hI hJ hD h k v e
    · exact RI.s362 hI hJ hD h k v e
    · exact RI.s363 hI hJ hD h k v e
    · exact RI.s366 hI hJ hD h k v e
    · exact RI.s411 hI hJ hD h k v e
    · exact RI.s412 hI hJ hD h k v e
    · exact RI.s413 hI hJ hD h k v e
    · exact RI.s414 hI hJ hD h k v e
    · exact RI.s415 hI hJ hD h k v e
    · exact RI.s416 hI hJ hD h k v e
    · exact RI.s417 hI hJ hD h k v e
    · exact RI.s418 hI hJ hD h k v e
    · exact RI.s419 hI hJ hD h k v e
    · exact RI.s420 hI hJ hD h k v e
    · exact RI.s421 hI hJ hD h k v e
    · exact RI.s422 hI hJ hD h k v e
    · exact RI.s424 hI hJ hD h k v e
    · exact RI.s425 hI hJ hD h k v e
    · exact RI.s426 hI hJ hD h k v e
    · exact RI.s427 hI hJ hD h k v e
    · exact RI.s428 hI hJ hD h k v e
    · exact RI.s429 hI hJ hD h k v e
    · exact RI.s431 hI hJ hD h k v e
    · exact RI.s432 hI hJ hD h k v e
    · exact RI.s433 hI hJ hD h k v e
    · exact RI.s434 hI hJ hD h k v e
    · exact RI.s435 hI hJ hD h k v e
    · exact RI.s436 hI hJ hD h k v e
    · exact RI.s563 hI hJ hD h k v e
    · exact RI.s564 hI hJ hD h k v e
    · exact RI.s565 hI hJ hD h k v e
    · exact RI.s581 hI hJ hD h k v e
    · exact RI.s582 hI hJ hD h k v e
    · exact RI.s584 hI hJ hD h k v e
    · exact RI.s585 hI hJ hD h k v e
    · exact RI.s586 hI hJ hD h k v e
    · exact RI.s587 hI hJ hD h k v e
    · exact RI.s588 hI hJ hD h k v e
    · exact RI.s589 hI hJ hD h k v e
    · exact RI.s591 hI hJ hD h k v e
    · exact RI.s592 hI hJ hD h k v e
    · exact RI.s593 hI hJ hD h k v e
    · exact RI.s594 hI hJ hD h k v e
    · exact RI.s595 hI hJ hD h k v e
    · exact RI.s596 hI hJ hD h k v e
    · exact RI.s597 hI hJ hD h k v e
    · exact RI.s598 hI hJ hD h k v e
    · exact RI.s600 hI hJ hD h k v e
    · exact RI.s601 hI hJ hD h k v e
    · exact RI.s602 hI hJ hD h k v e
    · exact RI.s603 hI hJ hD h k v e
    · exact RI.s604 hI hJ hD h k v e
    · exact RI.s605 hI hJ hD h k v e
    · exact RI.s606 hI hJ hD h k v e
    · exact RI.s607 hI hJ hD h k v e
    · exact RI.s609 hI hJ hD h k v e
  · exact h.quiet k v hins hq

theorem all3_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ J s ∧ Ids s ∧ RI s :=
  Reach.inv (P := fun s => Inv s ∧ J s ∧ Ids s ∧ RI s) ⟨inv_init, J_init, ids_init, RI_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, J_step hs.1 hs.2.1 k v, ids_step hs.2.2.1 k v,
      RI_step hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 k v⟩) h

theorem RI_reach {s : Sys n} (h : Reach prog (init n) s) : RI s := (all3_reach h).2.2.2

/-! ## What it says of the bytes -/

/-- **The ring is its history, in its records.** A pipe no CPU is in a
window on has head and len in range, as many bytes written as read and
held, in its ring, in order from head, the bytes of its history from
`rtot`, and at most 16 records from a slot in range, whose lengths sum
to len, each at most its fill, each fill at most a page. -/
theorem ring_clean {s : Sys n} (h : Reach prog (init n) s) (p : Nat) (hp : p ≠ 0) (hp2 : p ≤ NP)
    (hnd : ∀ c, ¬ dirtyOn (s.cpu c) p) : PSOK (ps s.g p) :=
  (RI_reach h).clean p hp hp2 hnd

/-- **What a write wrote.** A writer at the end of its section (pc 436,
its count of bytes written stored, its lock still held) has put `k`
bytes of its buffer, from `done`, into the history of its pipe from
`gt`, where the count stood; the count is `gt + k`. -/
theorem write_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 436) :
    s.g "wtot" ((s.cpu c).l "p") = (s.cpu c).l "gt" + (s.cpu c).l "k" ∧
    ∀ j, j < (s.cpu c).l "k" →
      s.g "hist" (((s.cpu c).l "gt" + j) * 3 + (s.cpu c).l "p") =
        s.g "wbuf" ((s.cpu c).id * 8192 + ((s.cpu c).l "done" + j)) := by
  have hs := (RI_reach h).sec c
  have hi := hs.w31 (by rw [hpc]; decide)
  have h0 := hs.w0 (by rw [hpc]; decide)
  have h6 := hs.w6 (by rw [hpc]; decide)
  have h26 := hs.w26 (by rw [hpc]; decide)
  refine ⟨hs.w38 (by rw [hpc]; decide), fun j hj => ?_⟩
  have := hs.w33 (by rw [hpc]; decide) j (by omega)
  simp only [Q, B, ps_hist_eq, bf_wbuf_eq] at this
  rwa [Nat.mod_eq_of_lt (by omega)] at this

/-- **What a peek copied.** A peek answering `r` bytes (pc 119, the
pipe's lock released, the call mutex held) has put in the chunk the `r`
bytes of its pipe's history from `rtot + off`, at most `k`. -/
theorem peek_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 119) :
    (s.cpu c).l "r" ≤ (s.cpu c).l "k" ∧
    ∀ j, j < (s.cpu c).l "r" →
      s.g "rbuf" ((s.cpu c).id * 8192 + j) =
        s.g "hist" ((s.g "rtot" ((s.cpu c).l "p") + (s.cpu c).l "off" + j) * 3 + (s.cpu c).l "p") := by
  have hs := (RI_reach h).sec c
  have h20 := hs.k20 (by rw [hpc]; decide)
  have h9 := hs.k9 (by rw [hpc]; decide)
  have h10 := hs.f10 (by rw [hpc]; decide)
  have h4 := hs.f4 (by rw [hpc]; decide)
  have hr : (s.cpu c).l "r" < 18446744073709547521 := by omega
  refine ⟨hs.a1 (by rw [hpc]; decide) hr, fun j hj => ?_⟩
  have := hs.a2 (by rw [hpc]; decide) hr j hj
  simp only [Q, B, ps_hist_eq, ps_rtot_eq, bf_rbuf_eq] at this
  rwa [Nat.mod_eq_of_lt (by omega)] at this

/-- The peek's instructions write no word of a pipe. -/
def peekOK (pc : Nat) (ins : Instr) : Bool :=
  !inR [(84, 162)] pc ||
  (match ins.wref? with
    | some r => !pipeW r.name
    | none => true)

set_option maxRecDepth 100000 in
theorem peek_table : allPcs prog peekOK = true := by decide +kernel

/-- **A peek takes nothing.** No instruction of pipe_peek (pcs 84 to
162) writes a word of a pipe: its ring, counts and records are as it
found them. -/
theorem peek_takes_nothing {pc : Nat} {ins : Instr} (h : prog[pc]? = some ins)
    (hr : inR [(84, 162)] pc = true) (g : Store) (c : Cpu) (v : Nat) (w : String) (i : Nat)
    (hw : pipeW w = true) : (execInstr g c v ins).1 w i = g w i := by
  have ht := allPcs_at peek_table h
  simp only [peekOK, hr, Bool.not_true, Bool.false_or] at ht
  refine exec_g_frame ins _ _ v (fun r hr' e => ?_)
  rw [hr'] at ht
  simp only [Bool.not_eq_true'] at ht
  rw [e.1, ht] at hw; cases hw

/-- **What a commit takes.** At a commit's store of `rtot` (pc 193, the
pipe's lock held), the `m` bytes it takes from `rtot` are the bytes the
caller copied out to its buffer since its last commit, `m` of them, in
order. -/
theorem commit_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 193) :
    s.g "rtot" ((s.cpu c).l "p") = (s.cpu c).l "gt" ∧
    (s.cpu c).l "m" = (s.cpu c).l "pos" - (s.cpu c).l "done" ∧
    ∀ j, j < (s.cpu c).l "m" →
      s.g "ubuf" ((s.cpu c).id * 8192 + ((s.cpu c).l "done" + j)) =
        s.g "hist" (((s.cpu c).l "gt" + j) * 3 + (s.cpu c).l "p") := by
  have hs := (RI_reach h).sec c
  have h6 := hs.c6 (by rw [hpc]; decide)
  have h0 := hs.c0 (by rw [hpc]; decide)
  have hf6 := hs.f6 (by rw [hpc]; decide)
  have hf2 := hs.f2 (by rw [hpc]; decide)
  simp only [Q, ps_rtot_eq] at h6
  refine ⟨h6.symm, h0, fun j hj => ?_⟩
  have := hs.pf2 (by rw [hpc]; decide) j (by omega)
  simp only [Q, B, ps_hist_eq, ps_rtot_eq, bf_ubuf_eq] at this
  rw [Nat.mod_eq_of_lt (by omega), ← h6] at this
  exact this

/-- **A faulted read keeps its open piece.** A read whose copy out
faulted (pc 171, `more` about to be 0, no commit to come in the call)
leaves the bytes it copied out since its last commit as they were: the
pipe's next bytes from `rtot`, still held. -/
theorem efault_keeps {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 171) :
    s.g "rtot" ((s.cpu c).l "p") + ((s.cpu c).l "pos" - (s.cpu c).l "done") ≤
      s.g "wtot" ((s.cpu c).l "p") ∧
    ∀ j, j < (s.cpu c).l "pos" - (s.cpu c).l "done" →
      s.g "ubuf" ((s.cpu c).id * 8192 + ((s.cpu c).l "done" + j)) =
        s.g "hist" ((s.g "rtot" ((s.cpu c).l "p") + j) * 3 + (s.cpu c).l "p") := by
  obtain ⟨hI, hJ, hD, hR⟩ := all3_reach h
  have hs := hR.sec c
  have hf6 := hs.f6 (by rw [hpc]; decide)
  have hf2 := hs.f2 (by rw [hpc]; decide)
  have hcl := RI.clean_act hI hJ hR hD c (Or.inr ⟨by rw [hpc]; decide, rfl⟩)
    (by simp [dirtyOn, inR, hpc])
  have hfl := hcl.first_le
  obtain ⟨-, -, hwt, -, hrh, -, -, -⟩ := hcl
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := hs.pf1 (by rw [hpc]; decide)
    simp only [Q, ps_rcnt_eq, ps_rlen_eq, ps_rhead_eq] at h1
    simp only [ps_rhead_eq, ps_rlen_eq, ps_rcnt_eq, ps_len_eq, ps_wtot_eq, ps_rtot_eq] at hfl hwt hrh
    rw [Nat.mod_eq_of_lt hrh] at h1
    by_cases he : (s.cpu c).l "pos" = (s.cpu c).l "done"
    · omega
    · have := h1 he
      have := hfl this.1
      rw [Nat.mod_eq_of_lt hrh] at this
      omega
  · have := hs.pf2 (by rw [hpc]; decide) j hj
    simp only [Q, B, ps_hist_eq, ps_rtot_eq, bf_ubuf_eq] at this
    rwa [Nat.mod_eq_of_lt (by omega)] at this

/-- **What a socket's read read.** A pipe_read out of its loop (pc 611,
its lock still held) has in its buffer the `got` bytes of its pipe's
history ending at `rtot`, at most `n`. -/
theorem read_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 611) :
    (s.cpu c).l "got" ≤ (s.cpu c).l "n" ∧ (s.cpu c).l "got" ≤ s.g "rtot" ((s.cpu c).l "p") ∧
    ∀ j, j < (s.cpu c).l "got" →
      s.g "rbuf" ((s.cpu c).id * 8192 + j) =
        s.g "hist" ((s.g "rtot" ((s.cpu c).l "p") - (s.cpu c).l "got" + j) * 3 + (s.cpu c).l "p") := by
  have hs := (RI_reach h).sec c
  have h2 := hs.s2 (by rw [hpc]; decide)
  have h1 := hs.s1 (by rw [hpc]; decide)
  have h7 := hs.s7 (by rw [hpc]; decide)
  simp only [Q, B, ps_hist_eq, ps_rtot_eq, bf_rbuf_eq] at h7
  refine ⟨h2, h7.1, fun j hj => ?_⟩
  have := h7.2 j hj
  rwa [Nat.mod_eq_of_lt (by omega)] at this

/-- **A write of at most PIPE_BUF bytes is one section's.** At the end
of the section that copies, nothing of the call had gone in before and
all of it went in now. -/
theorem write_atomic {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 436) (hn : (s.cpu c).l "n" ≤ 4096) :
    (s.cpu c).l "done" = 0 ∧ (s.cpu c).l "k" = (s.cpu c).l "n" := by
  have hs := (RI_reach h).sec c
  have h5 := (hs.w5 (by rw [hpc]; decide)).2 hn
  have h6 := hs.w6 (by rw [hpc]; decide)
  have h26 := (hs.w26 (by rw [hpc]; decide)).2 hn
  exact ⟨by omega, h26⟩

/-- The history and the count of bytes written are stored at one
instruction each, and the program has no context switch. -/
def histOK (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => (r.name != "hist" || pc == 421) && (r.name != "wtot" || pc == 425)
    | none => true)

set_option maxRecDepth 100000 in
theorem hist_table : allPcs prog histOK = true := by decide +kernel

/-- **The history is written once.** No step changes an entry of a
pipe's history below its count of bytes written, and the count does
not go down. -/
theorem hist_stable {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v : Nat) (p x : Nat)
    (hp2 : p ≤ NP) (hx : x < s.g "wtot" p) :
    (step prog s k v).g "hist" (x * 3 + p) = s.g "hist" (x * 3 + p) ∧
    s.g "wtot" p ≤ (step prog s k v).g "wtot" p := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp [step, hins]
  have ht := allPcs_at hist_table hins
  simp only [histOK, Bool.and_eq_true] at ht
  obtain ⟨hsw, hwr⟩ := ht
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t q, ins ≠ Instr.ctxinit t q) := by
    constructor
    · rintro a b rfl; simp at hsw
    · rintro t q rfl; simp at hsw
  obtain ⟨-, -, hD, hR⟩ := all3_reach h
  have hs := hR.sec k
  have hpk := hD.loc k "p" (by simp [idLocals])
  unfold NP at hp2 hpk
  by_cases h421 : (s.cpu k).pc = 421
  · have hi := i421
    rw [← h421] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    have hgt := hs.w28 (by rw [h421]; decide)
    simp only [Q, ps_wtot_eq] at hgt
    constructor
    · simp only [execInstr, Store.set_def, Expr.eval, Ref.eval_at]
      split
      · rename_i heq
        exfalso
        have e1 := heq.2
        by_cases hpp : p = (s.cpu k).l "p"
        · rw [hpp] at hx e1; omega
        · omega
      · rfl
    · simp [execInstr, Store.set_def, Expr.eval]
  · by_cases h425 : (s.cpu k).pc = 425
    · have hi := i425
      rw [← h425] at hi
      rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
      have hgt := hs.w28 (by rw [h425]; decide)
      simp only [Q, ps_wtot_eq] at hgt
      constructor
      · simp [execInstr, Store.set_def, Expr.eval]
      · simp only [execInstr, Store.set_def, Expr.eval, Ref.eval_at]
        split
        · rename_i heq; rw [heq.2]; omega
        · exact Nat.le_refl _
    · rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
      have hfr : ∀ w i, (w = "hist" ∨ w = "wtot") →
          (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
        intro w i hw
        refine exec_g_frame ins _ _ v (fun r hr e => ?_)
        rw [hr] at hwr
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hwr
        rcases hw with hw | hw
        · rcases hwr.1 with e1 | e1
          · exact e1 (by rw [← e.1, hw])
          · exact h421 e1
        · rcases hwr.2 with e1 | e1
          · exact e1 (by rw [← e.1, hw])
          · exact h425 e1
      exact ⟨hfr _ _ (Or.inl rfl), Nat.le_of_eq (hfr _ _ (Or.inr rfl)).symm⟩

/-- info: 'Files.Pipe2.RI_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RI_reach

/-- info: 'Files.Pipe2.hist_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hist_stable

/-- info: 'Files.Pipe2.efault_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms efault_keeps

end Files.Pipe2
