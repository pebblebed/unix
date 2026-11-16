# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/tmpfs_dir_step.lean written by hand, read by
# files/tmpfs_dir_mkstep.py (`custom(pc, ...)` registers a case's text;
# @P is the pc).


for _p in (76, 125, 175, 216):
    custom(_p)("mrel hp skip")

# A section's store to a word the list does not read, or to the
# record in the holder's hand, which is not listed.
def off(pc, w, idx, val, rec=True, pre=""):
    hd = '''
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)''' if rec else ""
    offp = "(fun _ => heL)" if rec else "(fun hw => absurd hw (by decide))"
    custom(pc)(f'''
step_simp hp prog_eq
obtain ⟨L, hL, hC⟩ := h.lst{hd}
obtain ⟨hL', hfr⟩ := hL.off "{w}" {idx} {val} {offp} (by decide)
refine Inv.dirw h k _ "{w}" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx{pre}
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp
· have hCk := hfr _ (hC k)
  ecurg hp''')

E_ = '((s.cpu k).l "e")'
off(113, "ename", E_, '((s.cpu k).l "nm")')
off(115, "dnextc", '((s.cpu k).l "d")', '((s.cpu k).l "c" + 1)', rec=False)
off(116, "ecookie", E_, '((s.cpu k).l "c")', rec=False)
off(119, "nlink", '((s.cpu k).l "x")', '((s.cpu k).l "c" + 1)', rec=False,
    pre="\n  have c1 := (h.cpu k).inC hp")
off(122, "enext", E_, '((s.cpu k).l "nx")')


custom(0)("mboot hp")

# A put's compare-and-swap: the count is not zero, the CPU holding one.
def put(pcs, x, nz):
    custom(*pcs)(f'''
step_simp hp prog_eq
have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "{x}") :=
  h.held_pos k (by have := (h.cpu k).{nz} (by simp [hp]); omega)
    (count_pos_of_mem (by simp [heldV, putP, hp]))
by_cases hc : s.g "vcnt" ((s.cpu k).l "{x}") = (s.cpu k).l "ov"
· simp only [hc, ite_true]
  rw [hc] at hpos
  mq hp
· simp only [hc, ite_false]
  mq hp''')

put((39, 42), "x", "xnz")
put((129, 132), "x2", "x2nz")
put((178, 181), "nd", "ndp")


# A scan for a name (the lookup's, the insert's): the cursor from the
# head, the loop's test, the record found, the cursor moved on.
def scan(o, f, x):
    S, C, X, Z, Y, N = f + "S", f + "C", f + "X", f + "0", f + "Y", f + "N"
    custom(63 + o)(f'''mlocw hp (exact Or.inl ⟨c_{Z}, by rw [c_d0]; exact Scan.start hL _⟩)''')
    custom(64 + o)(f'''mbrw hp (first
  | (rcases q_{S} with ⟨hx, hs⟩ | hf
     · exact ⟨hx, hs, hc.1⟩
     · exact absurd hc.2 hf.2.2.2)
  | (rcases q_{S} with ⟨hx, hs⟩ | hf
     · have hz : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hx)
       rw [hz] at hs
       exact Or.inr ⟨hx, hs.done⟩
     · exact Or.inl hf))''')
    custom(70 + o)(f'''mbrw hp (exact ⟨q_{C}.1, q_{C}.2.1.mem q_{C}.2.2⟩)''')
    custom(71 + o)(f'''mlocw hp (exact Found.of hL q_{X}.2 c_{Y})''')
    custom(74 + o)(f'''mlocw hp (exact Or.inl ⟨q_{C}.1, q_{C}.2.1.next q_{C}.2.2 c_{N}⟩)''')

scan(0, "lk", "x")
scan(36, "in", "x2")

# The insert's test of what its scan found.
custom(112)('''mbrw hp (first
  | (rcases q_inR with hf | hfr
     · exact absurd hc hf.2.2.2
     · exact hfr)
  | (intro hne; rcases q_inR with hf | hfr
     · exact hf
     · exact absurd hfr.1 hne))''')

# The remove's scan.
custom(155)('''mlocw hp (rw [c_d0, c_rmP]; exact ScanP.start hL _)''')
custom(156)('''mbrw hp (first
  | exact ⟨q_rmS hc.2, hc.1⟩
  | (intro hm
     by_cases hz : (s.cpu k).l "nd" = 0
     · have hz2 : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hz)
       have hs := (q_rmS hz).scan
       rw [hz2] at hs
       exact hs.done _ hm
     · exact q_rmG hz _ hm))''')
custom(172)('''mlocw hp (exact ⟨q_rmC.1.scan, q_rmC.2⟩)''')
custom(173)('''mlocw hp (rw [q_rmT.2.2]; exact q_rmT.1.nextP q_rmT.2.1 c_rmN)''')

# The next's scan.
custom(203)('''mlocw hp (exact Or.inl c_nx0)''')
custom(204)('''mlocw hp (rw [c_d0]; exact hL.ch.head_cases)''')
custom(211)('''mlocw hp (exact hL.next_cases (q_nxC.resolve_left c_nxN))''')

off(170, "nlink", '((s.cpu k).l "nd")', '((s.cpu k).l "c" - 1)', rec=False, pre='''
  have hnd := (h.cpu k).ndnz (by omega)
  have c1 := (h.cpu k).rmL hp
  have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "nd") := by
    have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
    have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "nd")) k
    have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "nd") := count_pos_of_mem (by simp [heldN, hp])
    omega''')

# The claim of a record (kmalloc in the C).
custom(84)('''
step_simp hp prog_eq
by_cases hc : s.g "estate" ((s.cpu k).l "e") = 0
· simp only [hc, ite_true]
  have hd := h.dead _ hc
  refine Inv.esw h k _ _ _ rfl (Or.inl hc) ?_ (fun e => absurd e (by decide)) ?_ ?_ ?_ ?_
  · ecl hp
  · intro x hx
    hvq hp
  · intro x hx
    hcore hp
  · intro c hck _ h2 e
    have h3 := ((h.cpu c).hasS h2).1
    rw [← e] at h3
    simp [has, hasE, hasC, upd_apply] at h3
    exact h3 hc
  · (ecur0 hp) <;> (first | exact hL.st _ (by assumption) hc | (intro hm; exact hL.st _ hm hc))
· simp only [hc, ite_false]
  mq hp''')

# The free of the record in hand.
def free(pc, loc, nz):
    custom(pc)(f'''
step_simp hp prog_eq
have hhas : has (s.cpu k) = (s.cpu k).l "{loc}" := by simp [has, hasE, hasC, hp]
have hnz : has (s.cpu k) ≠ 0 := by rw [hhas]; have := (h.cpu k).{nz} (by omega); omega
have hb : blank (s.cpu k) := ⟨hnz, by omega, by omega, by omega⟩
have he0 := (h.cpu k).blankW hb
rw [hhas] at he0
refine Inv.esw h k _ _ _ rfl (Or.inr ⟨hhas.symm, hnz⟩) ?_ (fun _ => he0) ?_ ?_ (h.ox_mono k _ (by ehas hp)) ?_
· ecl hp
· intro x hx
  hvq hp
· intro x hx
  hcore hp
· ecur0 hp''')

free(127, "e", "eb")
free(188, "cur", "cnz")

# The record's node word: the name's reference into it (insert), and
# out of it (remove).
custom(120)('''
step_simp hp prog_eq
obtain ⟨L, hL, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
have hb : blank (s.cpu k) := ⟨by rw [hhas]; omega, by omega, by omega, by omega⟩
have he0 := (h.cpu k).blankW hb
rw [hhas] at he0
obtain ⟨hL', hfr⟩ := hL.off "enode" ((s.cpu k).l "e") ((s.cpu k).l "x") (fun _ => heL) (by decide)
refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp]) (fun _ => ⟨hhas.symm, by rw [hhas]; omega⟩)
  ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
· ecl hp
· intro x hx
  have cs := countBelow_set s.g "enode" x ((s.cpu k).l "e") ((s.cpu k).l "x") 4 (by omega)
  rw [he0] at cs
  have hx0 : ¬ 0 = x := by omega
  by_cases hX : (s.cpu k).l "x" = x <;> simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
· intro x hx
  have cs := countBelow_set s.g "enode" x ((s.cpu k).l "e") ((s.cpu k).l "x") 4 (by omega)
  rw [he0] at cs
  have hx0 : ¬ 0 = x := by omega
  by_cases hX : (s.cpu k).l "x" = x <;> simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hcore hp
· have hCk := hfr _ (hC k)
  ecurg hp''')

custom(168)('''
step_simp hp prog_eq
obtain ⟨L, hL, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
have hcn := (h.cpu k).cnz (by omega)
have hc3 := ((h.cpu k).hasS (by rw [hhas]; exact hcn)).2
rw [hhas] at hc3
have hn0 := (h.cpu k).rm0 (by omega)
have heL : (s.cpu k).l "cur" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; exact hcn)
obtain ⟨hL', hfr⟩ := hL.off "enode" ((s.cpu k).l "cur") 0 (fun _ => heL) (by decide)
refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp]) (fun _ => ⟨hhas.symm, by rw [hhas]; exact hcn⟩)
  ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
· ecl hp
· intro x hx
  have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
  have hx0 : ¬ 0 = x := by omega
  by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
    simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
· intro x hx
  have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
  have hx0 : ¬ 0 = x := by omega
  by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
    simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hcore hp
· have hCk := hfr _ (hC k)
  ecurg hp''')

# The insert's last store: the record at the list's head.
custom(123)('''
step_simp hp prog_eq
obtain ⟨L, hL, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
have hd0 := (h.cpu k).d0 (by omega)
have hinL := (h.cpu k).inL hp
have hinE := (h.cpu k).inE (by omega)
have hinM := (h.cpu k).inM (by omega)
have hxv := (h.cpu k).xv (by omega)
have hvn := (h.cpu k).hvnz (by omega)
have hst := ((h.cpu k).hasS (by rw [hhas]; omega)).1
rw [hhas] at hst
have hA := ((hC k).inA (by omega)).2
have hL' := hL.push (e := (s.cpu k).l "e") (nm := (s.cpu k).l "nm") (by omega) he1.2 heL hinL
  (by rw [hinE, hxv]; exact hvn) hst hinM hA
rw [hd0]
refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (h.ox_mono k _ (by ehas hp)) ⟨_ :: L, hL', ?_, fun c hck hne hm => ?_⟩
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp
· exact CurOK.at124 rfl (fun _ => ⟨List.mem_cons_self, by simpa [Store.set_def, upd_apply] using hinM,
    by simpa [Store.set_def, upd_apply] using hinE⟩)
· rcases List.mem_cons.1 hm with e | hm
  · exact h.ox c k hck hne (by rw [hhas]; exact e)
  · exact (hC c).hasL hne hm''')

# The remove's unlink: the head, or the record before.
def unlink(pc, w, idx, side, fact):
    rw = "rw [hd0, hX]" if w == "dhead" else "rw [hX]"
    custom(pc)(f'''
step_simp hp prog_eq
obtain ⟨L, hL, hC⟩ := h.lst
have hd0 := (h.cpu k).d0 (by omega)
have hS := (hC k).rmC (by omega)
have hY := (h.cpu k).rmY (by omega)
have hX := (h.cpu k).rmX (by omega)
have hV := (h.cpu k).{fact} hp
have hcm := hS.1.scan.mem hS.2
have hst := hL.st _ hcm
have hrg := hL.rng _ hcm
have hlv := hL.live _ hcm
obtain ⟨L', hL', hcL, hfree, hsub⟩ := hL.unlink hS.1 hS.2 hY "{w}" {idx} ({side} ⟨hV, rfl, rfl⟩)
{rw}
refine Inv.dirw h k _ "{w}" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (fun c hck _ h2 e => (hC c).hasL h2 (by rw [← e]; simpa [has, hasE, hasC] using hcm))
  ⟨L', hL', CurOK.atU (by simp) hcL hfree, fun c hck hne hm => (hC c).hasL hne (hsub _ hm)⟩
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp''')

unlink(165, "dhead", "0", "Or.inl", "rmV")
unlink(167, "enext", '((s.cpu k).l "prev")', "Or.inr", "rmW")
