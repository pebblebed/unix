# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/tmpfs_dir_step.lean written by hand, read by
# files/tmpfs_dir_mkstep.py (`custom(pc, ...)` registers a case's text;
# @P is the pc).


for _p in (76, 147, 228, 271, 316, 335, 367):
    custom(_p)("mrel hp skip")

# A section's store to a word the lists do not read, or to the
# record in the holder's hand, which is in none.
def off(pc, w, idx, val, rec=True, pre="", ecl_tail=""):
    hd = '''
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)''' if rec else ""
    offp = "(fun _ => heL)" if rec else "(fun hw => absurd hw (by decide))"
    ecl_line = f"(ecl hp) <;> ({ecl_tail})" if ecl_tail else "ecl hp"
    custom(pc)(f'''
step_simp hp prog_eq
obtain ⟨L, hT, hC⟩ := h.lst{hd}
obtain ⟨hT', hfr⟩ := hT.off "{w}" {idx} {val} {offp} (by decide) (by decide)
refine Inv.dirw h k _ "{w}" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
· {ecl_line}
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx{pre}
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp
· have hCk := hfr _ (hC k)
  ecurg hp''')

E_ = '((s.cpu k).l "e")'
X_ = '((s.cpu k).l "x")'
D_ = '((s.cpu k).l "d")'
ND_ = '((s.cpu k).l "nd")'
P_ = '((s.cpu k).l "p")'
C1 = '((s.cpu k).l "c" + 1)'
CM = '((s.cpu k).l "c" - 1)'
off(120, "ename", E_, '((s.cpu k).l "nm")')
off(122, "dnextc", D_, C1, rec=False)
off(123, "ecookie", E_, '((s.cpu k).l "c")', rec=False)
off(125, "nlink", X_, '((s.cpu k).l "nl" + 1)', rec=False, pre="\n  have c1 := (h.cpu k).inNl (by omega)")
for _p in (134, 309, 313):
    off(_p, "nlink", X_, C1, rec=False, pre="\n  have c1 := (h.cpu k).cx (by omega)")
off(138, "nlink", D_, C1, rec=False, pre="\n  have c1 := (h.cpu k).inC3 hp",
    ecl_tail="split <;> simp_all <;> omega")
off(128, "enext", E_, '((s.cpu k).l "nx")')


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
put((151, 154), "x2", "x2nz")
put((231, 234), "nd", "ndp")
put((284, 287), "x", "xnz")
put((338, 341), "p", "ppz")
put((370, 373), "p", "ppz")


# A scan for a name (the lookup's, the insert's): the cursor from the
# head, the loop's test, the record found, the cursor moved on.
def scan(o, f, x):
    S, C, X, Z, Y, N = f + "S", f + "C", f + "X", f + "0", f + "Y", f + "N"
    custom(63 + o)(f'''mlocw hp (exact Or.inl ⟨c_{Z}, Scan.start hL _⟩)''')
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
scan(39, "in", "x2")

# The insert's test of what its scan found.
custom(115)('''mbrw hp (first
  | (rcases q_inR with hf | hfr
     · exact absurd hc hf.2.2.2
     · exact hfr)
  | (intro hne; rcases q_inR with hf | hfr
     · exact hf
     · exact absurd hfr.1 hne))''')

# A node found to be no directory: it has no parent word and no child.
for _p in (132, 307):
    custom(_p)('''mbrc hp (exact h.k0 _ c_xb.1 (by omega)); skip''')

# The remove's scan.
custom(182)('''mlocw hp (rw [c_rmP]; exact ScanP.start hL _)''')
custom(183)('''mbrw hp (first
  | exact ⟨q_rmS ⟨hc.1.2, hc.2⟩, hc.1.1⟩
  | (intro hm
     by_cases hz : (s.cpu k).l "nd" = 0
     · by_cases he : (s.cpu k).l "er" = 0
       · have hz2 : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hz he)
         have hs := (q_rmS ⟨hz, he⟩).scan
         rw [hz2] at hs
         exact hs.done _ hm
       · simp_all
     · exact q_rmG hz _ hm))''')
custom(225)('''mlocw hp (exact ⟨q_rmC.1.scan, q_rmC.2⟩)''')
custom(226)('''mlocw hp (rw [q_rmT.2.2]; exact q_rmT.1.nextP q_rmT.2.1 c_rmN)''')

# The next's scan.
custom(258)('''mlocw hp (exact Or.inl c_nx0)''')
custom(259)('''mlocw hp (exact hL.ch.head_cases)''')
custom(266)('''mlocw hp (exact hL.next_cases (q_nxC.resolve_left c_nxN))''')

# A link counted down: it was counted.
def down(pc, loc, nz, cl):
    off(pc, "nlink", f'((s.cpu k).l "{loc}")', CM, rec=False, pre=f'''
  have hnd := (h.cpu k).{nz} (by omega)
  have c1 := (h.cpu k).{cl} (by omega)
  have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "{loc}") := by
    have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
    have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "{loc}")) k
    have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "{loc}") := count_pos_of_mem (by simp [heldN, hp])
    omega''')

down(212, "nd", "ndnz", "rmL")
down(217, "nd", "ndnz", "rmL")
down(220, "p", "pnz", "rmL3")

# The orphan's read of the count: at zero no parent word names the node.
custom(362)('''mlocc hp (first
  | (intro hy; exact h.zero_childless c_xb.1 (by assumption) _ hy)
  | (intro y hy; exact h.zero_childless c_xb.1 (by assumption) y hy)
  | exact h.zero_childless c_xb.1 (by assumption)); skip''')
custom(363)('''mbrc hp (exact ⟨by omega, c_orK hc.2⟩); skip''')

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
  · (ecur0 hp) <;> (first | exact (hT.lok _).st _ (by assumption) hc | (intro hm; exact (hT.lok _).st _ hm hc) |
      (intro d hm; exact (hT.lok d).st _ hm hc))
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

free(149, "e", "eb")
free(161, "e", "eb")
free(242, "cur", "cnz")

# The record's node word: the name's reference into it (insert), and
# out of it (remove).
custom(126)('''
step_simp hp prog_eq
obtain ⟨L, hT, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have hx3 := (h.cpu k).xb (by omega)
have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
have hb : blank (s.cpu k) := ⟨by rw [hhas]; omega, by omega, by omega, by omega⟩
have he0 := (h.cpu k).blankW hb
rw [hhas] at he0
obtain ⟨hT', hfr⟩ := hT.off "enode" ((s.cpu k).l "e") ((s.cpu k).l "x") (fun _ => heL) (by decide) (by decide)
refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp])
  (fun _ => ⟨hhas.symm, by rw [hhas]; omega, hx3.2⟩)
  ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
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

custom(210)('''
step_simp hp prog_eq
obtain ⟨L, hT, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
have hcn := (h.cpu k).cnz (by omega)
have hc3 := ((h.cpu k).hasS (by rw [hhas]; exact hcn)).2
rw [hhas] at hc3
have hn0 := (h.cpu k).rm0 (by omega)
have hr3 := h.rng ((s.cpu k).l "cur")
have hvx := (h.cpu k).rmVx (by omega)
have hok := (h.cpu k).rmOk (by omega)
rw [hvx] at hok
have heL : ∀ d, (s.cpu k).l "cur" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; exact hcn)
obtain ⟨hT', hfr⟩ := hT.off "enode" ((s.cpu k).l "cur") 0 (fun _ => heL) (by decide) (by decide)
refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp])
  (fun _ => ⟨hhas.symm, by rw [hhas]; exact hcn, by omega⟩)
  ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
· (ecl hp) <;> (first | exact hok.2 (by assumption) | exact hok.1 (by assumption) | skip)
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

# The insert's push: the record at its directory's head.
custom(129)('''
step_simp hp prog_eq
obtain ⟨L, hT, hC⟩ := h.lst
have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
have he1 := (h.cpu k).eb (by omega)
have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
have hinL := (h.cpu k).inL hp
have hinE := (h.cpu k).inE (by omega)
have hinM := (h.cpu k).inM (by omega)
have hxv := (h.cpu k).xv (by omega)
have hvn := (h.cpu k).hvnz (by omega)
have hlv := (h.cpu k).inLv (by omega)
have hst := ((h.cpu k).hasS (by rw [hhas]; omega)).1
rw [hhas] at hst
have hA := ((hC k).inA (by omega)).2
have hT' := hT.push (e := (s.cpu k).l "e") (nm := (s.cpu k).l "nm") (by omega) he1.2 heL hinL
  (by rw [hinE, hxv]; exact hvn) hst hinM hA hlv
refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (h.ox_mono k _ (by ehas hp)) ⟨_, hT', ?_, fun c hck hne d hm => ?_⟩
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp
· exact CurOK.at130 rfl ⟨by simp [upd_apply], by simpa [Store.set_def, upd_apply] using hinM,
    by simpa [Store.set_def, upd_apply] using hinE⟩
· simp only [upd_apply] at hm
  split at hm
  · rcases List.mem_cons.1 hm with e | hm
    · exact h.ox c k hck hne (by rw [hhas]; exact e)
    · exact (hC c).hasL hne _ hm
  · exact (hC c).hasL hne _ hm''')

# The remove's unlink: the head, or the record before.
def unlink(pc, w, idx, side, fact):
    custom(pc)(f'''
step_simp hp prog_eq
obtain ⟨L, hT, hC⟩ := h.lst
have hS := (hC k).rmC (by omega)
have hY := (h.cpu k).rmY (by omega)
have hX := (h.cpu k).rmX (by omega)
have hV := (h.cpu k).{fact} hp
obtain ⟨L', hT', hcL, hfree, hsub, hcm, hoth, _⟩ := hT.unlink hS.1 hS.2 hY "{w}" {idx} ({side} ⟨hV, rfl, rfl⟩)
have hst := (hT.lok _).st _ hcm
have hrg := (hT.lok _).rng _ hcm
have hlv := (hT.lok _).live _ hcm
rw [hX]
refine Inv.dirw h k _ "{w}" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
  (fun c hck _ h2 e => (hC c).hasL h2 _ (by rw [← e]; simpa [has, hasE, hasC] using hcm))
  ⟨L', hT', CurOK.atU (by simp) hcL hfree, fun c hck hne d hm => (hC c).hasL hne d (hsub _ _ hm)⟩
· (ecl hp) <;> (first
    | (refine ⟨c_rmOk.1, fun hw => ⟨(c_rmOk.2 hw).1, ?_⟩⟩
       have hne : (s.cpu k).l "vx" ≠ (s.cpu k).l "d" := fun e => by
         have hz := (c_rmOk.2 hw).2
         rw [e] at hz
         have hnil := (hT.lok _).empty hz
         rw [hnil] at hcm; exact absurd hcm List.not_mem_nil
       simp [hne, (c_rmOk.2 hw).2])
    | skip)
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hcore hp''')

unlink(207, "dhead", D_, "Or.inl", "rmV")
unlink(209, "enext", '((s.cpu k).l "prev")', "Or.inr", "rmW")

# A directory's state and a parent word.
def dst(pc, w, body):
    custom(pc)(f'''
step_simp hp prog_eq
have hx3 := (h.cpu k).xb (by omega)
refine Inv.dstw h k _ "{w}" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
''' + body.strip("\n") + '''
· ecur0 hp''')

# A node made a live directory.
for _p in (135, 310):
    dst(_p, "dstate", '''
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro X hX
  have hfr := (h.cpu k).fr (by omega)
  have hs0 := (h.cpu k).s0 (by omega)
  have e1 := subs_set_dstate s.g X ((s.cpu k).l "x") 1 4 (by omega)
  have hp0 : ¬ (s.g "parent" ((s.cpu k).l "x") = X) := by rw [hfr.1]; omega
  simp only [hp0, false_and, ite_false, Nat.add_zero] at e1
  rw [e1, live_set]
  by_cases hxX : X = (s.cpu k).l "x"
  · subst hxX; simp [live, hs0, heldN, hp, upd_apply]
  · have hxX' : ¬ ((s.cpu k).l "x" = X) := fun e => hxX e.symm
    simp [hxX, hxX', heldN, hp, upd_apply]
· exact h.k0.set_dstate _ _ (fun e => absurd e (by decide))
· exact h.rk.congr (fun i => by simp [Store.set_def])
· exact fun _ hu => absurd rfl hu''')

# A parent word stored: the reference taken for it is the word's.
def par(pc, val, valx):
    dst(pc, "parent", f'''
· ecl hp
· intro X hX
  have hfr := (h.cpu k).fr (by omega)
  have cs := countBelow_set s.g "parent" X ((s.cpu k).l "x") {val} 4 (by omega)
  rw [hfr.1] at cs
  have hX0 : ¬ 0 = X := by omega
  by_cases hdX : {val} = X <;> simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
· intro X hX
  have hfr := (h.cpu k).fr (by omega)
  have hs1 := (h.cpu k).s1 (by omega)
  have e1 := subs_set_parent s.g X ((s.cpu k).l "x") {val} 4 (by omega)
  rw [hfr.1, hs1] at e1
  have hX0 : ¬ 0 = X := by omega
  rw [live_set_other _ _ (by decide)]
  by_cases hdX : {val} = X <;>
    simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero, and_true, false_and, true_and] at e1 <;> hcore hp
· have hs1 := (h.cpu k).s1 (by omega)
  exact h.k0.set_parent _ _ (by rw [hs1]; decide) (Or.inr (by {valx}))
· exact h.rk.set_parent _ _ ((h.cpu k).fr (by omega)).2
· exact fun e => absurd e (by decide)''')

par(139, D_, 'rw [(h.cpu k).inLv (by omega)]; decide')
par(314, X_, 'rw [hs1]; decide')

# The rmdir's store: the directory dead, its list empty.
custom(215)('''
step_simp hp prog_eq
have hwd := (h.cpu k).rmB (by omega)
have hnd := (h.cpu k).rmNd (by omega) hwd
have hb := (h.cpu k).ndb (by omega)
have hnz := (h.cpu k).ndnz (by omega)
have hpp := (h.cpu k).rmPp hp
refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro X hX
  have e1 := subs_set_dstate s.g X ((s.cpu k).l "nd") 2 4 (by omega)
  rw [hnd.1, ← hpp] at e1
  simp only [and_true, Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
  rw [← e1, live_set]
  by_cases hxX : X = (s.cpu k).l "nd"
  · subst hxX
    by_cases hpX : (s.cpu k).l "p" = (s.cpu k).l "nd" <;> simp [live, hnd.1, heldN, hp, upd_apply, hpX] <;> omega
  · have hxX' : ¬ ((s.cpu k).l "nd" = X) := fun e => hxX e.symm
    by_cases hpX : (s.cpu k).l "p" = X <;> simp [hxX, hxX', heldN, hp, upd_apply, hpX] <;> omega
· exact h.k0.set_dstate _ _ (fun e => absurd e (by decide))
· exact h.rk.congr (fun i => by simp [Store.set_def])
· exact fun _ _ L hT => (hT.lok _).empty hnd.2
· ecur0 hp''')

# The orphan's two stores: the parent word out, the node no directory.
custom(364)('''
step_simp hp prog_eq
have hx3 := (h.cpu k).xb (by omega)
have hA := (h.cpu k).orA (by omega)
refine Inv.dstw h k _ "parent" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
· (ecl hp) <;> (first
    | (refine ⟨hA.1, fun y hy => ?_⟩
       by_cases hyx : y = (s.cpu k).l "x"
       · simp [hyx]; omega
       · simpa [hyx] using hA.2 y hy)
    | skip)
· intro X hX
  have cs := countBelow_set s.g "parent" X ((s.cpu k).l "x") 0 4 (by omega)
  have hX0 : ¬ 0 = X := by omega
  by_cases hdX : s.g "parent" ((s.cpu k).l "x") = X <;>
    simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
· intro X hX
  have e1 := subs_set_parent s.g X ((s.cpu k).l "x") 0 4 (by omega)
  rw [hA.1] at e1
  simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
  rw [e1, live_set_other _ _ (by decide)]
  hcore hp
· exact h.k0.set_parent _ _ (by rw [hA.1]; decide) (Or.inl rfl)
· exact h.rk.set_parent _ _ hA.2
· exact fun e => absurd e (by decide)
· ecur0 hp''')

custom(365)('''
step_simp hp prog_eq
have hx3 := (h.cpu k).xb (by omega)
have hA := (h.cpu k).orA (by omega)
have hB := (h.cpu k).orB hp
refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
· ecl hp
· intro x hx
  rw [countBelow_set_other _ _ _ (by decide)]
  hvq hp
· intro X hX
  have e1 := subs_set_dstate s.g X ((s.cpu k).l "x") 0 4 (by omega)
  rw [hA.1] at e1
  simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
  rw [e1, live_set]
  by_cases hxX : X = (s.cpu k).l "x"
  · subst hxX; simp [live, hA.1, heldN, hp, upd_apply]
  · simp [hxX, heldN, hp, upd_apply]
· exact h.k0.set_dstate _ _ (fun _ => ⟨hB, hA.2⟩)
· exact h.rk.congr (fun i => by simp [Store.set_def])
· exact fun _ _ L hT => hT.dd _ (by rw [hA.1]; decide)
· ecur0 hp''')
