# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/unixname_step.lean written by hand, by pc;
# read by files/unixname_mkstep.py. "@P" is the pc.


CUSTOM[0] = r'''
step_simp hp prog_eq
refine Inv.lockw h k _ "current" _ _ (Or.inr rfl) rfl ?_ (fun _ => rfl) (fun e => absurd e (by decide)) ?_
· ecl hp
· hsame hp
'''

# The claim of a record.
CUSTOM[9] = r'''
step_simp hp prog_eq
by_cases hc : s.g "nst" ((s.cpu k).l "r") = 0
· simp only [hc, ite_true]
  have htok := (h.cpu k).tokv (by omega)
  have hd := h.dead _ hc
  refine Inv.nstw h k _ _ _ rfl (Or.inl ⟨hc, by omega⟩) ?_ ?_
  · ecl hp
  · hsame hp
· simp only [hc, ite_false]
  mq hp
'''

# The publication.
CUSTOM[40] = r'''
step_simp hp prog_eq
have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).rnz0 (by omega))).1
refine Inv.nkw h k _ _ _ rfl (Or.inl (by simp [heldP, hp])) ho (Or.inr ((h.cpu k).b40 hp)) ?_ ?_
· ecl hp
· hsame hp
'''

# The free of a record never published.
CUSTOM[44] = r'''
step_simp hp prog_eq
have hr := (h.cpu k).rnz0 (by omega)
have ho := ((h.cpu k).own (by simp [ownP, hp]) hr).1
have hf := (h.cpu k).fresh (by simp [freshP, hp]) hr
refine Inv.nstw h k _ _ _ rfl (Or.inr ⟨ho, hf.1, hf.2.1, hf.2.2⟩) ?_ ?_
· ecl hp
· hsame hp
'''

# The backlog.
CUSTOM[57] = r'''
step_simp hp prog_eq
obtain ⟨e1, e2⟩ := (h.cpu k).rh (by omega)
have ho := ((h.cpu k).ownh e2).1
rw [← e1] at ho
refine Inv.nbw h k _ _ _ rfl ho ?_ ?_
· ecl hp
· hsame hp
'''

# The unpublication.
CUSTOM[73] = r'''
step_simp hp prog_eq
have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
refine Inv.nkw h k _ _ _ rfl (Or.inl (by simp [heldP, hp])) ho (Or.inl rfl) ?_ ?_
· ecl hp
· hsame hp
'''

CUSTOM[74] = r'''
step_simp hp prog_eq
have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
refine Inv.nbw h k _ _ _ rfl ho ?_ ?_
· ecl hp
· hsame hp
'''

# The drain's exchange.
DRAIN = r'''
step_simp hp prog_eq
have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).2
have hj := (h.cpu k).dj (by omega)
have hd := ((h.cpu k).dlt (by omega)).step
refine Inv.qw h k _ _ _ rfl (by omega) (Or.inl rfl) (Or.inl rfl) ?_ ?_
· ecl hp
· intro x hx
  by_cases he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "j") = x <;> hcore hp
'''
CUSTOM[80] = DRAIN
CUSTOM[97] = DRAIN

# The free of a record unpublished and drained.
CUSTOM[104] = r'''
step_simp hp prog_eq
have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
refine Inv.nstw h k _ _ _ rfl
  (Or.inr ⟨ho, (h.cpu k).ck0 (by omega), (h.cpu k).cb0 (by omega), (h.cpu k).d104 hp⟩) ?_ ?_
· ecl hp
· hsame hp
'''

# The enqueue.
CUSTOM[191] = r'''
step_simp hp prog_eq
have hr := (h.cpu k).rnz (by omega)
obtain ⟨hkey, hr64⟩ := (h.cpu k).cf (by omega) hr
have hknz := (h.cpu k).knz (by omega)
have hfj := (h.cpu k).cfj2 (by omega)
have hdiv : ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") / 32 = (s.cpu k).l "r" := by omega
by_cases hc : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") = 0
· simp only [hc, ite_true]
  refine Inv.qw h k _ _ _ rfl (by omega) (Or.inr (Or.inl (by simp [heldP, hp]))) (Or.inr (by rw [hdiv, hkey]; exact hknz)) ?_ ?_
  · ecl hp
  · intro x hx
    by_cases he : (s.cpu k).l "e" = x <;> hcore hp
· simp only [hc, ite_false]
  mq hp
'''

# The accept's exchange.
CUSTOM[236] = r'''
step_simp hp prog_eq
have hr64 := (h.cpu k).ar (by omega)
have hbj := (h.cpu k).a228 (by omega)
refine Inv.qw h k _ _ _ rfl (by omega) (Or.inl rfl) (Or.inl rfl) ?_ ?_
· ecl hp
· intro x hx
  by_cases he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "bj") = x <;> hcore hp
'''

# The scans: what a holder has read of the names.
CUSTOM[29] = r"""mlocw hp (have n1 := noKey.one s.g ((s.cpu k).l "key"))"""
CUSTOM[30] = r"""
mbrw hp (have m1 : (s.cpu k).l "dup" = 0 → ¬ (s.cpu k).l "j" < 65 → noKey s.g ((s.cpu k).l "key") 65 :=
  fun hd hj => ((h.cpu k).bsl (by omega) hd).mono (by omega))
"""
CUSTOM[32] = r"""
mbrw hp (have m1 : (s.cpu k).l "dup" = 0 → ¬ (s.cpu k).l "k2" = (s.cpu k).l "key" →
    noKey s.g ((s.cpu k).l "key") ((s.cpu k).l "j" + 1) :=
  fun hd hk => ((h.cpu k).bsl (by omega) hd).succ (by rw [← (h.cpu k).bk hp]; exact hk))
"""

# The drain: how far it has got.
ZERO = r"""mlocw hp (have z1 := clearTo.zero s.g ((s.cpu k).l "r"))"""
CUSTOM[78] = ZERO
CUSTOM[95] = ZERO
ALL = r"""
mbrw hp (have m1 : ¬ (s.cpu k).l "j" < 32 → emptyR s.g ((s.cpu k).l "r") :=
  fun hj => ((h.cpu k).dlt (by omega)).all (by omega))
"""
CUSTOM[79] = ALL
CUSTOM[96] = ALL

# The accept's record: any, below the pool's end.
CUSTOM[208] = r"""mlocw hp (have hv : (if v < 65 then v else 0) ≤ 64 := by split <;> omega)"""

# Only a holder can change a stamp. Its own pc is outside the scan.
CUSTOM[190] = r"""
step_simp hp prog_eq
refine Inv.quiet h k _ _ rfl ?_ (Or.inr ⟨Or.inl (by simp [heldP, hp]), by simp [scanP]⟩) ?_ ?_
· efr
· ecl hp
· hsame hp
"""

# The minimum of the occupied prefix, extended by one cell.
CUSTOM[221] = r"""
mlocw hp (have z : Best s.g ((s.cpu k).l "r") 0 ((s.cpu k).l "hb") ((s.cpu k).l "bs") :=
  fun _ hj => by omega)
"""
CUSTOM[222] = r"""
mbrw hp (have fin : ¬ (s.cpu k).l "j" < 32 → Best s.g ((s.cpu k).l "r") 32 ((s.cpu k).l "hb") ((s.cpu k).l "bs") :=
  fun hj i hi => (h.cpu k).best (by omega) i (by omega))
"""
CUSTOM[224] = r"""
mbrw hp (have empty := fun he : (s.cpu k).l "c" = 0 =>
  ((h.cpu k).best (by omega)).skip (Or.inl ((h.cpu k).readQ hp he)))
"""
CUSTOM[226] = r"""
mbrw hp (
  have stamp := (h.cpu k).readS (by omega)
  have better := fun he : (s.cpu k).l "hb" = 0 ∨ (s.cpu k).l "s" < (s.cpu k).l "bs" =>
    ((h.cpu k).best (by omega)).take (by omega)
  have worse := fun he : ¬ ((s.cpu k).l "hb" = 0 ∨ (s.cpu k).l "s" < (s.cpu k).l "bs") =>
    ((h.cpu k).best (by omega)).skip (Or.inr (by omega))
  rw [← stamp] at better)
"""
