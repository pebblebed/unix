# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/tmpfs_pages_step.lean written by hand, read by
# files/tmpfs_pages_mkstep.py (`custom(pc, ...)` registers a case's
# text; @P is the pc).

custom(0)("mboot hp")


# The free's loops: a test that ends one, a counter that goes on.
custom(130)('''mbrw hp (intro hj; exact c_t2.2 _ (by omega))''')
custom(134)('''mbrw hp (intro hj; exact c_t7.2 _ (by omega))''')
custom(146)('''mlocw hp (exact ⟨by omega, fun j hj => by
  by_cases e : j = (s.cpu k).l "lo"
  · rw [e]; exact c_t9.2
  · exact c_t7.2 j (by omega)⟩)''')
custom(151)('''mlocw hp (exact ⟨by omega, fun j hj => by
  by_cases e : j = (s.cpu k).l "hi"
  · rw [e]; exact c_t4.2
  · exact c_t2.2 j (by omega)⟩)''')

# The bound's test.
custom(20, 41)('''mbrw hp (first | exact hc | exact ⟨of_decide_eq_true hc.1, of_decide_eq_true hc.2⟩ | (simp at hc; exact hc))''')

RT, LF, FF = '((s.cpu k).l "rt")', '((s.cpu k).l "lf")', '((s.cpu k).l "f")'

# The claim of a frame (tmpfs_frame_new's).
def claim(pc, x, bnd):
    custom(pc)(f'''
step_simp hp prog_eq
by_cases hc : s.g "fown" ((s.cpu k).l "{x}") = 0
· simp only [hc, ite_true]
  have hz0 : s.g "fkind" ((s.cpu k).l "{x}") = 0 := Classical.byContradiction (fun e => by
    have := h.kz _ e; omega)
  have hbX := (h.cpu k).{bnd} (Or.inr hp)
  refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) ?_ ?_ ?_
  · ecl hp
  · intro f hf
    pulls hp
    hcore hp
  · hC0 hp
· simp only [hc, ite_false]
  mq hp''')

claim(47, "rt", "rb")
claim(63, "lf", "lb")
claim(93, "f", "pb")

# A frame just taken noted with its kind.
def note(pc, x, kind, nz, mem, z):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
have hk0 := (h.cpu k).{z} (by omega) hx
refine Inv.kindw h k _ _ {kind} rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_
· ecl hp
· hF0 hp
· rw [hk0]; simp [chg, chgP, decP, hp]''')

note(55, "rt", 1, "m3", "mem_rt", "z1")
note(71, "lf", 2, "m8", "mem_lf", "z2")
note(107, "f", 3, "m13", "mem_f", "z3")

# A frame's kind cleared before its free.
def unnote(pc, x, nz, mem, hz, kf, extra=""):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
have hkd := (h.cpu k).{kf} (by omega)
{extra}refine Inv.kindw h k _ _ 0 rfl hx hm {hz} ?_ ?_ ?_
· ecl hp
· hF0 hp
· rw [hkd]; simp [chg, chgP, decP, hp]''')

unnote(137, "f", "t11", "mem_f", "(h.blank_slots (Or.inr hkd))", "t11k",
       extra='have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "f" := fun e => by\n  have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega\nhave hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by\n  have := (h.cpu k).t6k (by omega); rw [e, hkd] at this; omega\n')
unnote(148, "lf", "t6", "mem_lf", "((h.cpu k).t10 (by omega))", "t6k",
       extra='have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by\n  have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega\n')
unnote(153, "rt", "t1", "mem_rt", "((h.cpu k).t5 (by omega))", "t1k")

# The free of a frame in hand.
def free(pc, x, nz, mem, kf):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
have hfo := h.held_fown hx hm
have hkd := (h.cpu k).{kf} hp
refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

free(138, "f", "t11", "mem_f", "t12k")
free(149, "lf", "t6", "mem_lf", "t13k")
free(154, "rt", "t1", "mem_rt", "t14k")

# The root word: a new root in, the whole index out.
custom(56)('''
step_simp hp prog_eq
have e0 := (h.cpu k).m2 (by omega)
have hk1 := (h.cpu k).m3k hp
refine Inv.rootw h k _ _ rfl (by simp [heldP, hp]) (fun _ => hk1) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

custom(126)('''
step_simp hp prog_eq
have hk1 := h.k1 ((s.cpu k).l "n")
have hkb := h.kb (s.g "proot" ((s.cpu k).l "n"))
refine Inv.rootw h k _ 0 rfl (by simp [heldP, hp]) (fun e => absurd rfl e) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

# A slot: a leaf into the root, a page into a leaf.
custom(72)('''
step_simp hp prog_eq
have a := (h.cpu k).m5 (by omega)
have hh := (h.cpu k).hl (by omega)
have e0 := (h.cpu k).m7 (by omega)
have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
  have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
  rwa [a.1] at this
have hb := (h.kb _ (by rw [hk1]; decide)).2
have hk2 := (h.cpu k).m8k hp
refine Inv.slotw h k _ ((s.cpu k).l "rt") ((s.cpu k).l "hi") _ rfl a.2 hh.1 hb
  (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩)) (fun _ => Or.inl ⟨hk1, hk2⟩) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

custom(108)('''
step_simp hp prog_eq
have a := (h.cpu k).m5 (by omega)
have hh := (h.cpu k).hl (by omega)
have b := (h.cpu k).m10 (by omega)
have e0 := (h.cpu k).m12 (by omega)
have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
  have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
  rwa [a.1] at this
have hk2 : s.g "fkind" ((s.cpu k).l "lf") = 2 := by
  have := h.k2 (sl ((s.cpu k).l "rt") ((s.cpu k).l "hi")) (by rw [b.1]; exact b.2)
  have e2 : sl ((s.cpu k).l "rt") ((s.cpu k).l "hi") / 512 = (s.cpu k).l "rt" := by unfold sl; omega
  rw [e2, b.1, hk1] at this
  rcases this with ⟨_, x⟩ | ⟨x, _⟩
  · exact x
  · omega
have hb := (h.kb _ (by rw [hk2]; decide)).2
have hk3 := (h.cpu k).m13k hp
have nb := (h.cpu k).nb (by omega)
have hne : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e =>
  (h.root_only a.2 (by omega) a.1).2.1 _ (b.1.trans e.symm)
have hj : (s.cpu k).l "rt" * 512 + (s.cpu k).l "hi" ≠ (s.cpu k).l "lf" * 512 + (s.cpu k).l "lo" := by omega
refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "lo") _ rfl b.2 hh.2 hb
  (Or.inr (Or.inr ⟨by simp [heldP, hp], by rw [a.1]; exact a.2, (s.cpu k).l "hi", hh.1, by rw [a.1]; exact b.1⟩))
  (fun _ => Or.inr ⟨hk2, hk3⟩) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

# A slot taken out of a detached index.
def take(pc, x, i, nz, mem, bnd, kf, kind):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
have hh := (h.cpu k).{bnd} hp
have hb := (h.cpu k).hb _ hm
have hk1 := (h.cpu k).{kf} (by omega)
have hk2 := h.k2 (sl ((s.cpu k).l "{x}") ((s.cpu k).l "{i}"))
have e2 : sl ((s.cpu k).l "{x}") ((s.cpu k).l "{i}") / 512 = (s.cpu k).l "{x}" := by unfold sl; omega
rw [e2, hk1] at hk2
have hkb := h.kb (s.g "slot" (sl ((s.cpu k).l "{x}") ((s.cpu k).l "{i}")))
refine Inv.slotw h k _ ((s.cpu k).l "{x}") ((s.cpu k).l "{i}") 0 rfl hx hh hb (Or.inl hm)
  (fun e => absurd rfl e) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

take(131, "rt", "hi", "t1", "mem_rt", "t3", "t1k", 1)
take(135, "lf", "lo", "t6", "mem_lf", "t8", "t6k", 2)

# The charge: one page more, below the limit; one page less.
custom(82)('''
step_simp hp prog_eq
have htf := (h.cpu k).tf0 (by omega)
have hlim := (h.cpu k).lim (by omega)
have hul := (h.cpu k).ul hp
simp only [htf] at hlim ⊢
by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
· simp only [hc, ite_true]
  refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
  · ecl hp
  · hF0 hp
  · simp [chg, chgP, decP, hp, upd_apply]; omega
· simp only [hc, ite_false]
  mq hp''')

custom(100, 103, 140, 143)('''
step_simp hp prog_eq
have htf := (h.cpu k).tf0 (by omega)
simp only [htf]
have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
have hlm := h.lm
by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
· simp only [hc, ite_true]
  rw [hc] at hpos hlm
  refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
  · ecl hp
  · hF0 hp
  · simp [chg, chgP, decP, hp, upd_apply]; omega
· simp only [hc, ite_false]
  mq hp''')
