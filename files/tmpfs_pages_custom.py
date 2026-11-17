# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/tmpfs_pages_step.lean written by hand, read by
# files/tmpfs_pages_mkstep.py (`custom(pc, ...)` registers a case's
# text; @P is the pc).

custom(0)("mboot hp")


# The free's loops: a test that ends one, a counter that goes on.
custom(247)('''mbrw hp (intro hj; exact c_t2.2 _ (by omega))''')
custom(251)('''mbrw hp (intro hj; exact c_t7.2 _ (by omega))''')
custom(264)('''mlocw hp (exact ⟨by omega, fun j hj => by
  by_cases e : j = (s.cpu k).l "lo"
  · rw [e]; exact c_t9.2
  · exact c_t7.2 j (by omega)⟩)''')
custom(270)('''mlocw hp (exact ⟨by omega, fun j hj => by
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
  refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
    ?_ ?_ ?_
  · (ecl hp) <;> (first | exact h.fd0 _ hc | skip)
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

unnote(254, "f", "t11", "mem_f", "(h.blank_slots (Or.inr hkd))", "t11k",
       extra='have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "f" := fun e => by\n  have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega\nhave hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by\n  have := (h.cpu k).t6k (by omega); rw [e, hkd] at this; omega\n')
unnote(266, "lf", "t6", "mem_lf", "((h.cpu k).t10 (by omega))", "t6k",
       extra='have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by\n  have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega\n')
unnote(272, "rt", "t1", "mem_rt", "((h.cpu k).t5 (by omega))", "t1k")
unnote(196, "f", "pl4", "mem_f", "(h.blank_slots (Or.inr hkd))", "pl4k")
unnote(219, "f", "c7c", "mem_f", "(h.blank_slots (Or.inr hkd))", "c7k",
       extra='have hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by\n  have := (h.cpu k).c6k (by omega); rw [e, hkd] at this; omega\n')

# The free of a frame in hand.
def free(pc, x, nz, mem, kf, df):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
have hfo := h.held_fown hx hm
have hkd := (h.cpu k).{kf} (by omega)
have hdd := (h.cpu k).{df} hp
refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

free(256, "f", "t11", "mem_f", "t12k", "t12d")
free(268, "lf", "t6", "mem_lf", "t13k", "t13d")
free(274, "rt", "t1", "mem_rt", "t14k", "t14d")
free(198, "f", "pl4", "mem_f", "pl4z", "pl4d")
free(221, "f", "c7c", "mem_f", "c7z", "c7d")


# A frame's ghost bytes forgotten before its free.
def forget(pc, x, nz, mem):
    custom(pc)(f'''
step_simp hp prog_eq
have hx := (h.cpu k).{nz} (by omega)
have hm : (s.cpu k).l "{x}" ∈ heldF (s.cpu k) := {mem} (by omega)
refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')


forget(255, "f", "t11", "mem_f")
forget(267, "lf", "t6", "mem_lf")
forget(273, "rt", "t1", "mem_rt")
forget(197, "f", "pl4", "mem_f")
forget(220, "f", "c7c", "mem_f")

# The root word: a new root in, the whole index out.
custom(56)('''
step_simp hp prog_eq
have e0 := (h.cpu k).m2 (by omega)
have hk1 := (h.cpu k).m3k hp
refine Inv.rootw h k _ _ rfl (by simp [heldP, hp]) (fun _ => hk1) ((h.cpu k).m3s (Or.inr hp)) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

custom(146)('''
step_simp hp prog_eq
have hk1 := h.k1 ((s.cpu k).l "n")
have hkb := h.kb (s.g "proot" ((s.cpu k).l "n"))
refine Inv.rootw h k _ 0 rfl (by simp [heldP, hp]) (fun e => absurd rfl e)
  (fun i hi => h.slot0 _ (by unfold sl; omega)) ?_ ?_ ?_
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
  (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩)) (fun _ => Or.inl ⟨hk1, hk2⟩)
  (zp_slot_leaf h _ _ _ a.2 hh.1 ⟨_, by have := (h.cpu k).nb (by omega); omega, a.1⟩
    (fun e => by rw [e, hk1] at hk2; omega) ((h.cpu k).m8s (Or.inr hp))) ?_ ?_ ?_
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
  (fun _ => Or.inr ⟨hk2, hk3⟩)
  (zp_slot_page h _ _ _ b.2 hh.2 ⟨_, b.1⟩ ((h.cpu k).zd (by omega) ((h.cpu k).m13 (Or.inr hp)))) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

# A slot taken out of a detached index.
def take(pc, x, i, nz, mem, bnd, kf, kind, p1=False):
    P1 = ('''have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
    TailClear (s.g.set "slot" (sl ((s.cpu k).l "''' + x + '''") ((s.cpu k).l "''' + i + '''")) 0) ((s.cpu k).l "n") ((s.cpu k).l "hi")
      ((s.cpu k).l "lo") := fun hl hhi => tc_slot_hand h hx hm hh hhi ((h.cpu k).P1 (by omega) hl hhi)
have hrl2 : ∀ j', j' < 512 → ¬ ((s.cpu k).l "rt" * 512 + j' = (s.cpu k).l "''' + x + '''" * 512 + (s.cpu k).l "''' + i + '''") :=
  fun j' hj' e => by
    have c2 := (h.cpu k).c2 (by omega)
    have nb := (h.cpu k).nb (by omega)
    exact (h.held_only hx hm).1 ((s.cpu k).l "n") (by omega) (by rw [c2.1]; exact (sl_inj hj' hh e).1)
''') if p1 else ""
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
{P1}refine Inv.slotw h k _ ((s.cpu k).l "{x}") ((s.cpu k).l "{i}") 0 rfl hx hh hb (Or.inl hm)
  (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

take(248, "rt", "hi", "t1", "mem_rt", "t3", "t1k", 1)
take(252, "lf", "lo", "t6", "mem_lf", "t8", "t6k", 2)
take(217, "lf", "j", "c6", "mem_lf", "c7a", "c6k", 2, p1=True)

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

custom(100, 103, 200, 203, 223, 226, 258, 261)('''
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

# The cut's clears of slots in the index: the partial leaf's, the
# root's.
custom(194)('''
step_simp hp prog_eq
have a := (h.cpu k).c2 (by omega)
have hb0 := (h.cpu k).cb (by omega)
have b := (h.cpu k).pl1c (by omega)
have hj := (h.cpu k).pl3 hp
have hsb := h.slot_le4 (sl ((s.cpu k).l "lf") ((s.cpu k).l "j"))
have hsb' : s.g "slot" ((s.cpu k).l "lf" * 512 + (s.cpu k).l "j") ≤ 4 := hsb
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
have hrl : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by rw [e, hk2] at hk1; omega
have hjne : ¬ ((s.cpu k).l "rt" * 512 + (s.cpu k).l "hi" = (s.cpu k).l "lf" * 512 + (s.cpu k).l "j") :=
  fun e => hrl (sl_inj hb0 hj e).1
have hk3 : s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j")) ≠ 0 →
    s.g "fkind" (s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j"))) = 3 := fun e => by
  have := h.k2 _ e
  have e2 : sl ((s.cpu k).l "lf") ((s.cpu k).l "j") / 512 = (s.cpu k).l "lf" := by unfold sl; omega
  rw [e2, hk2] at this
  rcases this with ⟨x, _⟩ | ⟨_, x⟩
  · omega
  · exact x
refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "j") 0 rfl b.2 hj hb
  (Or.inr (Or.inr ⟨by simp [heldP, hp], by rw [a.1]; exact a.2, (s.cpu k).l "hi", hb0, by rw [a.1]; exact b.1⟩))
  (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

custom(212)('''
step_simp hp prog_eq
have a := (h.cpu k).c2 (by omega)
have hj := (h.cpu k).c4 hp
have hsb := h.slot_le4 (sl ((s.cpu k).l "rt") ((s.cpu k).l "h"))
have hsb' : s.g "slot" ((s.cpu k).l "rt" * 512 + (s.cpu k).l "h") ≤ 4 := hsb
have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
  have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
  rwa [a.1] at this
have hb := (h.kb _ (by rw [hk1]; decide)).2
have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
    TailClear (s.g.set "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h")) 0) ((s.cpu k).l "n") ((s.cpu k).l "hi")
      ((s.cpu k).l "lo") := fun hl hh => by
  have p2 := (h.cpu k).P2a (by omega)
  have t := tc_slot_root h (m := (s.cpu k).l "n") (hh := (s.cpu k).l "h") (by have := (h.cpu k).nb (by omega); omega)
    (by rw [a.1]; exact a.2) (by simp only [cutFrom, hl, ite_false] at p2; omega) hj ((h.cpu k).P1 (by omega) hl hh)
  rwa [a.1] at t
have hk2' : s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h")) ≠ 0 →
    s.g "fkind" (s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h"))) = 2 := fun e => by
  have := h.k2 _ e
  have e2 : sl ((s.cpu k).l "rt") ((s.cpu k).l "h") / 512 = (s.cpu k).l "rt" := by unfold sl; omega
  rw [e2, hk1] at this
  rcases this with ⟨_, x⟩ | ⟨x, _⟩
  · exact x
  · omega
refine Inv.slotw h k _ ((s.cpu k).l "rt") ((s.cpu k).l "h") 0 rfl a.2 hj hb
  (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩))
  (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
· ecl hp
· intro f hf
  pulls hp
  hcore hp
· hC0 hp''')

# The cut's new root: a leaf emptied, noted a root.
custom(231)('''
step_simp hp prog_eq
have hx := (h.cpu k).c6 (by omega)
have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
have hkd := (h.cpu k).c6k (by omega)
refine Inv.kindw h k _ _ 1 rfl hx hm ((h.cpu k).c8 (Or.inl hp)) ?_ ?_ ?_
· ecl hp
· hF0 hp
· rw [hkd]; simp [chg, chgP, decP, hp]''')

# A leaf moved into the cut's own root, at the slot it had.
custom(234)('''
step_simp hp prog_eq
have hw := (h.cpu k).c9 hp
have hwm : (s.cpu k).l "w" ∈ heldF (s.cpu k) := mem_w (by omega)
have hwk := (h.cpu k).wk (by omega) hw
have hlk := (h.cpu k).c6k (by omega)
have hhh := (h.cpu k).c5 (by omega)
have hb := (h.cpu k).hb _ hwm
have ho := h.held_only hw hwm
have e0 := (h.cpu k).ws (by omega) hw _ (Nat.le_refl _) hhh.1
have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
    TailClear (s.g.set "slot" (sl ((s.cpu k).l "w") ((s.cpu k).l "h")) ((s.cpu k).l "lf")) ((s.cpu k).l "n")
      ((s.cpu k).l "hi") ((s.cpu k).l "lo") := fun hl hhi =>
  tc_slot_hand h hw hwm hhh.1 hhi ((h.cpu k).P1 (by omega) hl hhi)
have hrw : ∀ j', j' < 512 → ¬ ((s.cpu k).l "rt" * 512 + j' = (s.cpu k).l "w" * 512 + (s.cpu k).l "h") :=
  fun j' hj' e => by
    have c2 := (h.cpu k).c2 (by omega)
    have nb := (h.cpu k).nb (by omega)
    exact ho.1 ((s.cpu k).l "n") (by omega) (by rw [c2.1]; exact (sl_inj hj' hhh.1 e).1)
refine Inv.slotw h k _ ((s.cpu k).l "w") ((s.cpu k).l "h") _ rfl hw hhh.1 hb (Or.inl hwm)
  (fun _ => Or.inl ⟨hwk, hlk⟩) (zp_slot_free h _ _ _ hw hhh.1 ho.1 ho.2.1) ?_ ?_ ?_
· ecl hp
· intro f hf
  rw [e0]
  pulls hp
  hcore hp
· hC0 hp''')

# The sizes: the write's raise, the detach's 0, the truncation's.
custom(125)('''
step_simp hp prog_eq
have hw := (h.cpu k).w8 hp
refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) (zpat_mono (by omega) (h.zp _)) ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')

custom(147)('''
step_simp hp prog_eq
have hd := (h.cpu k).dz (Or.inl hp)
refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) (zpat_none h hd) ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')

custom(242)('''
step_simp hp prog_eq
refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) ((h.cpu k).zpn hp) ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')

# The ghost bytes: the write's, raised to its end; the zeroing's, cut.
custom(129)('''
step_simp hp prog_eq
have a := (h.cpu k).w1 (by omega)
have e := (h.cpu k).w2 (by omega)
have h5 := (h.cpu k).w5 (by omega)
have h6 := (h.cpu k).w6 (by omega)
have h9 := (h.cpu k).w9 (by omega)
have ep : pathF s.g ((s.cpu k).l "n") ((s.cpu k).l "hi") ((s.cpu k).l "lo") = (s.cpu k).l "f" := by
  unfold pathF; rw [a.2.2.1, a.2.2.2.2.1, e]
have hz : (s.cpu k).l "f" ≠ 0 := by rw [e]; exact a.2.2.2.2.2.2
have hzp := zp_dirty_page h _ _ _ ((s.cpu k).l "in" + (s.cpu k).l "k") a.1 a.2.1 (by rw [ep]; exact hz)
  (Or.inr (by omega))
rw [ep] at hzp
refine Inv.dirtyw h k _ _ _ rfl hz (Or.inr ⟨by simp [heldP, hp], _, _, a.1, a.2.1, ep⟩) (by omega)
  (fun e0 => absurd (h.slot_fown hz e.symm) (by omega)) hzp ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')

custom(176)('''
step_simp hp prog_eq
have a := (h.cpu k).z172 (by omega)
have b := (h.cpu k).z174 (by omega)
have c := (h.cpu k).z176 hp
have hb0 := (h.cpu k).zb (by omega)
have pp := (h.cpu k).tpp (by omega)
have hzz := (h.cpu k).tzz (by omega)
have hns := ((h.cpu k).tns (by omega)).2 hzz
have hsh := (h.cpu k).tsh (by omega)
have hz4 := (h.cpu k).tz (by omega)
have ep : pathF s.g ((s.cpu k).l "n") ((s.cpu k).l "hi") ((s.cpu k).l "lo") = (s.cpu k).l "f" := by
  unfold pathF; rw [a.1, b.1, c.1]
have hzp := zp_dirty_page h _ _ _ ((s.cpu k).l "z") hb0 pp.2 (by rw [ep]; exact c.2) (Or.inr (by omega))
rw [ep] at hzp
have hpp := pp_dirty_page (s := s) (m := (s.cpu k).l "n") (z := (s.cpu k).l "z") hb0 pp.2 pp.1
rw [ep] at hpp
refine Inv.dirtyw h k _ _ _ rfl c.2 (Or.inr ⟨by simp [heldP, hp], _, _, hb0, pp.2, ep⟩) (by omega)
  (fun e0 => absurd (h.slot_fown c.2 c.1) (by omega)) hzp ?_ ?_ ?_
· ecl hp
· hF0 hp
· hC0 hp''')

# A frame just found free: its slots clear (a new root's and leaf's).
custom(52)('''mbrw hp (intro hi; exact h.blank_slots (Or.inl (c_z1 hc)) _ hi)''')
custom(68)('''mbrw hp (intro hi; exact h.blank_slots (Or.inl (c_z2 hc)) _ hi)''')

# --- the truncation's arrivals: what a branch or a step first has ---

custom(160)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | exact zpat_mono (sz := s.g "psize" ((s.cpu k).l "n")) (sz' := (s.cpu k).l "ns") (by omega) (h.zp _) | exact zpat_mono (sz := s.g "psize" ((s.cpu k).l "n")) (sz' := (s.cpu k).l "ns") (by omega) (h.zp _) _)""")
custom(169)("""mbrw hp (first | exact of_decide_eq_true hc.1 | (refine pp_none ?_; intro a b ha hb e; exfalso; rcases Nat.lt_or_ge ((s.cpu k).l "hi") 512 with hh3 | hh3 <;> first | (have := hc (decide_eq_true hh3); simp [c_tpp.2] at this) | omega))""")
custom(171)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); exact pp_none (fun a b ha hb e => Classical.byContradiction (fun hne => (h.path_links (m := (s.cpu k).l "n") ha hb hne).1 (by omega))))""")
custom(173)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); refine pp_none (fun a b ha hb e => ?_); obtain ⟨ea, eb⟩ := pp_at hb c_tpp.2 e c_tpp.1; subst ea; subst eb; unfold pathF; rw [c_z172.1, ← c_z173, show (s.cpu k).l "lf" = 0 by omega]; exact h.slot0 _ (by first | omega | (unfold sl; omega)))""")
custom(175)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); refine pp_none (fun a b ha hb e => ?_); obtain ⟨ea, eb⟩ := pp_at hb c_tpp.2 e c_tpp.1; subst ea; subst eb; unfold pathF; rw [c_z172.1, c_z174.1, ← c_z175]; omega)""")
custom(185)("""mbrw hp (first | exact of_decide_eq_true hc.1 | (intro hh3; exfalso; have := hc (decide_eq_true hh3); simp [c_tlo] at this) | (exfalso; have := hc (decide_eq_true ‹_›); simp [c_tlo] at this))""")
custom(187)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); have er : s.g "proot" ((s.cpu k).l "n") = 0 := (by omega); first | exact rc_noroot h er | (intro hh3; exact tc_noroot h hh3 er))""")
custom(189)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); simp only [cutFrom] at *; split <;> refine ⟨by omega, by omega, fun j h1 h2 => absurd h2 (by omega)⟩)""")
custom(210)("""mlocw hp (simp only [cutFrom] at *; split <;> refine ⟨by omega, by omega, fun j h1 h2 => absurd h2 (by omega)⟩)""")
custom(191)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro _ i h1 h2; show pathF s.g _ _ _ = 0; unfold pathF; rw [c_c2.1, ← c_pl1b, show (s.cpu k).l "lf" = 0 by omega]; exact h.slot0 _ (by first | omega | (unfold sl; omega)))""")
custom(192)("""mlocw hp (exact ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega)⟩)""")
custom(193)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro _ i h1 h2; show pathF s.g _ _ _ = 0; unfold pathF; rw [c_c2.1, c_pl1c.1]; exact c_pl2.2.2 i h1 (by omega))""")
custom(206)("""mlocw hp (exact ⟨by omega, by omega, fun i h1 h2 => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_pl3b.2) else c_pl2.2.2 i h1 (by omega)⟩)""")
custom(211)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro j h1 h2; show s.g "slot" _ = 0; rw [c_c2.1]; exact c_P2a.2.2 j h1 (by omega))""")
custom(213)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))""")
custom(216)("""mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro hi; exact c_c7.2 _ (by omega)) | (intro i hi; exact c_c7.2 i (by omega)))""")
custom(229)("""mlocw hp (exact ⟨by omega, fun i hi => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_c7b.2) else c_c7.2 i (by omega)⟩)""")
custom(233)("""mlocw hp (first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))""")
custom(236)("""mlocw hp (simp only [cutFrom, upd_apply, String.reduceEq, ite_false] at *; first | exact ⟨by omega, by omega, fun j h1 h2 => if e : j = (s.cpu k).l "h" then (by rw [e]; exact c_c5.2) else c_P2a.2.2 j h1 (by omega)⟩ | (intro j h1 h2; exact c_ws2 ‹_› j (by omega) h2) | exact c_ws2 ‹_› _ (by omega) ‹_›)""")
custom(240)("""mlocw hp (simp only [cutFrom] at *; first | exact c_P2b ‹_› | exact c_P1 ‹_› ‹_›)""")
custom(241)("""mlocw hp (first | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz _)""")

# The cut's clauses across its stores, by the store's kind (read by
# tmpfs_pages_mkstep.py: each is tried on what `ecl` leaves).
_p1 = "(intro hh3; exact hP1' ‹_› hh3)"
_side = ['exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)',
         '(intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3))']
_dirty = ['exact pp_dirty_zero (c_zz ‹_›)', '(intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3))']
_clr = 'exact pp_slot_clear h (by first | omega | (unfold sl; omega)) (c_zz ‹_›)'


def _p2a(fact):
    return ('(refine ⟨c_P2a.1, c_P2a.2.1, fun j h1 h2 => ?_⟩; simp only [' + fact +
            ', ite_false]; exact c_P2a.2.2 j h1 h2)')


ZZ = {p: _side for p in (196, 198, 200, 203, 219, 221, 223, 226, 231)}
ZZ.update({p: _dirty for p in (197, 220)})
ZZ[194] = [_clr, '(simp only [hjne, ite_false]; exact c_pl1c)', 'exact hk3 ‹_›']
ZZ[212] = [_clr, _p1, _p2a('show ¬ ((s.cpu k).l "rt" * 512 + j = (s.cpu k).l "rt" * 512 + (s.cpu k).l "h") by omega'),
           "exact hk2' ‹_›"]
ZZ[217] = [_clr, _p1, _p2a('hrl2 j (by omega)')]
ZZ[234] = ['exact pp_slot_free h hw hhh.1 ho.1 ho.2.1 (c_zz ‹_›)', _p1, _p2a('hrw j (by omega)'),
           '(simp only [hrw _ c_c5.1, ite_false]; exact c_c5)',
           '(intro j h1 h2; simp only [show ¬ ((s.cpu k).l "w" * 512 + j = (s.cpu k).l "w" * 512 + (s.cpu k).l "h") by omega, ite_false]; exact c_ws hw j (by omega) h2)']
ZZ[176] = ['exact hpp']
