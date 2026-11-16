# Copyright 2026 Pebblebed Management Company, LLC.
# The tables of files/walk_regen.py, by pc of files/walk.lean's
# `progL` (python3 files/walk_regen.py listing): RANGES, the predicate
# at each pc (inclusive ranges; a pc in none has False); ENTRIES, the
# readers' first pcs, stepped by files/alone.lean; CUSTOM, the steps
# the default tactics do not close, each the tactic after `wopen'`:
# `hJ` is the predicate at the pc, the goal is the predicate after the
# instruction, and `@J` stands for the `jp` lemmas of the pcs it can
# go to.

A = "E K G l P C N En"
RANGES = [
    (0, 0, "I0 K l"),
    (1, 1, "I0 K l ∧ l \"wfd\" = 0"),
    (2, 2, "I0 K l ∧ l \"wfd\" = 0 ∧ l \"wfdir\" = 0"),
    (3, 3, "I0 K l ∧ l \"wfd\" = 0 ∧ l \"wfdir\" = 0 ∧ l \"wfr\" = 0"),
    (4, 4, "I0 K l ∧ l \"wfd\" = 0 ∧ l \"wfdir\" = 0 ∧ l \"wfr\" = 0 ∧ l \"wfl\" = 0"),
    (5, 5, "I0 K l ∧ l \"wfd\" = 0 ∧ l \"wfdir\" = 0 ∧ l \"wfr\" = 0 ∧ l \"wfl\" = 0 ∧ l \"cur\" = K.start"),
    (6, 6, "Be E K G l"),
    (22, 22, "B18 E K G l P"),
    (23, 33, "B19 E K G l P"),
    (34, 34, "B19 E K G l P ∧ l \"cur\" = K.root"),
    (35, 36, "H31 E K G l P"),
    (84, 84, f"K80 {A}"),
    (85, 85, "Ek E K G l"),
    (86, 86, "Ek E K G l ∧ G.stk = []"),
    (87, 87, "Ek E K G l ∧ G.stk = [] ∧ l \"lnk\" = 0"),
    (88, 88, "Ek E K G l ∧ G.stk ≠ []"),
    (89, 94, "Ep1 E K G l"),
    (95, 95, "Ep1 E K G l ∧ pair (l \"sq\") (l \"lnk\") = l \"wfl\""),
    (96, 96, "E96 E K G l"),
    (97, 102, "Eq1 E K G l"),
    (103, 103, "Eq1 E K G l ∧ pair (l \"sq\") (l \"pp\") = l \"wfr\""),
    (104, 104, "Eq2 E K G l"),
    (105, 105, "H31 E K G l P ∧ l \"lnk\" ≠ 0"),
    (106, 106, "E106 E K G l P"),
    (107, 107, "Ek E K G l ∧ G.stk = []"),
    (108, 108, "Ek E K G l ∧ G.stk = [] ∧ l \"pd\" = E.g0 \"isdir\" G.cur"),
    (109, 109, "Fx K l ∧ l \"cur\" = G.cur ∧ K.A = .error .notdir"),
    (110, 110, "Fx K l ∧ l \"cur\" = G.cur ∧ K.A = .error .notdir ∧ l \"nd\" = 1"),
    (111, 111, "Fx K l ∧ l \"cur\" = G.cur ∧ K.A = .ok G.cur"),
    (112, 112, "E112 K G l"),
    (113, 122, "Fx K l ∧ K.A = .error .notdir"),
    (123, 123, "Fx K l ∧ K.A = .error .notdir ∧ l \"r\" = 20"),
    (125, 125, "Fx K l ∧ l \"cur\" = G.cur ∧ K.A = .ok G.cur"),
    (126, 126, "Fx K l ∧ l \"w\" = G.cur ∧ K.A = .ok G.cur"),
    (127, 127, "Fx K l ∧ l \"w\" = G.cur ∧ K.A = .ok G.cur ∧ l \"r\" = 0"),
    (129, 138, "H31 E K G l P"),
    (139, 139, f"K80 {A} ∧ l \"wk\" ≠ 0"),
    (140, 149, "Fx K l ∧ K.A = .error .toolong"),
    (150, 150, "Fx K l ∧ K.A = .error .toolong ∧ l \"r\" = 36"),
    (152, 152, f"K80 {A} ∧ l \"wk\" ≠ 0 ∧ l \"wk\" ≠ 1"),
    (153, 162, "Fx K l ∧ K.A = .error .notdir"),
    (163, 163, "Fx K l ∧ K.A = .error .notdir ∧ l \"r\" = 20"),
    (165, 165, f"Sp {A}"),
    (166, 167, f"Sp {A} ∧ l \"dir\" = G.cur"),
    (168, 168, f"Sc {A} ∧ l \"dir\" = G.cur"),
    (169, 169, f"Sc {A} ∧ l \"dir\" = G.cur ∧ l \"name\" = G.p"),
    (170, 170, f"Sn {A} ∧ l \"dir\" = G.cur"),
    (196, 196, f"Sn {A} ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G"),
    (197, 206, f"Sc {A} ∧ E.g0 \"isdir\" G.cur = 0"),
    (207, 207, f"Sc {A} ∧ E.g0 \"isdir\" G.cur = 0 ∧ l \"r\" = 20"),
    (209, 209, f"Sn {A} ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G ∧ l \"sk\" ≠ 0"),
    (210, 210, f"Sc {A} ∧ l \"dir\" = G.cur ∧ ST E K G = .ok G.cur"),
    (211, 211, f"Sc {A} ∧ l \"w\" = G.cur ∧ ST E K G = .ok G.cur"),
    (212, 212, f"Sc {A} ∧ l \"w\" = G.cur ∧ ST E K G = .ok G.cur ∧ l \"r\" = 0"),
    (214, 214, f"Sn {A} ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G ∧ l \"sk\" ≠ 0 ∧ l \"sk\" ≠ 1"),
    (215, 215, f"Uc {A} ∧ l \"dir\" = G.cur"),
    (222, 222, f"Uc {A} ∧ ((l \"dir\" = G.cur ∧ l \"m\" = E.ra G.cur) ∨ (l \"dir\" = Dd E G ∧ l \"m\" = 0))"),
    (223, 223, f"U161 {A}"),
    (224, 227, f"U161 {A} ∧ l \"x\" = E.g0 \"mcov\" (l \"m\")"),
    (228, 228, f"U161 {A} ∧ l \"c\" = E.g0 \"mcov\" (l \"m\")"),
    (229, 238, f"U161 {A} ∧ l \"c\" = E.g0 \"mcov\" (l \"m\") ∧ l \"c\" ≠ 0"),
    (239, 239, f"Uc {A} ∧ l \"dir\" = Dd E G ∧ E.ra (Dd E G) = 0"),
    (246, 246, f"Uc {A} ∧ l \"dir\" = Dd E G ∧ l \"m\" = 0"),
    (247, 247, f"U161 {A} ∧ l \"c\" = E.g0 \"mcov\" (l \"m\") ∧ l \"c\" = 0"),
    (248, 248, f"Uc {A} ∧ l \"dir\" = Dd E G ∧ l \"m\" = 0"),
    (249, 249, f"Uc {A} ∧ l \"dir\" = Dd E G"),
    (250, 250, f"Lc {A} ∧ l \"dir\" = Dd E G"),
    (283, 283, f"L183 {A}"),
    (284, 285, f"L183 {A} ∧ l \"w\" ≠ 0"),
    (286, 286, f"L183 {A} ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0"),
    (287, 287, f"L183 {A} ∧ l \"w\" = 0"),
    (288, 297, f"L183 {A} ∧ ((l \"w\" ≠ 0 ∧ l \"r\" = 0) ∨ (l \"w\" = 0 ∧ l \"r\" = 2))"),
    (298, 298, f"L183 {A} ∧ l \"w\" = 0 ∧ l \"r\" = 2"),
    (300, 300, f"L183 {A} ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0"),
    (301, 301, f"L183 {A} ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0 ∧ l \"v\" = l \"w\""),
    (312, 312, f"M201 {A}"),
    (313, 313, f"M201 {A} ∧ l \"m\" ≠ 0"),
    (314, 317, f"M201 {A} ∧ l \"m\" ≠ 0 ∧ l \"x\" = E.g0 \"mroot\" (l \"m\")"),
    (318, 318, f"M201 {A} ∧ l \"m\" ≠ 0 ∧ l \"c\" = E.g0 \"mroot\" (l \"m\")"),
    (319, 328, f"M201 {A} ∧ l \"m\" ≠ 0 ∧ l \"c\" = E.g0 \"mroot\" (l \"m\") ∧ l \"c\" ≠ 0"),
    (329, 331, f"SD {A}"),
    (332, 332, f"SD {A} ∧ l \"nl\" = G.nl"),
    (333, 342, "Fx K l ∧ ∃ e, K.A = .error e ∧ l \"r\" = code e"),
    (344, 344, f"Td {A} ∧ l \"wfdir\" = G.dir"),
    (345, 345, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ l \"pq\" = En"),
    (346, 346, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ l \"pb\" = E.g0 \"pbyte\" (G.p + G.wd.length)"),
    (347, 347, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ SL G = 1"),
    (348, 348, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ l \"sl\" = SL G"),
    (349, 349, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ SL G = 0"),
    (350, 350, f"Td {A} ∧ l \"wfdir\" = G.dir ∧ l \"sl\" = SL G"),
    (351, 351, f"Td {A} ∧ l \"sl\" = SL G ∧ D1 G = 0"),
    (352, 353, f"Td {A} ∧ l \"sl\" = SL G ∧ l \"wfdir\" = D1 G"),
    (354, 354, f"Td {A} ∧ l \"sl\" = SL G ∧ SL G ≠ 0 ∧ D1 G = 0"),
    (355, 356, f"Tl {A}"),
    (357, 357, f"Tl {A} ∧ l \"pl\" = E.g0 \"islnk\" (l \"w\")"),
    (358, 358, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") = 0"),
    (359, 359, f"Tf {A}"),
    (360, 360, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") ≠ 0"),
    (361, 361, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") ≠ 0 ∧ l \"wk\" ≠ 3"),
    (362, 362, f"Tf {A}"),
    (363, 363, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") ≠ 0 ∧ l \"wk\" = 3"),
    (364, 364, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") ≠ 0 ∧ followsAt K.follow G.rem G.texts"),
    (365, 365, f"Tf {A}"),
    (366, 366, f"Tl {A} ∧ E.g0 \"islnk\" (l \"w\") ≠ 0 ∧ ¬ followsAt K.follow G.rem G.texts"),
    (367, 367, f"Tf {A}"),
    (368, 368, f"Te {A} ∧ l \"nl\" = G.nl"),
    (369, 369, f"Te {A} ∧ l \"nl\" = G.nl + 1"),
    (370, 388, "Fx K l ∧ K.A = .error .loop"),
    (389, 389, "Fx K l ∧ K.A = .error .loop ∧ l \"r\" = 40"),
    (391, 391, f"Te {A} ∧ l \"nl\" = G.nl + 1 ∧ G.nl < 40"),
    (393, 393, f"Te {A} ∧ l \"nl\" = G.nl + 1 ∧ G.nl < 40"),
    (394, 394, "Pq0 E K G l"),
    (395, 395, "Pq1 E K G l"),
    (396, 396, "Pq2 E K G l"),
    (397, 397, "Pr E K G l"),
    (398, 398, "Be E K G l"),
    (414, 414, "B18 E K G l P"),
    (415, 425, "B19 E K G l P"),
    (426, 426, "B19 E K G l P ∧ l \"cur\" = K.root"),
    (427, 427, "H31 E K G l P"),
    (428, 437, "N1 E K G l P"),
    (438, 438, "H31 E K G l P"),
    (439, 464, "Fx K l ∧ Post K l"),
]

ENTRIES = [6, 36, 170, 215, 239, 250, 301, 398]


def jmp(body, G="G"):
    return f"exact ⟨{G}, by simp only [@J]; exact {body}⟩"

def br(t, f):
    """A branch: the tactic when the condition holds, and when not; `h` is the condition."""
    return f"split\n  · rename_i h; wcond h; {t}\n  · rename_i h; wcond h; {f}"

DEF = "exact ⟨G, by wclose' [@J]⟩"
G0 = "⟨K.start, K.s, K.path, [], 0, 0⟩"
GB = "⟨G.cur, skip G.rem, g \"ws_p\" K.X, G.stk, G.nl, G.dir⟩"
GR = "⟨K.root, skip G.rem, g \"ws_p\" K.X, G.stk, G.nl, G.dir⟩"
PERR = jmp("⟨hJ.1, post_err hJ.2.1 (by simpa [code] using hJ.2.2)⟩")
HX = "have hx : c.l \"ws\" = K.X := "

def setl(parts):
    """A step whose facts are given part by part."""
    return "refine ⟨G, ?_⟩; simp only [@J]\n  exact " + parts

CUSTOM.update({
    5: f"refine ⟨{G0}, ?_⟩; simp only [@J]; exact be_init hS hA hJ",
    22: br(jmp("b18_abs hJ h"), jmp("b18_head hJ h", GB)),
    34: jmp("b30_head hJ.1 hJ.2", GR),
    84: br(jmp("k80_end hJ h"), jmp("⟨hJ, h⟩")),
    85: br(jmp("⟨hJ, ek_empty hJ h⟩"), jmp("⟨hJ, ek_open hJ h⟩")),
    87: jmp(".inl hJ"),
    88: jmp("ep1_dec hJ.1 hJ.2"),
    91: br(jmp("hJ"), jmp("⟨hJ, h⟩")),
    95: jmp("pop_link hJ.1 hJ.2"),
    96: br(jmp("e96_open hJ h"), jmp("e96_none hJ h _")),
    99: br(jmp("hJ"), jmp("⟨hJ, h⟩")),
    103: jmp("pop_rest hJ.1 hJ.2"),
    104: (HX + "hJ.1.1.2.2.1\n  have := pop_head hJ\n  refine ⟨popG G, ?_⟩; simp only [@J]\n"
          "  simpa [Store.set_def, Ref.eval, Ref.at, Expr.eval, hx] using this"),
    105: jmp(".inr hJ"),
    106: br(jmp("e106_none hJ h"), jmp("e106_open hJ h")),
    108: br(jmp("⟨ek_fx hJ.1, ek_cur hJ.1, fin_notdir hJ.1 hJ.2.1 hJ.2.2 h⟩"),
            jmp("⟨ek_fx hJ.1, ek_cur hJ.1, fin_ok hJ.1 hJ.2.1 hJ.2.2 h⟩")),
    110: jmp("⟨hJ.1, hJ.2.1, .inl ⟨by rw [hJ.2.2.2]; decide, hJ.2.2.1⟩⟩"),
    111: setl("⟨by simpa [upd_apply, Fx] using hJ.1, by simpa [upd_apply] using hJ.2.1, "
              ".inr ⟨by simp [upd_apply, Expr.eval], hJ.2.2⟩⟩"),
    112: br(jmp("⟨hJ.1, (hJ.2.2.resolve_right (fun x => h x.1)).2⟩"),
            jmp("⟨hJ.1, hJ.2.1, (hJ.2.2.resolve_left (fun x => x.1 h)).2⟩")),
    123: PERR,
    127: jmp("⟨hJ.1, post_ok hJ.2.2.1 hJ.2.2.2 hJ.2.1⟩"),
    139: br(jmp("⟨k80_fx hJ.1, k80_long hJ.1 h⟩"), jmp("⟨hJ.1, hJ.2, h⟩")),
    150: PERR,
    152: br(jmp("⟨k80_fx hJ.1, k80_notdir hJ.1 h⟩"), jmp("k80_step hJ.1 hJ.2.1 hJ.2.2 h")),
    163: PERR,
    167: jmp("⟨sp_sc hJ.1, by simpa [upd_apply] using hJ.2⟩"),
    168: (HX + "(sc_fx hJ.1).2.2.1\n  have hC : g \"ws_comp\" K.X = G.p := (sc_s0 hJ.1).2.2.2.1\n  "
          + setl("⟨sc_upd hJ.1 \"name\" _ (by decide), by simpa [upd_apply] using hJ.2, "
                 "by simp [upd_apply, Ref.eval, Ref.at, Expr.eval, hx, hC]⟩")),
    169: (HX + "(sc_fx hJ.1).2.2.1\n  have hN : g \"ws_len\" K.X = G.wd.length := (sc_s0 hJ.1).2.2.2.2.1\n  "
          + setl("⟨⟨sc_upd hJ.1 \"len\" _ (by decide), by simpa [upd_apply] using hJ.2.2, "
                 "by simp [upd_apply, Ref.eval, Ref.at, Expr.eval, hx, hN]⟩, by simpa [upd_apply] using hJ.2.1⟩")),
    # the step, as it was before links (PLAN.md, F4e: the pcs moved)
    196: br(jmp("⟨hJ.1.1, sk_zero (by rw [← hJ.2.2]; exact h)⟩"), DEF),
    207: jmp("sd_notdir hJ.1 hJ.2.1 hJ.2.2"),
    209: br(jmp("⟨hJ.1.1, hJ.2.1, sk_one (by rw [← hJ.2.2.1]; exact h)⟩"),
            jmp("⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, h⟩")),
    212: jmp("sd_ok hJ.1 (by rw [hJ.2.1]; exact hJ.2.2.1) hJ.2.2.2"),
    214: br(jmp("⟨⟨hJ.1, sk_two (by rw [← hJ.2.2.1]; exact h)⟩, hJ.2.1⟩"),
            "have h3 := sk_three (by rw [← hJ.2.2.1]; exact hJ.2.2.2.1) (by rw [← hJ.2.2.1]; exact hJ.2.2.2.2) "
            "(by rw [← hJ.2.2.1]; exact h)\n    "
            + jmp("⟨⟨hJ.1, h3.1, h3.2.1, fun e => h3.2.2 e.1⟩, by rw [hJ.2.1, dd_name h3.2.2]⟩")),
    222: br("have hd : c.l \"dir\" = G.cur ∧ c.l \"m\" = E.ra G.cur := by\n      rcases hJ.2 with h' | h'\n"
            "      · exact h'\n      · exact absurd h'.2 h\n    " + jmp("⟨hJ.1, hd.1, hd.2, h⟩"),
            jmp("⟨hJ.1, u160_out hJ.2 h⟩")),
    228: br(jmp("⟨hJ.1, hJ.2, h⟩"), jmp("⟨hJ.1, hJ.2, h⟩")),
    238: ("have hm := hJ.1.2.2.1\n  have hc := hJ.2.1\n  have hc0 := hJ.2.2\n  rw [hm] at hc; rw [hc] at hc0\n"
          "  have h1 := dd_up (E := E) hJ.1.1.2.2.1 (by rw [← hm]; exact hJ.1.2.2.2) hc0\n"
          "  have h2 := up_flat hB (by rw [← hm]; exact hJ.1.2.2.2) hc0\n"
          "  refine ⟨G, ?_⟩; simp only [@J]\n"
          "  exact ⟨uc_upd hJ.1.1 \"dir\" _ (by decide), by simp [upd_apply, Expr.eval, hc, h1], "
          "by rw [h1]; exact h2⟩"),
    247: ("have hm := hJ.1.2.2.1\n  have hc := hJ.2.1\n  rw [hJ.2.2, hm] at hc\n"
          "  have h1 := dd_none (E := E) (G := G) hc.symm\n"
          "  refine ⟨G, ?_⟩; simp only [@J]\n"
          "  exact ⟨uc_upd hJ.1.1 \"m\" _ (by decide), by rw [h1]; simpa [upd_apply] using hJ.1.2.1, "
          "by simp [upd_apply, Expr.eval]⟩"),
    249: ("have h1 : G.wd ≠ DOT := by rw [hJ.1.2.2.1]; decide\n"
          "  " + jmp("⟨⟨hJ.1.1, hJ.1.2.1, h1, fun e => hJ.1.2.2.2 e.2⟩, hJ.2⟩")),
    285: setl("⟨l183_upd hJ.1 \"r\" _ (by decide) (by decide), by simpa [upd_apply] using hJ.2, "
              "by simp [upd_apply, Expr.eval]⟩"),
    286: jmp("⟨hJ.1, .inl hJ.2⟩"),
    287: setl("⟨l183_upd hJ.1 \"r\" _ (by decide) (by decide), "
              ".inr ⟨by simpa [upd_apply] using hJ.2, by simp [upd_apply, Expr.eval]⟩⟩"),
    297: br(jmp("⟨hJ.1, hJ.2.resolve_left (fun h' => h h'.2)⟩"),
            jmp("⟨hJ.1, hJ.2.resolve_right (fun h' => by have := h'.2; omega)⟩")),
    298: jmp("⟨hJ.1.1.1.1, .inr ⟨.fs 2, l183_fail hJ.1 hJ.2.1, by simp [code, hJ.2.2], by omega⟩⟩"),
    312: br(DEF, jmp("m201_none hJ h")),
    318: br(jmp("⟨hJ.1, hJ.2.1, hJ.2.2, h⟩"), jmp("m201_zero hJ.1 (by rw [← hJ.2.2]; exact h)")),
    328: ("have h1 := m201_cross hJ.1 hJ.2.1 (by rw [← hJ.2.2.1]; exact hJ.2.2.2)\n"
          "  rw [← hJ.2.2.1] at h1\n  have h2 := hJ.1.1\n  have h3 := hJ.1.2.1\n  "
          + setl("⟨sc_upd h2 \"w\" _ (by decide), .inl ⟨by simpa [upd_apply, Expr.eval] using h1, "
                 "by simpa [upd_apply] using h3⟩⟩")),
    # after the step
    331: jmp("sd_nl hJ"),
    332: br(jmp("⟨sd_fx hJ.1, sd_err hJ.1 h⟩"), jmp("sd_t hJ.1 h hJ.2")),
    342: "obtain ⟨e, he, hr⟩ := hJ.2\n  " + jmp("⟨hJ.1, post_err he hr⟩"),
    344: (HX + "(hd_fx hJ.1.1).2.2.1\n  "
          + setl("⟨td_upd hJ.1 \"pq\" _ (by decide), by simpa [upd_apply] using hJ.2, "
                 "by simp [upd_apply, Ref.eval, Ref.at, Expr.eval, hx]⟩")),
    345: ("have hE := hJ.1.2.1.2.2.2.2.2.1\n  "
          + setl("⟨td_upd hJ.1 \"pb\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
                 "by simp [upd_apply, Ref.eval, Ref.at, Expr.eval, hJ.2.2, hE, hro.1]⟩")),
    346: br(jmp("⟨hJ.1, hJ.2.1, sl_one hJ.1 h.1 (by rw [← hJ.2.2]; exact h.2)⟩"),
            jmp("⟨hJ.1, hJ.2.1, sl_zero hJ.1 (by rw [← hJ.2.2]; exact h)⟩")),
    347: setl("⟨td_upd hJ.1 \"sl\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
              "by simp [upd_apply, Expr.eval, hJ.2.2]⟩"),
    349: setl("⟨td_upd hJ.1 \"sl\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
              "by simp [upd_apply, Expr.eval, hJ.2.2]⟩"),
    350: br(jmp("⟨hJ.1, hJ.2.2, d1_zero hJ.1 hJ.2.1 ⟨h.1, of_decide_eq_true h.2⟩⟩"),
            jmp("⟨hJ.1, hJ.2.2, d1_same hJ.1 hJ.2.1 (fun x => h ⟨x.1, decide_eq_true x.2⟩)⟩")),
    351: setl("⟨td_upd hJ.1 \"wfdir\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
              "by simp [upd_apply, Expr.eval, hJ.2.2]⟩"),
    353: br(jmp("⟨hJ.1, hJ.2.1, by rw [← hJ.2.1]; exact h.1, by rw [← hJ.2.2]; exact h.2⟩"),
            jmp("⟨hJ.1, hJ.2.1, da_keep hJ.2.1 hJ.2.2 h⟩")),
    354: setl("⟨td_upd hJ.1 \"wfdir\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
              "by simpa [upd_apply, Expr.eval] using da_set hJ.1 hJ.2.2.1 hJ.2.2.2⟩"),
    356: setl("⟨⟨td_upd hJ.1 \"pl\" _ (by decide), by simpa [upd_apply] using hJ.2.1, "
              "by simpa [upd_apply] using hJ.2.2⟩, by simp [upd_apply, Ref.eval, Ref.at, Expr.eval, ro_islnk hro]⟩"),
    357: br(jmp("⟨hJ.1, by rw [← hJ.2]; exact h⟩"), jmp("⟨hJ.1, by rw [← hJ.2]; exact h⟩")),
    358: jmp("fol_none hJ.1 hJ.2"),
    360: br(jmp("⟨hJ.1, hJ.2, h⟩"), jmp("⟨hJ.1, hJ.2, h⟩")),
    361: jmp("fol_yes hJ.1 hJ.2.1 (fa_more hJ.1 hJ.2.2)"),
    363: br(jmp("⟨hJ.1, hJ.2.1, (fa_iff hJ.1 hJ.2.2).1 h⟩"),
            jmp("⟨hJ.1, hJ.2.1, fun x => h ((fa_iff hJ.1 hJ.2.2).2 x)⟩")),
    364: jmp("fol_yes hJ.1 hJ.2.1 hJ.2.2"),
    366: jmp("fol_no hJ.1 hJ.2.2"),
    367: br(jmp("tf_te hJ h"), jmp("tf_n1 hJ h")),
    368: jmp("te_nl hJ"),
    369: br(jmp("⟨hd_fx hJ.1.1, te_loop hJ.1 hJ.2 (of_decide_eq_true h)⟩"),
            jmp("⟨hJ.1, hJ.2, by have := hJ.2; have h' : ¬ 40 < c.l \"nl\" := of_decide_eq_false h; omega⟩")),
    389: PERR,
    391: ("split\n  · rename_i h; wcond h; exact absurd (of_decide_eq_true h) (te_depth hJ.1 hJ.2.2)\n"
          "  · rename_i h; wcond h; exact ⟨G, by simp only [@J]; exact hJ⟩"),
    393: (HX + "(hd_fx hJ.1.1).2.2.1\n  have := push_open hW hJ.1 hJ.2.1 hJ.2.2\n"
          "  refine ⟨pushG E G (c.l \"w\") (g \"ws_p\" K.X), ?_⟩; simp only [@J]\n"
          "  simpa [Ref.eval, Ref.at, Expr.eval, hx] using this"),
    394: jmp("pq_r hJ"),
    395: jmp("pq_l hJ"),
    396: jmp("pq_d hJ"),
    397: ("have := pr_be hJ\n  refine ⟨G, ?_⟩; simp only [@J]\n"
          "  simpa [Ref.eval, Ref.at, Expr.eval, ro_vlink hro] using this"),
    414: br(jmp("b18_abs hJ h"), jmp("b18_head hJ h", GB)),
    426: jmp("b30_head hJ.1 hJ.2", GR),
    437: jmp("n1_head hJ", "⟨c.l \"w\", G.rest, g \"ws_p\" K.X, G.stk, G.nl, G.da⟩"),
})
