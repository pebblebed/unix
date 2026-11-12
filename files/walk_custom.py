# Copyright 2026 Pebblebed Management Company, LLC.
# The steps of files/walk_own.lean that the default tactics do not close,
# by pc: read by files/walk_regen.py. Each is the tactic after `wopen`:
# `hJ` is the predicate at the pc, the goal is the predicate after the
# instruction.

def jmp(body, G="G"):
    return f"exact ⟨{G}, by simp only [Jp]; exact {body}⟩"

def br(t, f):
    """A branch: the tactic when the condition holds, and when not; `h` is the condition."""
    return f"split\n  · rename_i h; wcond h; {t}\n  · rename_i h; wcond h; {f}"

DEF = "exact ⟨G, by wclose⟩"

def choose(hv, bound):
    return (f"have hv : {hv}\n  have hlt := {bound}\n  subst hv\n  refine ⟨G, ?_⟩; wclose")

CUSTOM.update({
    18: br(DEF, jmp("b18_head hA hJ h", "⟨K.start, skip K.s, g \"ws_p\" K.X⟩")),
    30: jmp("b30_head hA hJ.1 hJ.2", "⟨K.root, skip K.s, g \"ws_p\" K.X⟩"),
    80: br(jmp("⟨hJ.1, hJ.2.1, k80_end hJ h⟩"), DEF),
    83: jmp("⟨hJ.1, post_ok hJ.2.2.1 hJ.2.2.2 hJ.2.1⟩"),
    85: br(jmp("⟨hJ.1.1, k80_long hJ.1 h⟩"), jmp("⟨hJ.1, hJ.2, h⟩")),
    96: jmp("⟨hJ.1, post_err hJ.2.1 (by simpa [code] using hJ.2.2)⟩"),
    98: br(jmp("⟨hJ.1.1, k80_notdir hJ.1 h⟩"), jmp("k80_step hJ.1 hJ.2.1 hJ.2.2 h")),
    109: jmp("⟨hJ.1, post_err hJ.2.1 (by simpa [code] using hJ.2.2)⟩"),
    111: ("have hx : c.l \"ws\" = K.X := hJ.1.1.2.2.2.1\n"
          "  have hC : g \"ws_comp\" K.X = G.p := hJ.1.2.2.2.2.2.1\n"
          "  refine ⟨G, ?_⟩; simp only [Jp]\n  refine ⟨?_, ?_, ?_⟩\n"
          "  · simpa [upd_apply, Sc, Fx] using hJ.1\n  · simpa [upd_apply] using hJ.2\n"
          "  · simp [upd_apply, Ref.eval, Expr.eval, hx, hC]"),
    112: ("have hx : c.l \"ws\" = K.X := hJ.1.1.2.2.2.1\n"
          "  have hN : g \"ws_len\" K.X = G.wd.length := hJ.1.2.2.2.2.2.2.1\n"
          "  refine ⟨G, ?_⟩; simp only [Jp]\n  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩\n"
          "  · simpa [upd_apply, Sc, Fx] using hJ.1\n  · simpa [upd_apply] using hJ.2.2\n"
          "  · simp [upd_apply, Ref.eval, Expr.eval, hx, hN]\n  · simpa [upd_apply] using hJ.2.1"),
    140: br(jmp("⟨hJ.1.1, sk_zero (by rw [← hJ.2.2]; exact h)⟩"), DEF),
    151: jmp("sd_notdir hJ.1 hJ.2.1 hJ.2.2"),
    153: br(jmp("⟨hJ.1.1, hJ.2.1, sk_one (by rw [← hJ.2.2.1]; exact h)⟩"),
            jmp("⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, h⟩")),
    156: jmp("sd_ok hJ.1 (by rw [hJ.2.1]; exact hJ.2.2.1) hJ.2.2.2"),
    158: br(jmp("⟨⟨hJ.1, sk_two (by rw [← hJ.2.2.1]; exact h)⟩, hJ.2.1⟩"),
            "have h3 := sk_three (by rw [← hJ.2.2.1]; exact hJ.2.2.2.1) (by rw [← hJ.2.2.1]; exact hJ.2.2.2.2) "
            "(by rw [← hJ.2.2.1]; exact h)\n    "
            + jmp("⟨⟨hJ.1, h3.1, h3.2.1, fun e => h3.2.2 e.1⟩, by rw [hJ.2.1, dd_name h3.2.2]⟩")),
    159: choose("v = E.ra G.cur := by rw [hf.1 (Or.inl hpc), hJ.2]", "hR.2.1 G.cur"),
    160: br("have hd : c.l \"dir\" = G.cur ∧ c.l \"m\" = E.ra G.cur := by\n      rcases hJ.2 with h' | h'\n      · exact h'\n      · exact absurd h'.2 h\n    "
            + jmp("⟨hJ.1, hd.1, hd.2, h⟩"),
            jmp("⟨hJ.1, u160_out hJ.2 h⟩")),
    176: ("have hm := hJ.1.2.2.1\n  have hc := hJ.2.1\n  have hc0 := hJ.2.2\n  rw [hm] at hc; rw [hc] at hc0\n"
          "  have h1 := dd_up (E := E) hJ.1.1.2.2.1 (by rw [← hm]; exact hJ.1.2.2.2) hc0\n"
          "  have h2 := up_flat hB (by rw [← hm]; exact hJ.1.2.2.2) hc0\n"
          "  refine ⟨G, ?_⟩; simp only [Jp]\n"
          "  refine ⟨?_, by simp [upd_apply, Expr.eval, hc, h1], by rw [h1]; exact h2⟩\n"
          "  have := hJ.1.1; simp_all [upd_apply, Uc, Sn, Sc, Fx]"),
    177: "have hv : v = 0 := by rw [hf.1 (Or.inr hpc), hJ.2.1, hJ.2.2]\n  subst hv\n  refine ⟨G, ?_⟩; wclose",
    179: ("have hm := hJ.1.2.2.1\n  have hc := hJ.2.1\n  rw [hJ.2.2, hm] at hc\n"
          "  have h1 := dd_none (E := E) (G := G) hc.symm\n  refine ⟨G, ?_⟩; wclose"),
    181: ("have h1 : G.wd ≠ DOT := by rw [hJ.1.2.2.1]; decide\n"
          "  " + jmp("⟨⟨hJ.1.1, hJ.1.2.1, h1, fun e => hJ.1.2.2.2 e.2⟩, hJ.2⟩")),
    182: choose("v = E.lk (Dd E G) G.wd := by rw [hf.2.1 hpc, hJ.2, hJ.1.1.2.1, hJ.1.1.2.2, bytes_wd hro hJ.1.1.1.2.1]",
                "hR.1 (Dd E G) G.wd"),
    185: ("refine ⟨G, ?_⟩; simp only [Jp]\n"
          "  exact ⟨by simpa [upd_apply, L183, Lc, Sn, Sc, Fx] using hJ.1, by simpa [upd_apply] using hJ.2, "
          "by simp [upd_apply, Expr.eval]⟩"),
    186: jmp("⟨hJ.1, .inl hJ.2⟩"),
    187: ("refine ⟨G, ?_⟩; simp only [Jp]\n"
          "  exact ⟨by simpa [upd_apply, L183, Lc, Sn, Sc, Fx] using hJ.1, "
          ".inr ⟨by simpa [upd_apply] using hJ.2, by simp [upd_apply, Expr.eval]⟩⟩"),
    166: br(jmp("⟨hJ.1, hJ.2, h⟩"), jmp("⟨hJ.1, hJ.2, h⟩")),
    197: br(jmp("⟨hJ.1, hJ.2.resolve_left (fun h' => h h'.2)⟩"),
            jmp("⟨hJ.1, hJ.2.resolve_right (fun h' => by have := h'.2; omega)⟩")),
    198: jmp("⟨hJ.1.1.1.1, .inr ⟨.fs 1, l183_fail hJ.1 hJ.2.1, by simp [code, hJ.2.2], by omega⟩⟩"),
    200: ("have hv : v = E.cv (c.l \"w\") := hf.2.2 hpc\n  have hlt := hR.2.2 (c.l \"w\")\n"
          "  have h1 := l183_found hJ.1 hJ.2.1\n  subst hv\n  refine ⟨G, ?_⟩; wclose"),
    201: br(DEF, jmp("m201_none hJ h")),
    207: br(jmp("⟨hJ.1, hJ.2.1, hJ.2.2, h⟩"), jmp("m201_zero hJ.1 (by rw [← hJ.2.2]; exact h)")),
    217: ("have h1 := m201_cross hJ.1 hJ.2.1 (by rw [← hJ.2.2.1]; exact hJ.2.2.2)\n"
          "  rw [← hJ.2.2.1] at h1\n  have h2 := hJ.1.1\n  have h3 := hJ.1.2.1\n"
          "  refine ⟨G, ?_⟩; simp only [Jp]\n"
          "  refine ⟨?_, .inl ⟨by simpa [upd_apply, Expr.eval] using h1, by simpa [upd_apply] using h3⟩⟩\n"
          "  simp_all [upd_apply, Sc, Fx]"),
    220: br(jmp("⟨hJ.1.1, sd_err hJ h⟩"), jmp("sd_t hJ h")),
    221: "obtain ⟨e, he, hr⟩ := hJ.2\n  " + jmp("⟨hJ.1, post_err he hr⟩"),
    223: br(DEF, jmp("⟨hJ, (t223_four hJ h).1⟩")),
    231: br(jmp("⟨hJ.1.1.1, t231_nd hJ h⟩"), jmp("⟨hJ.1.1.1, t231_ok hJ h, hJ.1.2.2⟩")),
    242: jmp("⟨hJ.1, post_err hJ.2.1 (by simpa [code] using hJ.2.2)⟩"),
    244: jmp("⟨hJ.1, post_ok hJ.2.1 hJ.2.2 rfl⟩"),
    246: ("have h1 := t246 hJ.1 (by have := hJ.1.1.2.2.2.2.1; rw [hJ.2] at this; intro e; simp [e] at this)\n"
          "  have h2 := hJ.1.1.1\n  refine ⟨G, ?_⟩; simp only [Jp]\n"
          "  exact ⟨by simp_all [upd_apply, Fx], h1.1, by simpa [upd_apply, Expr.eval] using h1.2⟩"),
    247: jmp("⟨hJ.1, rfl, rfl, hJ.2.1, hJ.2.2⟩", "⟨c.l \"cur\", G.rest, g \"ws_p\" K.X⟩"),
})
