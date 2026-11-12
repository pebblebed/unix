#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Writes files/walk_j.lean's table of predicates by pc (`Jp`) and
files/walk_own.lean, the step of the walking CPU at each pc outside
the readers, from the tables below. Run from the tree's root after
changing a table: python3 files/walk_regen.py"""
import re, sys

# The table is written by the walk's pcs as they were with the three
# calls of the mount table's readers one instruction each (159, 177,
# 200); `phi` gives the pc with the readers' bodies in the program.
def phi(p):
    return p + (6 if p > 159 else 0) + (6 if p > 177 else 0) + (11 if p > 200 else 0)

# The pc at which mount_covering's body begins, after its argument is
# loaded at phi(200).
EXTRA = [(213, "L183 E K G l P C N En ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0 ∧ l \"v\" = l \"w\"")]

# pc ranges (inclusive) -> the predicate there, over E K G l P C N En.
RANGES = [
    (0, 1, "Fx K l"),
    (2, 2, "Fx K l ∧ l \"cur\" = K.start"),
    (18, 18, "B18 E K l P"),
    (19, 29, "B19 E K l P"),
    (30, 30, "B19 E K l P ∧ l \"cur\" = K.root"),
    (31, 32, "H31 E K G l P"),
    (80, 80, "K80 E K G l P C N En"),
    (81, 81, "Fx K l ∧ l \"cur\" = G.cur ∧ K.A = .ok G.cur"),
    (82, 82, "Fx K l ∧ l \"w\" = G.cur ∧ K.A = .ok G.cur"),
    (83, 83, "Fx K l ∧ l \"w\" = G.cur ∧ K.A = .ok G.cur ∧ l \"r\" = 0"),
    (85, 85, "K80 E K G l P C N En ∧ l \"wk\" ≠ 0"),
    (86, 95, "Fx K l ∧ K.A = .error .toolong"),
    (96, 96, "Fx K l ∧ K.A = .error .toolong ∧ l \"r\" = 36"),
    (98, 98, "K80 E K G l P C N En ∧ l \"wk\" ≠ 0 ∧ l \"wk\" ≠ 1"),
    (99, 108, "Fx K l ∧ K.A = .error .notdir"),
    (109, 109, "Fx K l ∧ K.A = .error .notdir ∧ l \"r\" = 20"),
    (111, 111, "Sc E K G l P C N En ∧ l \"cur\" = G.cur"),
    (112, 112, "Sc E K G l P C N En ∧ l \"cur\" = G.cur ∧ l \"name\" = G.p"),
    (113, 113, "Sn E K G l P C N En ∧ l \"cur\" = G.cur"),
    (114, 114, "Sn E K G l P C N En ∧ l \"dir\" = G.cur"),
    (140, 140, "Sn E K G l P C N En ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G"),
    (141, 150, "Sc E K G l P C N En ∧ E.g0 \"isdir\" G.cur = 0"),
    (151, 151, "Sc E K G l P C N En ∧ E.g0 \"isdir\" G.cur = 0 ∧ l \"r\" = 20"),
    (153, 153, "Sn E K G l P C N En ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G ∧ l \"sk\" ≠ 0"),
    (154, 154, "Sc E K G l P C N En ∧ l \"dir\" = G.cur ∧ ST E K G = .ok G.cur"),
    (155, 155, "Sc E K G l P C N En ∧ l \"w\" = G.cur ∧ ST E K G = .ok G.cur"),
    (156, 156, "Sc E K G l P C N En ∧ l \"w\" = G.cur ∧ ST E K G = .ok G.cur ∧ l \"r\" = 0"),
    (158, 158, "Sn E K G l P C N En ∧ l \"dir\" = G.cur ∧ l \"sk\" = SK E K G ∧ l \"sk\" ≠ 0 ∧ l \"sk\" ≠ 1"),
    (159, 159, "Uc E K G l P C N En ∧ l \"dir\" = G.cur"),
    (160, 160, "Uc E K G l P C N En ∧ ((l \"dir\" = G.cur ∧ l \"m\" = E.ra G.cur) ∨ (l \"dir\" = Dd E G ∧ l \"m\" = 0))"),
    (161, 161, "U161 E K G l P C N En"),
    (162, 165, "U161 E K G l P C N En ∧ l \"x\" = E.g0 \"mcov\" (l \"m\")"),
    (166, 166, "U161 E K G l P C N En ∧ l \"c\" = E.g0 \"mcov\" (l \"m\")"),
    (167, 176, "U161 E K G l P C N En ∧ l \"c\" = E.g0 \"mcov\" (l \"m\") ∧ l \"c\" ≠ 0"),
    (177, 177, "Uc E K G l P C N En ∧ l \"dir\" = Dd E G ∧ E.ra (Dd E G) = 0"),
    (178, 178, "Uc E K G l P C N En ∧ l \"dir\" = Dd E G ∧ l \"m\" = 0"),
    (179, 179, "U161 E K G l P C N En ∧ l \"c\" = E.g0 \"mcov\" (l \"m\") ∧ l \"c\" = 0"),
    (180, 180, "Uc E K G l P C N En ∧ l \"dir\" = Dd E G ∧ l \"m\" = 0"),
    (181, 181, "Uc E K G l P C N En ∧ l \"dir\" = Dd E G"),
    (182, 182, "Lc E K G l P C N En ∧ l \"dir\" = Dd E G"),
    (183, 183, "L183 E K G l P C N En"),
    (184, 185, "L183 E K G l P C N En ∧ l \"w\" ≠ 0"),
    (186, 186, "L183 E K G l P C N En ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0"),
    (187, 187, "L183 E K G l P C N En ∧ l \"w\" = 0"),
    (188, 197, "L183 E K G l P C N En ∧ ((l \"w\" ≠ 0 ∧ l \"r\" = 0) ∨ (l \"w\" = 0 ∧ l \"r\" = 1))"),
    (198, 198, "L183 E K G l P C N En ∧ l \"w\" = 0 ∧ l \"r\" = 1"),
    (200, 200, "L183 E K G l P C N En ∧ l \"w\" ≠ 0 ∧ l \"r\" = 0"),
    (201, 201, "M201 E K G l P C N En"),
    (202, 202, "M201 E K G l P C N En ∧ l \"m\" ≠ 0"),
    (203, 206, "M201 E K G l P C N En ∧ l \"m\" ≠ 0 ∧ l \"x\" = E.g0 \"mroot\" (l \"m\")"),
    (207, 207, "M201 E K G l P C N En ∧ l \"m\" ≠ 0 ∧ l \"c\" = E.g0 \"mroot\" (l \"m\")"),
    (208, 217, "M201 E K G l P C N En ∧ l \"m\" ≠ 0 ∧ l \"c\" = E.g0 \"mroot\" (l \"m\") ∧ l \"c\" ≠ 0"),
    (218, 220, "SD E K G l P C N En"),
    (221, 221, "Fx K l ∧ ∃ e, K.A = .error e ∧ l \"r\" = code e"),
    (223, 223, "T223 E K G l P C N En"),
    (224, 224, "T223 E K G l P C N En ∧ l \"wk\" = 3"),
    (231, 231, "T231 E K G l P C N En"),
    (232, 241, "Fx K l ∧ K.A = .error .notdir"),
    (242, 242, "Fx K l ∧ K.A = .error .notdir ∧ l \"r\" = 20"),
    (244, 244, "Fx K l ∧ K.A = .ok (l \"w\") ∧ l \"r\" = 0"),
    (246, 246, "T223 E K G l P C N En ∧ l \"wk\" = 4"),
    (247, 247, "Fx K l ∧ Str E.g0 P G.rest ∧ loopA E.W K.root (l \"cur\") G.rest = K.A"),
    (248, 248, "Fx K l ∧ Post K l"),
]

def table():
    out = []
    for a, b, body in RANGES:
        pat = " | ".join(str(phi(p)) for p in range(a, b + 1))
        out.append(f"  | {pat} => {body}")
    for p, body in EXTRA:
        out.append(f"  | {p} => {body}")
    out.append("  | _ => False")
    return "\n".join(out)


ENTRIES = [2, 32, 114, 159, 183, 213, 247]   # the readers' first pcs: stepped by files/alone.lean
HNE = ["1", "2.1", "2.2.1", "2.2.2.1", "2.2.2.2.1", "2.2.2.2.2.1", "2.2.2.2.2.2"]
NPC = 272
# pcs whose step needs more than the default; the tactic after `wopen`.
CUSTOM = {}
exec(open("files/walk_custom.py").read())

HEAD = """-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/walk_regen.py; edit the script or files/walk_custom.py, not this file.
import files.walk_facts
import model.Tactics

/-! The step of the walking CPU at each pc outside the readers of the
path's text: `Jp` at the pc and the instruction give `Jp` at the next. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming

variable {E : Env} {K : Kc}
"""

def kinds():
    t = open("files/walk.lean").read()
    a = t.index("def progL : List Instr :=")
    body = t[a:t.index("set_option maxRecDepth", a)]
    ins = re.findall(r"^\s+(?:\[ )?\.(\w+)", body, re.M)
    assert len(ins) == NPC, len(ins)
    return ins

def own():
    ks = kinds()
    out = [HEAD]
    pcs = []
    for a, b, _ in RANGES:
        for q in range(a, b + 1):
            p = phi(q)
            if p in ENTRIES:
                continue
            pcs.append(p)
            tac = CUSTOM.get(q, "wbr" if ks[p] in ("br", "cas") else "wdef")
            out.append(f"""theorem o{p} (hB : Boot E.W K.root) (hR : InRange E) (hS : Str E.g0 K.path K.s)
    (hA : walkP E.W K.root K.start K.s = K.A) {{g : Store}} {{c : Cpu}} {{v : Nat}} {{G : Gh}} (hpc : c.pc = {p})
    (hro : RO E g) (hJ : Jg E K G g c) (hf : Fair E g c v) {{ins : Instr}} (hi : progL[{p}]? = some ins) :
    Nx E K g c v ins := by
  wopen hpc hJ hi
  {tac}
""")
    live = set(pcs)
    def line(p):
        if p in ENTRIES:
            return f"  · exact absurd hp hne.{HNE[ENTRIES.index(p)]}   -- {p}"
        if p in live:
            return f"  · exact o{p} hB hR hS hA hp hro hJ hf (by rw [hp] at hi; exact hi)   -- {p}"
        return f"  · simp only [Jg, hp, Jp] at hJ   -- {p}"
    W = 25
    wins = [(a, min(a + W, NPC)) for a in range(0, NPC, W)]
    for a, b in wins:
        out.append(f"""set_option maxHeartbeats 4000000 in
theorem own_w{a} (hB : Boot E.W K.root) (hR : InRange E) (hS : Str E.g0 K.path K.s)
    (hA : walkP E.W K.root K.start K.s = K.A) {{g : Store}} {{c : Cpu}} {{v : Nat}} {{G : Gh}} (hro : RO E g)
    (hJ : Jg E K G g c) (hf : Fair E g c v) {{ins : Instr}} (hi : progL[c.pc]? = some ins)
    (hne : c.pc ≠ 2 ∧ c.pc ≠ 32 ∧ c.pc ≠ 114 ∧ c.pc ≠ 159 ∧ c.pc ≠ 183 ∧ c.pc ≠ 213 ∧\n      c.pc ≠ 247) (hlo : {a} ≤ c.pc) (hhi : c.pc < {b}) :
    Nx E K g c v ins := by
  pc_cases c.pc : {a} .. {b} with hp
  · omega
""" + "\n".join(line(p) for p in range(a, b)) + "\n  · omega\n")
    chain = "".join(
        f"  rcases Nat.lt_or_ge c.pc {b} with h{b} | h{b}\n"
        f"  · exact own_w{a} hB hR hS hA hro hJ hf hi hne (by omega) h{b}\n" for a, b in wins[:-1])
    la, lb = wins[-1]
    out.append("""/-- The step at any pc outside the readers. -/
theorem own (hB : Boot E.W K.root) (hR : InRange E) (hS : Str E.g0 K.path K.s)
    (hA : walkP E.W K.root K.start K.s = K.A) {g : Store} {c : Cpu} {v : Nat} {G : Gh} (hro : RO E g)
    (hJ : Jg E K G g c) (hf : Fair E g c v) {ins : Instr} (hi : progL[c.pc]? = some ins)
    (hne : c.pc ≠ 2 ∧ c.pc ≠ 32 ∧ c.pc ≠ 114 ∧ c.pc ≠ 159 ∧ c.pc ≠ 183 ∧ c.pc ≠ 213 ∧\n      c.pc ≠ 247) : Nx E K g c v ins := by
  have hlen : progL.length = 272 := by decide
  have hlt : c.pc < 272 := by
    rcases Nat.lt_or_ge c.pc 272 with h | h
    · exact h
    · rw [List.getElem?_eq_none (by rw [hlen]; exact h)] at hi; cases hi
""" + chain + f"  exact own_w{la} hB hR hS hA hro hJ hf hi hne (by omega) hlt\n")
    out.append("end Files.Walk\n")
    open("files/walk_own.lean", "w").write("\n".join(out))
    return pcs

if __name__ == "__main__":
    src = open("files/walk_j.lean").read()
    a = src.index("-- BEGIN TABLE\n") + len("-- BEGIN TABLE\n")
    b = src.index("-- END TABLE")
    open("files/walk_j.lean", "w").write(src[:a] + table() + "\n" + src[b:])
    own()
