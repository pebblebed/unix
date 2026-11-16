# Copyright 2026 Pebblebed Management Company, LLC.
# Writes the windows of files/fuse_step.lean's step theorem (HACKING.md,
# "Generate the mechanical parts of a large module"): one case a pc of
# files/fuse.lean's listing, by the instruction's kind, with the cases
# that need a hand (SPECIAL, by pc) taken from this file's text. The
# header and the theorems after the windows are in the module between
# the marks; this script rewrites what is between them.
#
# From the root:  python3 files/fuse_mkstep.py
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

PROG = T.load_prog(os.path.join(HERE, 'fuse.lean'))
N = len(PROG)
DEAD = (8, 25, 30, 47, 69, 89, 96, 114, 122, 139, 144, 155, 160, 165, 175)
WIN = 20

W10 = "refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_"
TAIL = """      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · @S@
      · @F@
      · @N@"""


SF = "intro hb; exfalso; unfold SPh at hb; omega"
SR = "intro _; exact Or.inr (by simp [SOwn, upd_apply, k_nrz])"
SL = "intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩"
FF = "intro hb; exfalso; omega"
FT = "intro _; simp [HoldF, upd_apply]"
NT = "intro _; simp [ROwn, upd_apply]"


def tail(S, F, N):
    return TAIL.replace('@S@', S).replace('@F@', F).replace('@N@', N)


def cas(cond, h1, h2, h3, h4, S=SF, F=FF, N=FF):
    return f"""    step_simp hp prog_eq
    kcut hp
    by_cases hc : {cond}
    · simp only [hc, ite_true]
      {W10}
      · {h1}
      · {h2}
      · {h3}
      · {h4}
{tail(S, F, N)}
    · simp only [hc, ite_false]
      flocr hp"""


def xchg(h1, h2, h3, h4, S=SF, F=FF, N=FF):
    return f"""    step_simp hp prog_eq
    kcut hp
    {W10}
    · {h1}
    · {h2}
    · {h3}
    · {h4}
""" + tail(S, F, N).replace('      ·', '    ·')


ST = 's.g "state" ((s.cpu k).l "i")'
PH = "exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)"
NP = "exact Or.inl (by unfold Pend; omega)"
N3 = "intro hp3; unfold Pend3 at hp3; omega"
NONE = "exact h2_none (k := k) h (fun uq hu hin => by rw [hc] at hin; unfold InS at hin; omega)"
TRANS = "exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)"

SPECIAL = {
    14: cas(f'{ST} = 0', PH, NONE, NP, N3, F=FT),
    35: xchg("exact h1_of_hold (k := k) h (Or.inl (by simp [HoldF, hp])) rfl",
             "exact h2_none (k := k) h (fun uq hu hin => by rw [k_fillv.2] at hin; unfold InS at hin; omega)",
             "exact Or.inr (by simp [OwesR])",
             "intro _; unfold Cover; simp [upd_apply, Store.set_def, k_nrn]"),
    37: xchg("exact h1_of_hold (k := k) h (Or.inl (by simp [HoldF, hp])) rfl",
             "exact h2_none (k := k) h (fun uq hu hin => by rw [k_fillv.2] at hin; unfold InS at hin; omega)",
             "exact Or.inr (by simp [OwesR])",
             "intro _; unfold Cover; simp [upd_apply, Store.set_def, k_nrz]", S=SR),
    44: cas(f'{ST} = (s.cpu k).l "uq" + 192', PH, NONE, NP, N3),
    49: cas(f'{ST} = (s.cpu k).l "uq" + 128', PH,
            "exact h2_self (k := k) h (by simp [SOwn, hp]) rfl", NP, N3,
            S="intro _; exact Or.inr (by simp [SOwn, upd_apply])"),
    65: cas(f'{ST} = (s.cpu k).l "st"', PH, "exact h2_self (k := k) h (by simp [SOwn, hp]) rfl", NP, N3),
    81: xchg("exact h1_of_hold (k := k) h (Or.inr (Or.inl (by simp [SeenDone, hp]))) rfl",
             "exact h2_self (k := k) h (by simp [SOwn, hp]) rfl", NP, N3),
    101: cas(f'{ST} = (s.cpu k).l "st"', PH, TRANS, NP, N3, S=SL),
    103: xchg("exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inl (by simp [ROwn, hp])))) rfl",
              "exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [k_rown] at hin; unfold InS at hin ⊢; omega)",
              NP, "intro _; unfold Cover; simp [upd_apply, Store.set_def]",
              S="intro _; exact Or.inl ⟨by rw [k_rown]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩"),
    107: cas(f'{ST} = (s.cpu k).l "st" + 256', PH, TRANS, NP, N3, S=SL),
    117: cas(f'{ST} = (s.cpu k).l "st"', PH, NONE, NP, N3, N=NT),
    119: xchg("exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inl (by simp [ROwn, hp])))) rfl",
              "exact h2_none (k := k) h (fun uq hu hin => by rw [k_rown] at hin; unfold InS at hin; omega)",
              NP, N3),
    161: cas(f'{ST} = (s.cpu k).l "uq" + 384', PH, TRANS, NP, N3, S=SL),
    167: xchg("exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inr (by simp [WOwn, hp])))) rfl",
              "exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [k_wown] at hin; unfold InS at hin ⊢; omega)",
              NP, N3,
              S="intro _; exact Or.inl ⟨by rw [k_wown]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩"),
    180: cas(f'{ST} = (s.cpu k).l "st"', PH, TRANS, NP, N3, S=SL),
    186: cas(f'{ST} = (s.cpu k).l "st"', PH, TRANS, NP, N3, S=SL),
    192: cas(f'{ST} = (s.cpu k).l "st"', PH, NONE, NP, N3),
}

# Cases the generic closers leave something of: the text of the case.
HAND = {}
hand_path = os.path.join(HERE, 'fuse_step_hand.txt')
if os.path.exists(hand_path):
    cur = None
    for line in open(hand_path).read().splitlines():
        m = re.match(r'^@(\d+)\s*$', line)
        if m:
            cur = int(m.group(1)); HAND[cur] = []
        elif cur is not None:
            HAND[cur].append(line)
    HAND = {p: '\n'.join(l).rstrip() for p, l in HAND.items()}


def case(pc):
    ins = PROG[pc]; h = ins[0]
    if pc in DEAD: return f"  · fdead hp   -- {pc}"
    if pc in HAND: return f"  · -- {pc}\n" + HAND[pc]
    if pc in SPECIAL: return f"  · -- {pc}\n" + SPECIAL[pc]
    if h == '.br': return f"  · fbr hp   -- {pc}"
    if h in ('.jmp', '.assign', '.load', '.choose'): return f"  · floc hp   -- {pc}"
    if h == '.fetchAdd':
        w = ins[2]
        if w == ('Ref.scalar', 'ctr'): return f"  · fdraw hp   -- {pc}"
        if w == ('Ref.scalar', 'rseq'): return f"  · fbR hp   -- {pc}"
        if w[0] == 'Ref.at' and w[1] == 'seq': return f"  · fbS hp   -- {pc}"
    if h == '.xchg' and ins[2] == ('Ref.scalar', 'abort'): return f"  · fabx hp   -- {pc}"
    if h == '.cas' and ins[2] == ('Ref.scalar', 'mounted'): return f"  · fmnt hp   -- {pc}"
    raise ValueError((pc, ins))


def windows():
    out = []
    names = []
    for lo in range(0, N, WIN):
        hi = min(lo + WIN, N)
        nm = f"Inv_step_w{lo // WIN}"; names.append((nm, lo, hi))
        out.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem {nm} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : {lo} ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < {hi}) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp
  · omega
""" + '\n'.join(case(pc) for pc in range(lo, hi)) + "\n  · omega\n")
    alts = ' ∨ '.join(f"({lo} ≤ (s.cpu k).pc ∧ (s.cpu k).pc < {hi})" for _, lo, hi in names)
    disp = f"""set_option maxRecDepth 20000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hN : (s.cpu k).pc < {N}
  · have hw : {alts} := by omega
    rcases hw with {' | '.join('hw' for _ in names)}
""" + '\n'.join(f"    · exact {nm} s k v h hw.1 hw.2" for nm, _, _ in names) + """
  · step_halted prog prog_eq h (s.cpu k).pc
"""
    return '\n'.join(out) + '\n' + disp


def main():
    path = os.path.join(HERE, 'fuse_step.lean')
    s = open(path).read()
    a = s.index('-- BEGIN windows (files/fuse_mkstep.py)\n') + len('-- BEGIN windows (files/fuse_mkstep.py)\n')
    b = s.index('-- END windows\n')
    open(path, 'w').write(s[:a] + windows() + s[b:])


if __name__ == '__main__':
    main()
