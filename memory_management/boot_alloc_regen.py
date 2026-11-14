# Copyright 2026 Pebblebed Management Company, LLC.
# memory_management/boot_alloc_inv.lean's clauses as data and its
# step theorem's windows, written from the module's own text
# (HACKING.md, "Slow step theorems": the clauses carried).
#
# Reads the fields of `structure I` (each `range → fact`, the range
# a test of the pc alone, or a fact with no range) and the program
# by pc (the `at_N` lemmas), and rewrites two regions of the module:
#   - data: each clause a model/Clause.lean `Cl`, the list `bCl`,
#     `ob_*` (an excepted clause in its own words, by `rfl`),
#     `I.all`, `I.of_all` and `I.carry`;
#   - windows: w1 .. w17, a pc each: the old clauses in force there
#     by name, the instruction run (`bexec1`, `bexec2`), the kernel's
#     check of the clauses the step cannot change, and a proof of
#     each clause it excepts: the hand proof below, or `bclose`.
# Nothing here is trusted: a clause misread fails `I.all` or its
# `rfl`, a check miscomputed fails its `decide +kernel`.
#
#   python3 memory_management/boot_alloc_regen.py
import re, sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
PATH = os.path.join(HERE, 'boot_alloc_inv.lean')
NPC = 204
WIN = 12

# The proofs written by hand, of a clause a step excepts: (pc, side,
# clause), side 1 the branch's target (its test false). Each runs on
# the clause's goal at the new pc, as `constructor` gave it, with the
# old clauses in force as `h<clause>` and a branch's test as `hc`.
HAND = {
 (3, 0, 'regs'): 'simp [set_name_ne]; rw [hn0]; exact Regs.zero',
 (6, 0, 'regs'): 'simp [set_name_ne]; rw [hn0]; exact Regs.zero',
 (30, 0, 'pap'): 'intro _ _ j hj; simp [upd_apply] at hj; omega',
 (31, 1, 'papn'): 'intro _ ho j hj; exact hpap ho j (by omega)',
 (34, 1, 'pap1'): 'intro _ ho j hj\n'
                  'by_cases e : j = (s.cpu 0).l "i"\n'
                  '· rw [e, ← hps, ← hpe]; omega\n'
                  '· exact hpap ho j (by omega)',
 (37, 0, 'pap'): 'intro _; simpa [upd_apply] using hpap1',
 (42, 1, 'pfull'): 'intro _; have := hregs.cap; omega',
 (45, 0, 'papn'): 'intro _ ho j hj\n'
                  'have := hpapn ho j hj\n'
                  'simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this',
 (45, 0, 'regs'): 'simp [set_name_ne, set_name_eq]\n'
                  'refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)\n'
                  'simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]',
 (46, 0, 'papn'): 'intro _ ho j hj\n'
                  'have := hpapn ho j hj\n'
                  'simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this',
 (46, 0, 'regs'): 'simp [set_name_ne, set_name_eq]\n'
                  'refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)\n'
                  'simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]',
 (52, 0, 'regs'): 'simp [set_name_ne]\n'
                  'exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)',
 (54, 0, 'regs'): 'simp [set_name_ne]\n'
                  'have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) '
                  '((s.cpu 0).l "n") := by\n'
                  '  rw [hpn]; exact hregs\n'
                  'exact hr.push hpfull (by rw [hprs, hpre]; omega)\n'
                  '  (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)\n'
                  '  (fun hm => by rw [hprs, hpre]; omega)',
 (122, 0, 'bok'): 'intro _; unfold BumpOK; intro hb; exact absurd hzb.1 hb',
 (130, 0, 'bok'): 'intro _; simp [set_name_ne]; unfold BumpOK; intro _\n'
                  'exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by '
                  'omega⟩',
 (144, 0, 'bok'): 'intro _; simp [set_name_ne]; unfold BumpOK; intro _\n'
                  'have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)\n'
                  'exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by '
                  'omega⟩',
 (168, 0, 'bok'): 'intro _; simp [set_name_ne]; unfold BumpOK; intro hb\n'
                  'unfold BumpOK at hbok\n'
                  'obtain ⟨h1, h2, j, hj, h3, h4, h5⟩ := hbok hb\n'
                  'exact ⟨by omega, by omega, j, hj, by omega, by omega, h5⟩',
 (176, 0, 'rfr'): 'intro _; simp [upd_apply]\nexact Fr.zero hfz (fun q ⟨j, hj, _⟩ => by omega)',
 (177, 1, 'rfrn'): 'intro _\n'
                   'have e : (s.cpu 0).l "i" = (s.cpu 0).l "n" := by omega\n'
                   'rw [← e]; exact hrfr',
 (179, 0, 'rfrp'): 'intro _; simp [upd_apply]\n'
                   'exact hrfr.congr (fun q _ => ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => by omega), '
                   'Or.inl⟩)',
 (179, 0, 'rp'): 'intro _\n'
                 'have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)\n'
                 'simp [upd_apply]; omega',
 (179, 0, 'rple'): 'intro _\n'
                   'have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)\n'
                   'simp [upd_apply]; omega',
 (180, 1, 'rfr1'): 'intro _\n'
                   'have e : (s.cpu 0).l "p" = s.g "re" ((s.cpu 0).l "i") := by omega\n'
                   'exact hrfrp.congr (fun q _ => by rw [Rj_succ, e])',
 (181, 1, 'rfrq'): 'intro _\nexact hrfrp.skip (by omega) (fun q hq => grow hq hrp.1 hrp.2)',
 (182, 0, 'rfrq'): 'intro _; simp [upd_apply, set_name_ne, set_name_eq]\n'
                   'refine Fr.free hrfrp hrp.1 hrcond ?_ (fun q hq => grow hq hrp.1 hrp.2)\n'
                   'rintro (⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)\n'
                   '· have := hregs.apart j _ (by omega) (show (s.cpu 0).l "i" < s.g "nreg" 0 by '
                   'omega) (by omega)\n'
                   '  omega\n'
                   '· omega',
 (185, 0, 'rple'): 'intro _\n'
                   'have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)\n'
                   'simp [upd_apply]; omega',
 (189, 0, 'closed'): 'intro _; simp [set_name_ne]\n'
                     'exact ⟨hrbn, by rw [← hrbn, ← hrn]; exact hrfrn⟩',
 (200, 0, 'closed'): 'intro _; simp [set_name_ne]\n'
                     'have e : (s.cpu 0).l "bn" + (s.cpu 0).l "w" = s.g "bnext" 0 := by have := '
                     'hclosed.1; omega\n'
                     'rw [e]; exact hclosed',
}
# The three passes over the regions (pcs 24-55, 56-87, 88-119) are
# the same code: the first's hand proofs serve the other two.
for (p, sd, c), v in list(HAND.items()):
    if 30 <= p <= 54:
        for d in (31, 63):
            HAND.setdefault((p + d, sd, c), v)


def top_arrow(t):
    """The index of the first `→` outside parentheses, or -1."""
    d = 0
    for i, ch in enumerate(t):
        if ch in '([⟨': d += 1
        elif ch in ')]⟩': d -= 1
        elif ch == '→' and d == 0: return i
    return -1


def py_range(t):
    t = t.replace('∧', ' and ').replace('∨', ' or ').replace('¬', ' not ')
    t = t.replace('≤', '<=').replace('≠', '!=')
    t = re.sub(r'(?<![<>!=])=(?!=)', '==', t)
    return eval('lambda pc: ' + t)


class Clause:
    def __init__(self, idx, name, body):
        self.idx, self.name, self.body = idx, name, body
        k = top_arrow(body)
        if k >= 0 and re.search(r'\bpc\b', body[:k]):
            self.ante, self.fact = body[:k].strip(), body[k + 1:].strip()
            self.f = py_range(self.ante)
        else:
            self.ante, self.fact = None, body.strip()
            self.f = lambda pc: True
        assert not re.search(r'\bpc\b', self.fact), name
        self.rd = sorted(set(re.findall(r'\bl "(\w+)"', self.fact)))
        self.rw = sorted(set(re.findall(r'\bg "(\w+)"', self.fact)))

    def lean(self):
        ante = (f'.pc (fun pc => {self.ante}) (fun _ => inferInstance)' if self.ante
                else '.pc (fun _ => True) (fun _ => inferInstance)')
        fact = re.sub(r'\bl "', 'c.l "', self.fact)
        rds = ', '.join(f'"{x}"' for x in self.rd)
        rws = ', '.join(f'"{x}"' for x in self.rw)
        if self.rd or self.rw:
            simps = ', '.join([f'hg "{x}" (by simp)' for x in self.rw] +
                              [f'hl "{x}" (by simp)' for x in self.rd])
            fr = f'fun g g\' c c\' hg hl hid h => by simpa only [{simps}] using h'
        else:
            fr = 'fun _ _ _ _ _ _ _ h => h'
        return (f'def C_{self.name} : Cl :=\n  ⟨{ante},\n   [{rds}], [{rws}], '
                f'fun g c => {fact},\n   {fr}⟩\n')


def read(src):
    m = re.search(r'structure I \(pc : Nat\) \(l : String → Nat\) \(g : Store\) : Prop where\n(.*?)\n\n', src, re.S)
    cls = []
    for ln in m.group(1).split('\n'):
        mm = re.match(r'  (\w+) : (.*)$', ln)
        assert mm, ln
        cls.append(Clause(len(cls), mm.group(1), mm.group(2)))
    prog = {}
    for mm in re.finditer(r'theorem at_(\d+) : prog\[\d+\]\? = some \((.*)\) := by rw', src):
        prog[int(mm.group(1))] = mm.group(2)
    assert sorted(prog) == list(range(NPC))
    return cls, prog


def info(p, ins):
    """The local assigned, the word stored to, the successors, and
    whether the instruction is a branch both ways."""
    strs = re.findall(r'"(\w+)"', ins)
    kind = ins.split()[0]
    x = w = None
    if kind in ('.assign', '.load', '.choose', '.fetchAdd'): x = strs[0]
    if kind == '.store': w = strs[0]
    if kind == '.fetchAdd': w = strs[1]
    if kind == '.jmp': return x, w, [int(ins.split()[1])], False
    if kind == '.br':
        t = int(ins.rsplit(None, 1)[1])
        if ins.startswith('.br .tt '): return x, w, [p + 1], False
        return x, w, [p + 1, t], True
    assert kind in ('.assign', '.load', '.store', '.choose', '.fetchAdd', '.label', '.prim'), ins
    return x, w, [p + 1], False


USED = set()


def opt(s): return 'none' if s is None else f'(some "{s}")'


def excepted(cls, p, q, x, w):
    return [c for c in cls
            if c.f(q) and not (c.f(p) and x not in c.rd and w not in c.rw)]


def data(cls):
    out = ['/-! ## The invariant as data\n',
           'Generated by memory_management/boot_alloc_regen.py from `I`',
           'and the program: each clause a `Cl` (model/Clause.lean), tied to',
           'its field by `I.all` and `I.of_all`. `I.carry` is',
           '`AllCl.carry` for `I`: a step carries the clauses the kernel\'s',
           'check passes, and the excepted ones are what a pc proves. -/\n']
    for c in cls: out.append(c.lean())
    out.append('def bCl : List Cl :=\n  [' + ', '.join(f'C_{c.name}' for c in cls) + ']\n')
    for c in cls:
        stmt = f'{c.ante} → {c.fact}' if c.ante else f'True → {c.fact}'
        out.append(f'theorem ob_{c.name} (g : Store) (pc : Nat) (l : String → Nat) :\n'
                   f'    OblAt g ⟨pc, 0, l⟩ bCl {c.idx} = ({stmt}) := rfl\n')
    al = ', '.join(f'h.{c.name}' if c.ante else f'fun _ => h.{c.name}' for c in cls)
    out.append('theorem I.all {pc : Nat} {l : String → Nat} {g : Store} (h : I pc l g) :\n'
               f'    AllCl g ⟨pc, 0, l⟩ bCl :=\n  ⟨{al}, trivial⟩\n')
    names = ', '.join(f'a{c.idx}' for c in cls)
    vals = ', '.join(f'a{c.idx}' if c.ante else f'a{c.idx} trivial' for c in cls)
    out.append('theorem I.of_all {pc : Nat} {l : String → Nat} {g : Store}\n'
               f'    (h : AllCl g ⟨pc, 0, l⟩ bCl) : I pc l g := by\n'
               f'  obtain ⟨{names}, _⟩ := h\n  exact ⟨{vals}⟩\n')
    out.append('/-- The clauses carried: after a step from `p` to `q` that assigns\n'
               'at most `x` and stores to at most `w`, the clauses the check\n'
               'passes hold as they did; the excepted ones are the goals. -/\n'
               'theorem I.carry {p q : Nat} {l l\' : String → Nat} {g g\' : Store}\n'
               '    {x w : Option String} {ex : List Nat}\n'
               '    (hk : carryOK p q x w ex 0 bCl = true) (h : I p l g)\n'
               '    (hg : ∀ u, w ≠ some u → g\' u = g u) (hl : ∀ y, x ≠ some y → l\' y = l y)\n'
               '    (hex : Obls g\' ⟨q, 0, l\'⟩ bCl ex) : I q l\' g\' :=\n'
               '  I.of_all (AllCl.carry ex bCl h.all rfl rfl hg hl rfl hk hex)\n')
    return '\n'.join(out)


def obligations(cls, p, side, ex, ind):
    out = []
    for c in ex:
        out.append(ind + f'· rw [ob_{c.name}]')
        hp = HAND.get((p, side, c.name))
        USED.add((p, side, c.name))
        if hp is not None:
            if c.ante is None: out.append(ind + '  intro _')
            for ln in hp.split('\n'): out.append(ind + '  ' + ln)
        else:
            out.append(ind + f'  bclose h{c.name}')
    return out


def carry(cls, p, q, x, w, side, ind):
    ex = excepted(cls, p, q, x, w)
    exs = '[' + ', '.join(str(c.idx) for c in ex) + ']'
    obl = '⟨' + ', '.join(['?_'] * len(ex) + ['trivial']) + '⟩' if ex else 'trivial'
    out = [ind + f'refine I.carry (p := {p}) (q := {q}) (x := {opt(x)}) (w := {opt(w)}) '
                 f'(ex := {exs}) (by decide +kernel) h\' (by frame_g) (by frame_l) {obl}']
    return out + obligations(cls, p, side, ex, ind), [c.name for c in ex]


def pc_proof(cls, prog, p, log):
    x, w, qs, br = info(p, prog[p])
    force = [c for c in cls if c.f(p)]
    dead = [c for c in force if c.fact == 'False']
    out = [f'  · have h\' : I {p} (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- {p}']
    if dead:
        out.append(f'    exact (h\'.{dead[0].name} (by decide)).elim')
        log.append(f'{p}: unreachable')
        return out
    if any(excepted(cls, p, q, x, w) for q in qs):
        for c in force:
            out.append(f'    have h{c.name} := h\'.{c.name}' + (' (by decide)' if c.ante else ''))
    out.append('    bexec1 hp')
    if br:
        out.append('    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2')
        for side, q in enumerate(qs):
            body, ex = carry(cls, p, q, x, w, side, '      ')
            out.append('    · ' + body[0].lstrip())
            out.extend(body[1:])
            log.append(f'{p}->{q}: {ex}')
    else:
        out.append('    bexec2')
        body, ex = carry(cls, p, qs[0], x, w, 0, '    ')
        out.extend(body)
        log.append(f'{p}->{qs[0]}: {ex}')
    return out


def windows(cls, prog, log):
    out = []
    for k in range(NPC // WIN):
        lo, hi = k * WIN, (k + 1) * WIN
        out.append('set_option maxHeartbeats 8000000 in\n'
                   f'theorem w{k + 1} (s : Sys 1) (v : Nat) (h : Inv s) (hlo : {lo} ≤ (s.cpu 0).pc) '
                   f'(hhi : (s.cpu 0).pc < {hi}) :\n'
                   '    Inv (step prog s 0 v) := by\n'
                   '  unfold Inv at h\n'
                   f'  pc_cases (s.cpu 0).pc : {lo} .. {hi} with hp\n'
                   '  · omega')
        for p in range(lo, hi):
            out.append('\n'.join(pc_proof(cls, prog, p, log)))
        out.append('  · omega\n')
    return '\n'.join(out)


def splice(src, tag, text):
    b, e = f'-- BEGIN boot_alloc_regen.py: {tag}\n', f'-- END boot_alloc_regen.py: {tag}\n'
    i, j = src.index(b) + len(b), src.index(e)
    return src[:i] + text + src[j:]


def main():
    src = open(PATH).read()
    cls, prog = read(src)
    for (p, sd, c) in HAND:
        assert c in [x.name for x in cls], c
    log = []
    src = splice(src, 'data', data(cls) + '\n')
    src = splice(src, 'windows', windows(cls, prog, log) + '\n')
    open(PATH, 'w').write(src)
    if '-v' in sys.argv: print('\n'.join(log))
    unused = sorted(k for k in HAND if k not in USED)
    if unused: sys.exit(f'hand proofs of clauses no step excepts: {unused}')


if __name__ == '__main__':
    main()
