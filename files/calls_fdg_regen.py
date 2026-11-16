# Copyright 2026 Pebblebed Management Company, LLC.
"""files/calls_fdg_regen.py: the descriptor calls' joined family over
the growing table (files/calls_fdg*.lean; PLAN.md, c26b), made from
the family over fd.lean's table (files/calls_fd*.lean) and the two
table programs' listings. A twin, by HACKING.md's "A proved program
many families are built on, changed": files/fdg.lean's round has
fd.lean's shape and longer operations, so the call layer's text is
the same and every place moves.

Run from the repository root with a scratch directory W; each stage
reads what the ones before it left in W and writes one module:

  amap     the map from fd.lean's pcs to fdg.lean's `progP` (difflib
           on the two literals, jump targets erased, a storage's word
           read as the table's), and `progP`'s listing
  calls    files/calls_fdg.lean: calls_fd.lean with fdg.lean's
           operations (the storages' words: `true`) and the pc map's
           places moved; its last part from W/phitail.txt when there
  tab      files/calls_fdg_tab.lean: the joined listing (W/joined.txt),
           the map (W/phiall.txt) and its trie (W/trie.txt), and
           calls_fd_tab.lean's checks with the joined program's places
           found again by aligning its listing with the old one and
           the table's places moved by the map
  sim      files/calls_fdg_sim.lean: calls_fd_sim.lean's simulation,
           the table's places moved, onto `progP`
  inv_tab  files/calls_fdg_inv_tab.lean from W/progR.txt, W/phiR.txt,
           W/trieR.txt
  tso      files/calls_fdg_tso.lean (its chunks; fixed text)

What Lean prints into W, each from a scratch file run with `lake env
lean` once the module it imports is built:

  joined.txt  #eval IO.println (progEqSource Files.CallsFdg.prog)
  phitail.txt the first line of
              python3 files/calls_fdg_phi.py W/abs.txt W/joined.txt Q
              (Q the pc of the joined program's second `choose "op"`),
              as a Lean list
  phiall.txt  #eval IO.println (toString Files.CallsFdg.phiAll)
  trie.txt    #eval IO.println (Tr.ofList Files.CallsFdg.phiAll.toArray).src
  progR.txt   progEqSource of compile (CallsFdg.test acquire release) 0
  phiR.txt    toString of Fdg.phiOf of that test and the one over the
              lock's specification
  trieR.txt   its trie's src

So: amap, calls, build files.calls_fdg, joined.txt, phitail.txt,
calls again, build, phiall.txt and trie.txt, tab, sim, progR.txt and
its two, inv_tab, tso. files/calls_fdg_ci.lean and
files/calls_fdg_inv.lean are written by hand. What the port had to be
told is in the stages: the places that are not pcs (`KEEPNUM`, and
every integer below 17), the install's fourth way out (ENOMEM: the
region `r241` is entered from 232 too), the place the table's program
is never at (118 for fd.lean's 30), and the recursion depth where the
table's listing is unified against (1235 instructions for 806).
"""
import os, sys
R = os.path.join(os.getcwd(), 'files') + '/'
STAGES = {}
STAGES['amap'] = r'''
import re, difflib, sys, json
def listing(path, name):
    out=[]; on=False
    for ln in open(path):
        if ln.startswith('def '+name+' '): on=True; continue
        if on:
            m=re.match(r'\s*\[?\s*(\..*?),?\s+-- (\d+)\s*$', ln)
            if m:
                assert int(m.group(2))==len(out),(ln,len(out)); out.append(m.group(1))
            elif out and not ln.strip().startswith('.'): break
    return out
def erase(i):
    if i.startswith('.br ') or i.startswith('.jmp '): return i[:i.rindex(' ')]
    return i
def norm(i):
    i=erase(i)
    i=i.replace('"pslot"','"slot"').replace('"pclx"','"cloex"').replace('"prsv"','"resv"')
    return re.sub(r'\(\.mul \(\.var "sl"\)',r'(.mul (.var "fdt")',i)
old=listing(R+'fd.lean','progAL'); new=listing(R+'fdg.lean','progPL')
sm=difflib.SequenceMatcher(None,[norm(x) for x in old],[norm(x) for x in new],autojunk=False)
m={}
for a,b,n in sm.get_matching_blocks():
    for k in range(n): m[a+k]=b+k
m[len(old)]=len(new)
json.dump({'old':old,'new':new,'map':{str(k):v for k,v in m.items()}},open('amap.json','w'))
open('abs.txt','w').write('def progPL :=\n'+'\n'.join(f'      {x},   -- {k}' for k,x in enumerate(new))+'\n')
'''
STAGES['calls'] = r'''
import re
s=open(R+'calls_fd.lean').read()
head,rest=s.split('## The pc map',1)
def names(t):
    for f in ['lookup','close','dup2','install','getCl','setCl','roundHead','roundTail','test']:
        t=re.sub(r'\bFd\.'+f+r' (acq|absAcquire)', r'Fdg.'+f+r' true \1', t)
    for f in ['rsvTo','cmtOf','unrOf']:
        t=re.sub(r'\bFd\.'+f+r' "', r'Fdg.'+f+r' true "', t)
    t=re.sub(r'\bFd\.', 'Fdg.', t)
    t=t.replace('namespace Files.CallsFd','namespace Files.CallsFdg').replace('end Files.CallsFd','end Files.CallsFdg')
    t=t.replace('import files.fd\n','import files.fdg\n')
    return t
head=names(head); rest=names(rest)
pre,tail=rest.split('def phiTail : List Nat :=',1)
tail=tail[tail.index(']')+1:]
reps=[
 ('a == 146 then','a == 273 then'),('([146] ++ (phiS t 3).1 ++ [3] ++ (phiS e 450).1, 3)','([273] ++ (phiS t 3).1 ++ [3] ++ (phiS e 733).1, 3)'),
 ('a == 118 then','a == 241 then'),('([118] ++ (phiS t 120).1 ++ [3] ++ (phiS e 3).1, 3)','([241] ++ (phiS t 243).1 ++ [3] ++ (phiS e 3).1, 3)'),
 ('(ramp 128 18, 146)','(ramp 251 22, 273)'),
 ('a = 120 then','a = 243 then'),
 ('([120, 121] ++ ramp 450 7 ++ [457, 458, 2], 3)','([243, 244] ++ ramp 733 7 ++ [740, 741, 2], 3)'),
 ('(ramp 450 7 ++ [457, 458, 2], 3)','(ramp 733 7 ++ [740, 741, 2], 3)'),
 ('([3, 126, 127] ++ ramp 128 18, 146)','([3, 249, 250] ++ ramp 251 22, 273)'),
 ('([3, 181, 182, 183, 184] ++ ramp 185 40 ++ [225, 225], 3)','([3, 313, 314, 315, 316] ++ ramp 317 86 ++ [403, 403], 3)'),
 ('([3, 83, 84, 85, 86, 86, 86, 86], 86)','([3, 163, 164, 165, 166, 166, 166, 166], 166)'),
 ('([87, 88, 89, 90] ++ ramp 91 27 ++ [118], 118)','([167, 168, 169, 170] ++ ramp 171 70 ++ [241], 241)'),
 ('[3, 125, 126, 127, 128] ++','[3, 248, 249, 250, 251] ++'),
 ('absRelease))) 128).1 ++ [3]','absRelease))) 251).1 ++ [3]'),
 ('[3, 149, 150, 151, 152, 152, 30, 30] ++ ramp 152 25 ++ [177, 177, 3]','[3, 276, 277, 278, 279, 279, 118, 118] ++ ramp 279 30 ++ [309, 309, 3]'),
]
for a,b in reps:
    assert pre.count(a)==1 or tail.count(a)==1,(a,pre.count(a),tail.count(a))
    pre=pre.replace(a,b); tail=tail.replace(a,b)
import sys
import os
phitail=open('phitail.txt').read().strip() if os.path.exists('phitail.txt') else '[]'
open(R+'calls_fdg.lean','w').write(head+'## The pc map'+pre+'def phiTail : List Nat :=\n  '+phitail+tail)
'''
STAGES['tab'] = r'''
import re, json, sys
d=json.load(open('amap.json')); amap={int(k):v for k,v in d['map'].items()}
KEEPNUM={1024,1025,1031,1477,806,64,100}
def A(n):
    n=int(n)
    if n in amap: return str(amap[n])
    raise KeyError(n)
def port(src):
    out=[]
    for ln in src.split('\n'):
        # protect: value lists of lrun runs, big constants, op numbers
        def sub(mo):
            tok=mo.group(0); n=int(tok)
            pre=ln[:mo.start()]
            if n<17 or n>806 or n in KEEPNUM: return tok
            if re.search(r'\.lit $',pre) or re.search(r'\.lit \($',pre): return tok
            if n not in amap: return 'UNMAPPED'+tok
            return str(amap[n])
        new=re.sub(r'(?<![A-Za-z_0-9.])\d+(?![0-9])|(?<=\ba)\d+\b|(?<=\btail)\d+\b|(?<=\br)\d+(?=_inv)|(?<=eR)\d+|(?<=eF)\d+|(?<=\bh)\d+(?= :=)', sub, ln)
        out.append(new)
    s='\n'.join(out).replace('T225','T403').replace('t225','t403')
    return s
# Build files/calls_fdg_tab.lean from files/calls_fd_tab.lean's hand
# text, the new listing, the new pc map and its trie.
import re, json, sys, difflib
def parse_listing(text):
    out=[]
    for ln in text.split('\n'):
        m=re.match(r'\s*(\..*?),?\s+-- (\d+)\s*$', ln)
        if m: assert int(m.group(2))==len(out); out.append(m.group(1))
    return out
def erase(i):
    if i.startswith('.br ') or i.startswith('.jmp '): return i[:i.rindex(' ')]
    return i
old=open(R+'calls_fd_tab.lean').read()
i0=old.index('def progL : List Instr :='); i1=old.index('set_option maxRecDepth 100000 in\ntheorem prog_eq')
oldJ=parse_listing(old[i0:i1])
newJ=parse_listing(open('joined.txt').read())
NJ=len(newJ)
sm=difflib.SequenceMatcher(None,[erase(x) for x in oldJ],[erase(x) for x in newJ],autojunk=False)
jmap={}
for a,b,n in sm.get_matching_blocks():
    for k in range(n): jmap[a+k]=b+k
jmap[len(oldJ)]=NJ
json.dump({'map':{str(k):v for k,v in jmap.items()},'new':newJ},open('jmap.json','w'))
def jline(ln):
    return re.sub(r'\d+', lambda mo: J(mo.group(0)), ln)
def J(n):
    n=int(n); return str(jmap[n])
phi=eval(open('phiall.txt').read().strip().replace('#[','[')) if False else json.loads(open('phiall.txt').read().strip().replace('#[','['))
assert len(phi)==NJ,(len(phi),NJ)
trie=open('trie.txt').read().strip()
def wrap(nums,ind='  ',w=98):
    out=[];cur=ind+'['
    for k,x in enumerate(nums):
        t=str(x)+(', ' if k+1<len(nums) else ']')
        if len(cur)+len(t.rstrip())>w: out.append(cur.rstrip()); cur=ind+' '+t
        else: cur+=t
    out.append(cur); return '\n'.join(out)
def wraptext(s,w=98):
    out=[];cur=' '
    for tok in s.split(' '):
        if len(cur)+1+len(tok)>w: out.append(cur); cur='  '+tok
        else: cur+=' '+tok
    out.append(cur); return '\n'.join(out)
# sections of the old file
hdr=old[:i0]
a0=old.index('theorem progL_length'); 
b0=old.index('/-- The pc map, printed from `phiAll`. -/'); b1=old.index('#guard phiT == phiAll')
c0=old.index('/-- `phiT` as a trie'); c1=old.index('set_option maxRecDepth 100000 in\ntheorem mT_ok')
d0=old.index('/-- Where fd.lean\'s round begins. -/')
e0=old.index('/-! The check in chunks of a hundred pcs'); e1=old.index('theorem cls_all')
f0=old.index('set_option maxRecDepth 100000 in\ntheorem abs_chunk0'); f1=old.index('end Files.CallsFd')
mid1=old[b1:c0]          # guard, m
mid2=old[c1:d0]          # mT_ok .. m_eq
glue=old[d0:e0]          # glue defs, checks
chk_doc=old[e0:old.index('set_option maxRecDepth 100000 in\ntheorem all_chunk0')]
post=old[e1:f0]          # cls_all .. all_absAt
def chunks(name,total,tac):
    s='';k=0;lo=0
    while lo<total:
        n=min(100,total-lo)
        s+=f'set_option maxRecDepth 100000 in\ntheorem {name}{k} : (List.range\' {lo} {n}).all {tac[0]} = true := by{tac[1]}\n'
        lo+=n;k+=1
    return s,k
def at(thm,chunk,total,pred):
    s=f'theorem {thm} (p : Nat) (hp : p < {total}) : {pred} p = true := by\n'
    s+='  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range\' lo len := fun lo len h1 h2 =>\n    List.mem_range\'_1.2 ⟨h1, h2⟩\n'
    lo=0;k=0
    while lo<total:
        n=min(100,total-lo)
        if lo+n<total:
            s+=f'  by_cases h{k} : p < {lo+n}\n  · exact List.all_eq_true.1 {chunk}{k} p (hmem {lo} {n} (by omega) (by omega))\n'
        else:
            s+=f'  exact List.all_eq_true.1 {chunk}{k} p (hmem {lo} {n} (by omega) (by omega))\n'
        lo+=n;k+=1
    return s
# J-space lines of the glue section
def jline(ln):
    return re.sub(r'\d+', lambda mo: J(mo.group(0)), ln)
def A(t):
    t=port(t).replace('UNMAPPED30','118')
    assert 'UNMAPPED' not in t, [l for l in t.split('\n') if 'UNMAPPED' in l]
    return t
gl=[]; intab=False
for ln in glue.split('\n'):
    if (re.match(r'def glue\w+ : (Nat|List Nat) := ', ln) and 'glueBrs' not in ln) or ln.startswith('def roundAt') or ln.startswith('def inGO'):
        h,t=ln.split(':=',1); gl.append(h+':='+jline(t)); intab=False
    elif ln.startswith('def inTab'): gl.append(ln); intab=True
    elif intab: gl.append(jline(ln)); intab=False
    elif re.match(r'\s*⟨\d+, by decide \+kernel⟩', ln): gl.append(jline(ln))
    else: gl.append(A(ln))
glue='\n'.join(gl).replace('T225','T403').replace('t225','t403')
post=A(post)
def ren(t):
    t=t.replace('Files.CallsFd','Files.CallsFdg').replace('Fd.progAL','Fdg.progPL').replace('Fd.rmap','Fdg.rmap')
    t=t.replace('files.calls_fd\n','files.calls_fdg\n').replace('files.fd_inv\n','files.fdg_cinv\n')
    t=re.sub(r'\b1477\b',str(NJ),t); t=re.sub(r'\b806\b','1235',t)
    return t
listing='def progL : List Instr :=\n    [\n'+'\n'.join(f'      {x}{"," if k+1<NJ else ""}   -- {k}' for k,x in enumerate(newJ))+'\n    ]\n\n'
ch,_=chunks('all_chunk',NJ,('allAt',' all_chunk'))
ach,_=chunks('abs_chunk',1235,('absAt','\n  refine all_absAt _ _ ?_; decide +kernel'))
out=(ren(hdr)+listing+'set_option maxRecDepth 100000 in\ntheorem prog_eq : prog = progL := by decide +kernel\n\n'
 +f'theorem progL_length : progL.length = {NJ} := by decide +kernel\n\n'
 +'/-- The pc map, printed from `phiAll`. -/\ndef phiT : List Nat :=\n'+wrap(phi)+'\n\n'
 +ren(mid1)+'/-- `phiT` as a trie (model/Trie.lean), so the kernel reads the pc\nmap in a dozen steps and not by a walk down the list at every pc of\nthe checks below. Printed by `#eval IO.println (Tr.ofList\nphiT.toArray).src`; `mT_ok` is the check that it is the list. -/\ndef mT : Tr Nat :=\n'+wraptext(trie)+'\n\n'
 +ren(mid2)+ren(glue)+ren(chk_doc)+ch+'\n'+at('all_at','all_chunk',NJ,'allAt')+'\n'+ren(post)+ach+'\n'+at('abs_at','abs_chunk',1235,'absAt')+'\nend Files.CallsFdg\n')
out=out.replace('p == 194 || p == 239 || p == 240','p == 194 || p == 239 || p == 240 || p == 232')
assert out.count('(fun q => q == 241)')==2
out=out.replace('(fun q => q == 241)','(fun q => q == 241 || q == 233)')
open(R+'calls_fdg_tab.lean','w').write(out)
print('NJ',NJ,'unmapped old J',[p for p in range(len(oldJ)) if p not in jmap][:50])
'''
STAGES['sim'] = r'''
import re, json, sys
d=json.load(open('amap.json')); amap={int(k):v for k,v in d['map'].items()}
KEEPNUM={1024,1025,1031,1477,806,64,100}
def A(n):
    n=int(n)
    if n in amap: return str(amap[n])
    raise KeyError(n)
def port(src):
    out=[]
    for ln in src.split('\n'):
        # protect: value lists of lrun runs, big constants, op numbers
        def sub(mo):
            tok=mo.group(0); n=int(tok)
            pre=ln[:mo.start()]
            if n<17 or n>806 or n in KEEPNUM: return tok
            if re.search(r'\.lit $',pre) or re.search(r'\.lit \($',pre): return tok
            if n not in amap: return 'UNMAPPED'+tok
            return str(amap[n])
        new=re.sub(r'(?<![A-Za-z_0-9.])\d+(?![0-9])|(?<=\ba)\d+\b|(?<=\btail)\d+\b|(?<=\br)\d+(?=_inv)|(?<=eR)\d+|(?<=eF)\d+|(?<=\bh)\d+(?= :=)', sub, ln)
        out.append(new)
    s='\n'.join(out).replace('T225','T403').replace('t225','t403')
    return s
import re,sys
s=open(R+'calls_fd_sim.lean').read()
cut=s.index('/-! ## The table\'s invariant, of the joined state -/')
body=port(s[:cut]).replace('UNMAPPED30','118')
assert 'UNMAPPED' not in body
body=body.replace('import files.calls_fd_tab','import files.calls_fdg_tab\nimport files.fdg_vinv')
body=body.replace('namespace Files.CallsFd\n','namespace Files.CallsFdg\n\n-- The runs of the table\'s program below are unified against its\n-- listing, 1235 instructions deep.\nset_option maxRecDepth 100000\n')
body=body.replace('open Files.Fd (progA progAL progA_eq Inv inv_reach LocOK heldF heldR SB)',
 'open Files.Fdg (progP progPL progP_eq LocOK)')
body=body.replace('progAL','progPL')
body=re.sub(r'\b1477\b','2121',body); body=re.sub(r'\b806\b','1235',body)
body=body.replace('Fd.','Fdg.')
body=body.replace(' ' '  (inv_reach (by rw [progA_eq]; exact h)).loc k' ' ',' ' '  by
  obtain ⟨sA, ra, -, hc, -⟩ := Fdg.sim (by rw [progP_eq]; exact h)
  rw [hc]; exact (Fdg.inv_reach ra).loc k' ' ')
body=body.replace('have hI : Inv a := inv_reach (by rw [progA_eq]; exact ha)','have hI : ∀ j, LocOK (a.cpu j) := fun j => abs_ok ha j')
body=body.replace('hI.loc k','hI k').replace('using h30','using h118')
body=body.replace('∃ a, Reach progA (init n) a ∧ m.absS s = m.projS a','∃ a, Reach progP (init n) a ∧ m.absS s = m.projS a').replace('  rw [progA_eq]\n','  rw [progP_eq]\n')
# the install's fourth way out
body=body.replace("(R := fun q => q == 241)","(R := fun q => q == 241 || q == 233)")
body=body.replace(' ' 'theorem a241 :' ' ',' ' 'theorem a232 : progPL[232]? = some (.assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604)) := by
  decide +kernel
theorem a241 :' ' ')
old=' ' '  rcases he with (e | e) | e <;> rw [e] at hins
' ' '
assert body.count(old)==1
body=body.replace(old,' ' '  rcases he with ((e | e) | e) | e <;> rw [e] at hins
' ' ')
old2=' ' '  · rw [a240] at hins; cases hins; right; simp [execInstr, Expr.eval]
' ' '
assert body.count(old2)==1
body=body.replace(old2,old2+' ' '  · rw [a232] at hins; cases hins; right; simp [execInstr, Expr.eval]
' ' ')
open(R+'calls_fdg_sim.lean','w').write(body+'end Files.CallsFdg\n')
'''
STAGES['inv_tab'] = r'''
import re,json
src=open('progR.txt').read()
lines=[l for l in src.split('\n') if re.match(r'\s+\..*-- \d+\s*$',l)]
N=len(lines)
phi=json.loads(open('phiR.txt').read()); assert len(phi)==N
NJ=2121
trie=open('trieR.txt').read().strip()
def wrap(nums,ind='  ',w=98):
    out=[];cur=ind+'['
    for k,x in enumerate(nums):
        t=str(x)+(', ' if k+1<len(nums) else ']')
        if len(cur)+len(t.rstrip())>w: out.append(cur.rstrip()); cur=ind+' '+t
        else: cur+=t
    out.append(cur); return '\n'.join(out)
def wraptext(s,w=98):
    out=[];cur=' '
    for tok in s.split(' '):
        if len(cur)+1+len(tok)>w: out.append(cur); cur='  '+tok
        else: cur+=' '+tok
    out.append(cur); return '\n'.join(out)
ch='';k=0;lo=0;cases=''
while lo<N:
    n=min(100,N-lo)
    ch+=f"set_option maxRecDepth 100000 in\ntheorem sim_chunk{k} : (List.range' {lo} {n}).all simAt = true := by sim_chunk\n"
    if lo+n<N: cases+=f"  by_cases h{k} : p < {lo+n}\n  · exact List.all_eq_true.1 sim_chunk{k} p (hmem {lo} {n} (by omega) (by omega))\n"
    else: cases+=f"  exact List.all_eq_true.1 sim_chunk{k} p (hmem {lo} {n} (by omega) (by omega))\n"
    lo+=n;k+=1
out=f' ' '-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_tab

/-!
# files/calls_fdg_inv_tab.lean

The joined program of files/calls_fdg.lean with the adaptive lock's
real bodies (PLAN.md, c26b; files/calls_fd_inv_tab.lean over the
growing table), and its refinement to the same program over the
lock's specification, by files/fdg_cinv.lean's method.

`progR` is files/calls_fdg.lean's `test` over `acquire` and
`release`, the bodies concurrency/adaptive.lean proves and the C
calls; files/calls_fdg.lean's `prog` is the same test over
`absAcquire` and `absRelease`. The two statements have one shape, so
the pc map is files/fdg_cinv.lean's `phiOf` walking them, each lock
body mapped by concurrency/adaptive_spec.lean's tables and every
other instruction one to one; it is printed here as a literal
(`phiTable`, the `#guard` keeps the two together) and read by the
kernel from a trie (`rcT`, `rc_eq`). The projection `rc` keeps every
word and every local but the lock's private ones, none of which the
joined program's own text names.

Both programs are literals (`progR_eq` here,
files/calls_fdg_tab.lean's `prog_eq`), and `simOK` is checked a
hundred pcs at a time down the listing (model/Trie.lean), each chunk
its own kernel evaluation. Generated by files/calls_fdg_regen.py.
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The joined program with the lock's real bodies, as the C has it. -/
def progR : List Instr := compile (CallsFdg.test acquire release) 0

set_option maxRecDepth 100000 in
/-- The same, as a literal. -/
def progRL : List Instr :=
    [
' ' '+'\n'.join(lines)+f' ' '
    ]

set_option maxRecDepth 200000 in
theorem progR_eq : progR = progRL := by decide +kernel

theorem progRL_length : progRL.length = {N} := by decide +kernel

set_option maxRecDepth 100000 in
/-- The pc map onto files/calls_fdg.lean's `prog`, printed from
`phiOf`. -/
def phiTable : List Nat :=
' ' '+wrap(phi)+f' ' '

#guard Fdg.phiOf (CallsFdg.test acquire release) (CallsFdg.test absAcquire absRelease) 0 == phiTable

/-- The projection: every word and local but the lock's private ones;
the pc map `phiTable`. -/
def rc : RMap :=
  {{ keepW := fun w => !(w == "waiters" || w == "state" || w == "onts" || w == "nwait" ||
                        w == "blk" || w == "lk_next" || w == "lk_owner")
    keepL := fun x => !(x == "st" || x == "b" || x == "tk" || x == "sv" || x == "st2" ||
                        x == "w" || x == "more" || x == "cnt" || x == "t" || x == "m" ||
                        x == "wo" || x == "_")
    φ := fun p => phiTable.getD p {NJ} }}

set_option maxRecDepth 100000 in
/-- `phiTable` as a trie (model/Trie.lean). Printed by `#eval
IO.println (Tr.ofList phiTable.toArray).src`; `rcT_ok` is the check
that it is the list. -/
def rcT : Tr Nat :=
' ' '+wraptext(trie)+f' ' '

set_option maxRecDepth 100000 in
theorem rcT_ok : rcT.holds 0 phiTable = true := by decide +kernel

theorem phiTable_length : phiTable.length = {N} := by decide +kernel

/-- `rc` with its pc map read from the trie: the same map (`rc_eq`),
for the kernel's evaluation only. -/
def rcF : RMap :=
  {{ keepW := rc.keepW, keepL := rc.keepL, φ := fun p => (rcT.idx {N} p).getD {NJ} }}

theorem rc_eq : rc = rcF := by
  show RMap.mk rc.keepW rc.keepL rc.φ = _
  unfold rcF
  congr 1
  funext p
  rw [Tr.idx_eq rcT_ok phiTable_length]
  rfl

theorem phi0 : rc.φ 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem respects_ok : respects rc CallsFdg.prog = true := by
  rw [CallsFdg.prog_eq]; decide +kernel

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progRL[p]? with
  | some ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_simAt (lo n : Nat)
    (h : seqAll (fun p ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins) lo
      ((progRL.drop lo).take n) = true) : (List.range' lo n).all simAt = true :=
  all_range'_seq (L := progRL)
    (f := fun p ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins)
    (fun p a hc => by simp only [simAt, hc]) (fun p hc => by simp only [simAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie. -/
macro "sim_chunk" : tactic =>
  `(tactic| (refine all_simAt _ _ ?_; simp only [rc_eq]; decide +kernel))

' ' '+ch+f' ' '
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rc progR CallsFdg.prog = true := by
  rw [progR_eq, CallsFdg.prog_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < {N} := by
    have := List.mem_range.1 hp
    rw [progRL_length] at this
    exact this
  show simAt p = true
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
' ' '+cases+' ' '
end Files.CallsFdgC
' ' '
open(R+'calls_fdg_inv_tab.lean','w').write(out)
print(N)
'''
STAGES['tso'] = r'''
N=5123
ch='';cases='';k=0;lo=0
while lo<N:
    n=min(100,N-lo)
    ch+=f"set_option maxRecDepth 100000 in\ntheorem jchk{k} : (List.range' {lo} {n}).all chkAt = true := by jchk\n"
    if lo+n<N: cases+=f"    by_cases h{k} : pc < {lo+n}\n    · exact List.all_eq_true.1 jchk{k} pc (hmem {lo} {n} (by omega) (by omega))\n"
    else: cases+=f"    exact List.all_eq_true.1 jchk{k} pc (hmem {lo} {n} (by omega) (by omega))\n"
    lo+=n;k+=1
out=' ' '-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_inv

/-!
# files/calls_fdg_tso.lean

The descriptor calls joined to the growing table, with the lock's
real bodies, under x86-TSO (PLAN.md, c26b; files/calls_fd_tso.lean
over files/fdg.lean).

The argument is files/fdg_foot.lean's, which is of any program with
the table's text in it and a map onto the table's places: its `Setup`
wants the check of every instruction through the map (`key`: here of
`progR`'s 5123 through the composed map `mc`, both pc maps read from
their tries, a hundred pcs a kernel evaluation) and every reachable
state beside a state of the logical program
(files/calls_fdg_inv.lean's `beside`). That is `setup`; nothing of
the footprint is argued again. The check passing says of the call
layer what files/calls_fd_tso.lean's said: the calls' own
instructions store nothing plainly and leave no window of the
table's, so the words stored plainly are the table's and the
storages', and the windows are the table's own sections at mapped
places.

## What is proved

For every TSO-reachable state `T` of `progR`, any number of CPUs:

* `calls_tso`: `T.view`, every store buffer drained, is reachable
  under SC, so every theorem of files/calls_fdg_inv.lean holds of it;
* `storage_pending_tso`, `table_pending_tso`, `count_pending_tso`,
  `unprot_tso`: what may be pending (a storage's word of a storage in
  the CPU's footprint and no other's; a table's storage or size
  likewise; a new table's count), and that every other word is in
  memory as the view has it;
* `access_out_tso`: no instruction loads or stores a word of a
  storage that is not out, in memory;
* `open_file_count_tso`, `freed_unheld_tso`: the file count in memory
  is the slots naming it in the logical state the view stands beside
  plus the references held, a CPU inside a call among the holders;
* `call_live_tso`, `call_holds_hf_tso`, `call_holds_ab_tso`: a call's
  file's count in memory is at least one while the call holds it;
* `resv_own_at_tso`: fd_commit's and fd_unreserve's stores in
  sys_pipe2's three are to a slot whose mark is set in the view (a
  mark is stored plainly, and memory has it once the storing CPU's
  buffer drains, which its release does before another CPU can take
  the lock) and which this CPU alone holds reserved.

Generated by files/calls_fdg_regen.py (the chunks; the rest is its
fixed text).
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model
open Files.Fdg (heldF heldR heldT SB isP)
open Files.Fdg.Foot (Setup protW sfoot tfoot)
open Files.CallsFdg (markStores holdsHf holdsAB CJ)

variable {n : Nat}

/-- The composed map with both pc maps read from their tries
(files/calls_fdg_tab.lean's `m_eq`, files/calls_fdg_inv_tab.lean's
`rc_eq`): the same map, for the kernel's evaluation only. -/
def mcF : RMap :=
  { keepW := CallsFdg.mF.keepW, keepL := CallsFdg.mF.keepL,
    φ := fun p => CallsFdg.mF.φ (rcF.φ p) }

theorem mc_eq : mc = mcF := by
  unfold mc mcF
  rw [CallsFdg.m_eq, rc_eq]

/-- The check at one pc of the literal program. -/
def chkAt (p : Nat) : Bool :=
  match progRL[p]? with
  | some ins => Fdg.insCheck mc.φ p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_chkAt (lo n : Nat)
    (h : seqAll (fun p ins => Fdg.insCheck mc.φ p ins) lo ((progRL.drop lo).take n) = true) :
    (List.range' lo n).all chkAt = true :=
  all_range'_seq (L := progRL) (f := fun p ins => Fdg.insCheck mc.φ p ins)
    (fun p a hc => by simp only [chkAt, hc]) (fun p hc => by simp only [chkAt, hc]) h

/-- A chunk: down the list, the composed map read from the tries. -/
macro "jchk" : tactic =>
  `(tactic| (refine all_chkAt _ _ ?_
             simp only [Fdg.insCheck, Fdg.chkWin, Fdg.chkWinA, Fdg.refsSt, Fdg.chkWinN, Fdg.nsBr,
               Fdg.ntBr, Fdg.pubSt, Fdg.chkN2, Fdg.n2Br, Fdg.chkStor, Fdg.chkP, Fdg.chkT,
               Fdg.chkRefs, mc_eq]
             decide +kernel))

' ' '+ch+' ' '
set_option maxRecDepth 100000 in
theorem key (pc : Nat) (ins : Instr) (hins : progR[pc]? = some ins) :
    Fdg.insCheck mc.φ pc ins = true := by
  rw [progR_eq] at hins
  have hp : pc < ' ' '+str(N)+' ' ' := by
    have := (List.getElem?_eq_some_iff.1 hins).1
    rw [progRL_length] at this
    exact this
  have hmem : ∀ lo len, lo ≤ pc → pc < lo + len → pc ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  have hc : chkAt pc = true := by
' ' '+cases+' ' '  simpa only [chkAt, hins] using hc

/-- `progR` with the composed map is a program files/fdg_foot.lean's
argument is of. -/
theorem setup : Setup progR mc :=
  ⟨key, fun _ h => by obtain ⟨a, j⟩ := beside h; exact ⟨a, j.ci⟩⟩

/-! ## The theorems -/

/-- **The program under TSO.** Every state it reaches under TSO has,
with its store buffers drained, a state it reaches under SC. -/
theorem calls_tso {T : SysT n} (h : ReachT progR (initT n) T) : Reach progR (init n) T.view :=
  Fdg.Foot.tso setup h

/-- A word not stored plainly is in memory as the view has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progR (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x :=
  Fdg.Foot.unprot_tso setup h hw x

/-- A pending store to a storage's word is to a storage that is out,
in the storing CPU's footprint and in no other's. -/
theorem storage_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : isP e.1) :
    ∃ x, x ≠ 0 ∧ x * 1024 ≤ e.2.1 ∧ e.2.1 < x * 1024 + 1024 ∧ T.g "slive" x = 1 ∧
      ∀ j', j' ≠ j → ¬ sfoot mc T.view j' x :=
  Fdg.Foot.storage_pending_tso setup h j e he hn

/-- A pending store to a table's storage or size is to a table in the
storing CPU's footprint and in no other's. -/
theorem table_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "stor" ∨ e.1 = "cap") :
    tfoot mc T.view j e.2.1 ∧ ∀ j', j' ≠ j → ¬ tfoot mc T.view j' e.2.1 :=
  Fdg.Foot.table_pending_tso setup h j e he hn

/-- A pending store to a count is the allocator's, of a table no
other CPU has a share of. -/
theorem count_pending_tso {T : SysT n} (h : ReachT progR (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧
    ∀ c, c ≠ j → (heldT (mc.abs (T.cpu c))).count e.2.1 = 0 :=
  Fdg.Foot.count_pending_tso setup h j e he hn

/-- No instruction loads or stores a word of a storage that is not
out, in memory, when it is about to run. -/
theorem access_out_tso {T : SysT n} (h : ReachT progR (initT n) T) (k : Fin n)
    {ins : Instr} {r : Ref} (hins : progR[(T.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (T.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ T.g "slive" x = 1 :=
  Fdg.Foot.access_out_tso setup h k hins hrf hn

theorem fcnt_unprot : ¬ protW "fcnt" := by simp [protW, isP]

/-- The open-file count in memory. -/
theorem open_file_count_tso {T : SysT n} (h : ReachT progR (initT n) T) :
    ∃ a : Sys n, CJ mc T.view a ∧ ∀ x, 1 ≤ x → T.g "fcnt" x =
      countBelow a.g "slot" x SB + cpuSum T.cpu (fun c => (heldF (mc.abs c)).count x) := by
  obtain ⟨a, j, hc⟩ := open_file_count (calls_tso h)
  refine ⟨a, j, fun x hx => ?_⟩
  rw [← unprot_tso h fcnt_unprot x]; exact hc x hx

/-- No CPU holds a file whose count in memory is zero. -/
theorem freed_unheld_tso {T : SysT n} (h : ReachT progR (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "fcnt" x = 0) (c : Fin n) : x ∉ heldF (mc.abs (T.cpu c)) :=
  freed_unheld (calls_tso h) x hx (by rw [unprot_tso h fcnt_unprot x]; exact hz) c

/-- The file a call holds is not freed under it, in memory. -/
theorem call_live_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : mc.φ (T.cpu c).pc = 733) : 1 ≤ T.g "fcnt" ((T.cpu c).l "f") := by
  rw [← unprot_tso h fcnt_unprot]; exact call_live (calls_tso h) c hp

/-- sys_dup's and sys_fcntl's file likewise. -/
theorem call_holds_hf_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsHf (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "hf" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "hf" ≠ 0 ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "hf") := by
  rw [← unprot_tso h fcnt_unprot]; exact call_holds_hf (calls_tso h) c hp

/-- sys_pipe2's two files likewise. -/
theorem call_holds_ab_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : holdsAB (mc.φ (T.cpu c).pc) = true) :
    (T.cpu c).l "fa" ∈ heldF (mc.abs (T.cpu c)) ∧ (T.cpu c).l "fb" ∈ heldF (mc.abs (T.cpu c)) ∧
      1 ≤ T.g "fcnt" ((T.cpu c).l "fa") ∧ 1 ≤ T.g "fcnt" ((T.cpu c).l "fb") := by
  rw [← unprot_tso h fcnt_unprot, ← unprot_tso h fcnt_unprot]
  exact call_holds_ab (calls_tso h) c hp

/-- fd_commit's and fd_unreserve's stores are to a slot marked in the
view and reserved by this CPU alone. -/
theorem resv_own_at_tso {T : SysT n} (h : ReachT progR (initT n) T) (c : Fin n)
    (hp : mc.φ (T.cpu c).pc ∈ markStores) :
    (T.cpu c).l "fd" < 1024 ∧
    T.view.g "prsv" (T.view.g "stor" ((T.cpu c).l "fdt") * 1024 + (T.cpu c).l "fd") = 1 ∧
    ∃ a : Sys n, CJ mc T.view a ∧
      1 ≤ (heldR (a.cpu c)).count ((T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd") ∧
      ∀ c', c' ≠ c → (T.cpu c).l "fdt" * 1024 + (T.cpu c).l "fd" ∉ heldR (a.cpu c') :=
  resv_own_at (calls_tso h) c hp

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdgC.calls_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls_tso
/-- info: 'Files.CallsFdgC.open_file_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_tso
/-- info: 'Files.CallsFdgC.call_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live_tso
/-- info: 'Files.CallsFdgC.resv_own_at_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at_tso
/-- info: 'Files.CallsFdgC.access_out_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms access_out_tso

end Files.CallsFdgC
' ' '
open(R+'calls_fdg_tso.lean','w').write(out)
'''

TWIN = {
    'calls': ('calls_fd.lean', 'calls_fdg.lean',
              "the same statements with fdg.lean's operations for fd.lean's."),
    'tab': ('calls_fd_tab.lean', 'calls_fdg_tab.lean',
            'the joined program and its map printed anew, the checks the same.'),
    'sim': ('calls_fd_sim.lean', 'calls_fdg_sim.lean',
            'the simulation, onto `progP`; the theorems read off it are in\n'
            'files/calls_fdg_ci.lean.'),
}


def twin(stage):
    """The header's note that the module is a twin, and of what."""
    old, new, what = TWIN[stage]
    t = open(R + new).read()
    a = '/-!\n# files/' + old + '\n'
    assert t.count(a) == 1
    note = ('/-!\n# files/' + new + '\n\nThe twin of files/' + old
            + ' over the growing descriptor table\n(files/fdg.lean; PLAN.md, c26b), '
            + 'written by files/calls_fdg_regen.py:\n' + what
            + "\nWhere the text below says fd.lean, its program or its operations,\n"
            + "read files/fdg.lean's with the storages' words (`progP`); the places\n"
            + "are that program's. What follows is files/" + old + "'s own\naccount.\n")
    open(R + new, 'w').write(t.replace(a, note))


if __name__ == '__main__':
    w, stage = sys.argv[1], sys.argv[2]
    os.chdir(w)
    exec(STAGES[stage].replace("' ' '", "\'\'\'"), {'R': R, '__name__': 'stage'})
    if stage in TWIN:
        twin(stage)
