#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""A frame's share count on executions (share.lean).

The test program of memory_management/page_alloc/share.lean, pc for
pc (its `prog_eq` listing), on random interleavings in which a CPU now
and then stalls for hundreds of steps, with the invariant's clauses
checked after every step: the count's equation (`cnt`), a free
frame's equal words (`free`), the latest dropper's uniqueness
(`recent`), each CPU's clauses by pc, and the two headlines, that a
held frame is live and that a sole answer is true. The run fails if
it counts no free, no share, no take from the box or no sole answer.
"""
import random, sys
NF=3
def run(seed, ncpu=4, steps=400000):
    R=random.Random(seed)
    shared=[0]*(NF+1); dropped=[0]*(NF+1); live=[0]*(NF+1); box=[0]
    C=[dict(pc=0,op=0,a=0,f=0,old=0,d=0,s=0) for _ in range(ncpu)]
    stats=dict(free=0,sole=0,share=0,take=0)
    stall=[0]*ncpu
    def H(c,x):
        n=0
        if c['a']==x: n+=1
        pc=c['pc']; f=c['f']
        if f==x and ((pc==7 and c['old']==0) or pc==8 or pc==17 or pc in(18,19) or pc in (23,41) or pc==37): n+=1
        return n
    def check(t):
        for x in range(1,NF+1):
            hs=sum(H(c,x) for c in C)
            assert shared[x]+live[x]==dropped[x]+hs+(1 if box[0]==x else 0),("E",t,x)
            assert live[x]<=1
            if live[x]==0: assert shared[x]==dropped[x],("free",t,x)
            if hs>0: assert live[x]==1,("held_live",t,x)
            rec=[c for c in C if c['pc'] in (20,21,22,38,39,40) and c['f']==x and c['d']+1==dropped[x]]
            assert len(rec)<=1,("recent",t,x)
        for c in C:
            pc=c['pc'];f=c['f'];d=c['d'];s=c['s']
            if pc in (20,21,38,39): assert f!=0 and d+1<=dropped[f]
            if pc in (21,39) and s==d: assert shared[f]==d and dropped[f]==d+1,("last",t)
            if pc in (22,40): assert shared[f]==d and dropped[f]==d+1
            if pc in (23,41): assert f!=0 and shared[f]==dropped[f] and live[f]==1
            if pc==48: assert c['a']==f!=0 and d<=dropped[f]
            if pc==49:
                assert c['a']==f!=0
                if s==d:
                    assert shared[f]==d and dropped[f]==d
                    assert sum(H(cc,f) for cc in C)==1 and box[0]!=f,("sole",t)
                    stats['sole']+=1
    for t in range(steps):
        k=R.randrange(ncpu)
        if stall[k]>0: stall[k]-=1; continue
        if R.random()<0.002: stall[k]=R.randrange(300)
        c=C[k]; pc=c['pc']; nxt=pc+1
        def br(cond,tgt): return pc+1 if cond else tgt
        if pc==0: pass
        elif pc==1: c['op']=R.randrange(5)
        elif pc==2: nxt=br(c['op']==0,13)
        elif pc==3: nxt=br(c['a']==0,12)
        elif pc==4: c['f']=R.randrange(NF+1)
        elif pc==5: nxt=br(c['f']!=0,11)
        elif pc==6:
            c['old']=live[c['f']]
            if live[c['f']]==0: live[c['f']]=1
        elif pc==7: nxt=br(c['old']==0,10)
        elif pc==8: c['a']=c['f']
        elif pc==9: nxt=10
        elif pc==10: nxt=11
        elif pc==11: nxt=12
        elif pc==12: nxt=50
        elif pc==13: nxt=br(c['op']==1,28)
        elif pc==14: nxt=br(c['a']!=0,27)
        elif pc==15: c['f']=c['a']
        elif pc==16: shared[c['f']]+=1; stats['share']+=1
        elif pc==17: c['f'],box[0]=box[0],c['f']
        elif pc==18: nxt=br(c['f']!=0,26)
        elif pc in (19,37): c['d']=dropped[c['f']]; dropped[c['f']]+=1
        elif pc in (20,38): c['s']=shared[c['f']]
        elif pc==21: nxt=br(c['s']==c['d'],25)
        elif pc==39: nxt=br(c['s']==c['d'],43)
        elif pc in (22,40): shared[c['f']]+=1
        elif pc in (23,41): live[c['f']]=0; stats['free']+=1
        elif pc==24: nxt=25
        elif pc==25: nxt=26
        elif pc==26: nxt=27
        elif pc==27: nxt=50
        elif pc==28: nxt=br(c['op']==2,33)
        elif pc==29: nxt=br(c['a']==0,32)
        elif pc==30:
            c['a']=box[0]; box[0]=0
            if c['a']: stats['take']+=1
        elif pc==31: nxt=32
        elif pc==32: nxt=50
        elif pc==33: nxt=br(c['op']==3,45)
        elif pc==34: nxt=br(c['a']!=0,44)
        elif pc==35: c['f']=c['a']
        elif pc==36: c['a']=0
        elif pc==42: nxt=43
        elif pc==43: nxt=44
        elif pc==44: nxt=50
        elif pc==45: nxt=br(c['a']!=0,50)
        elif pc==46: c['f']=c['a']
        elif pc==47: c['d']=dropped[c['f']]
        elif pc==48: c['s']=shared[c['f']]
        elif pc==49: nxt=50
        elif pc==50: nxt=0
        c['pc']=nxt
        check(t)
    return stats
for seed in range(6):
    st=run(seed, ncpu=2+seed%3)
    print(seed, st)
    assert all(v>0 for v in st.values())
