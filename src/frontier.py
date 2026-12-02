"""Compute interval and positional bounds for a specified m from the published rows."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parent


def frontier(m, repo, prior=ROOT.parent):
    sys.path[:0]=[str(prior/'cycle_next'),str(prior/'collatz_research_cycle')]
    import audit136
    from audit134 import SCALE,F,ceiling,convergents,logs,rows_from_release
    ladder=rows_from_release(prior,repo)
    l2,h2=logs(3);l3,h3=logs(2)
    delta=ceiling(h3*F,l2);eps=ceiling(SCALE*F,(1<<71)*l2)
    rows=[*ladder,*audit136.ROWS]
    chain,split=audit136.joined_bounds(rows,delta,eps,F,ceiling)
    cf=convergents(l2,h2,l3,h3)
    survivors=[]
    cutoff_count=0
    for i,(p,q,ll,lh) in enumerate(cf[:-1]):
        lam=min(abs(ll),abs(lh))
        if lam*(1<<71)>=m*SCALE:
            cutoff_count+=1
            continue
        init=(ceiling(lam+m*SCALE,lam)-1).bit_length()
        E=max(12,cf[i+1][1].bit_length()+2)
        upper=min(chain(init,m),chain(init,m-1)+148*init*E**2)
        for b in (75,81,83,86,89,90,92,98,144):
            groups=(lam*(1<<b)-m*SCALE)//(SCALE*((1<<(b-71))-1))+1
            if 1<=groups<=m:upper=min(upper,split(b,groups,m))
        if upper<q:continue
        minimum=86 if init<=86 else init
        def gates(mult):
            def possible(j,b):
                first=min(chain(minimum,j),chain(minimum,j-1)+148*b*E**2)
                second=min(chain(b,m-j),chain(b,m-j-1)+148*minimum*E**2)
                return first+second<mult*q
            return [71]+[next((b for b in (247,144,98,92,90,89,86,83,81,75) if possible(j,b)),71) for j in range(1,m)]
        weak=gates(1)
        det=q*sum(SCALE>>b for b in weak)+upper*max(abs(ll),abs(lh))<l2
        item=dict(index=i,initial=init,Kmax=upper,q=q,lambda_sign=1 if ll>0 else -1,det=det,gates={})
        for a in range(1,upper//q+1):
            item['gates'][a]=[(b,len(list(g))) for b,g in groupby(gates(a))]
        survivors.append(item)
    tail_t=cf[-1][1].bit_length()-1
    tail=(1<<m)*(41*(tail_t+4)**2+10)
    assert m.bit_length()+1<=10 and tail_t>=360
    return dict(m=m,finite_intervals=len(cf)-1,cutoff_count=cutoff_count,survivors=survivors,tail_power=tail_t,tail_numerator=tail,tail_pass=tail<1<<tail_t)

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('m',type=int)
    ap.add_argument('--repo',type=Path,default=ROOT.parent/'collatz-m130-k23-records')
    ap.add_argument('--prior',type=Path,default=ROOT.parent)
    args=ap.parse_args()
    print(json.dumps(frontier(args.m,args.repo,args.prior),indent=2))
