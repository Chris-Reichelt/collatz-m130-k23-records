"""Check the 98-bit predecessor gate by listing all sufficiently long odd runs."""
from pathlib import Path
import os
import sys
sys.path.insert(0,os.environ.get("COLLATZ_PRIOR_CYCLE",str(Path(__file__).resolve().parents[1]/"collatz_research_cycle")))
from audit134 import F,SCALE,ceiling,logs
l2,h2=logs(3);l3,h3=logs(2)
delta=ceiling(F*h3,l2);eps=ceiling(F*SCALE,(1<<71)*l2)
B=98
lim=next(k for k in range(B+1) if B*F+(delta-F)*k-F+eps>=144*F)
def check():
 starts=large=bad=worst=0
 for k in range(lim,B+1):
  for d in range(1,(1<<(B-k))+1,2):
   starts+=1
   y=3**k*d-1
   y//=y&-y
   if y<1<<144:continue
   large+=1
   steps=0
   while y>=1<<71 and steps<100000:
    y=(3*y+1)//2 if y%2 else y//2
    steps+=1
   worst=max(worst,steps)
   bad+=y>=1<<71
 return starts,large,bad,worst
if __name__=='__main__':
 s,h,b,w=check()
 print(f'r=1 B=98 min_odd={lim} starts={s} reached_144={h} unresolved={b} max_extra_steps={w}')
 assert not b
