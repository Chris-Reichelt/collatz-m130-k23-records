#!/usr/bin/env python3
"""Audit m=134 using the published 22-row evidence and an exact parity search."""
import argparse
from functools import cache
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 1024
F = 1 << 76
FIXED = 1 << 60
J = 1 << 32


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def ceiling(n, d):
    need(d > 0, "positive divisor required")
    return -(-n // d)


def logs(q):
    """Bounds on SCALE*log((q+1)/(q-1)) by the positive atanh series."""
    lower = 0
    power = q
    for j in range(530):
        lower += 2*SCALE // ((2*j+1)*power)
        power *= q*q
    need(2*SCALE*q*q < 1061*power*(q*q-1), "log tail")
    return lower, lower+531


def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()


def rows_from_release(release, repo):
    ext = release / "collatz_extension"
    old = release / "collatz_followup"
    ref = json.loads((ext / "verified_padic_133.json").read_text())
    commit = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    need(commit == ref["upstream_commit"] == "805ba3ef5342cab52f725ab7944cf4a8d321fac4", "upstream commit")
    auditor = repo / "src/audit_m130_arb.c"
    need(hash_file(auditor) == ref["upstream_auditor_sha256"] == "e422514e7de2de14d01ce94207d91abc0a0b4bff0b1a10eca061a8c042133081", "upstream ladder")
    need(hash_file(repo / "src/terras_super_ladder.c") == ref["upstream_scanner_sha256"] == "ca09faf39d455aa841ddaf590c8f986d7a0d72a40f37c397e64e378b3e94937f", "upstream scanner")
    table = re.search(r"static const Step lad81\[\] = \{(.*?)\};", auditor.read_text(), re.S)[1]
    ladder = [tuple(map(int, fields)) for fields in re.findall(r"\{(\d+), (\d+), (\d+), (\d+)\}", table)]
    need(len(ladder)==20 and ladder[0][1]==81, "first 20 rows")
    for i,(r,b,m,bn) in enumerate(ladder,1):
        path=old/f"row_{i}.log"
        pattern=(rf"start row={i} r={r} B={b} M={m} Bnext={bn} threads=4\n"
                 rf"done row={i} hits=0 elapsed_s=\d+\.\d+ maxrss_kib=\d+\n")
        need(re.fullmatch(pattern,path.read_text()) and
             hash_file(path)==ref["recorded_prefix_completions"][i-1]["sha256"], f"base log {i}")
    new_rows = [(2,1133058,1133110,1795882),(2,1795882,1795934,2846433)]
    for i,(r,b,m,bn) in enumerate(new_rows,21):
        path=ext/("row_21.log" if i==21 else "dev/check_row22.log")
        start="start r=2" if i==21 else "sampled start"
        end="done" if i==21 else "sampled done"
        pattern=rf"{start} B={b} M={m} threads=4\n{end} hits=0 elapsed_s=\d+\.\d+ maxrss_kib=\d+\n"
        entry = ref["extension_rows"][i-21]
        need((entry["r"],entry["B"],entry["M"],entry["Bnext"])==(r,b,m,bn),f"extension table {i}")
        need(re.fullmatch(pattern,path.read_text()) and hash_file(path)==entry["log_sha256"],f"extension log {i}")
        ladder.append((r,b,m,bn))
    return ladder


def convergents(l2,h2,l3,h3):
    a,b,c,d = l3,h2,h3,l2
    p0,p1,q0,q1 = 0,1,1,0
    rows = []
    for _ in range(220):
        digit = a//b
        need(digit==c//d,"uncertain digit")
        p0,p1,q0,q1 = p1,digit*p1+p0,q1,digit*q1+q0
        low,high = p1*l2-q1*h3,p1*h2-q1*l3
        need(low>0 or high<0,"uncertain sign")
        rows.append((p1,q1,low,high))
        a,b,c,d = d,c-digit*d,b,a-digit*b
    return rows


def make_table(path, lambda_lo, lambda_hi, remainder):
    sigma = SCALE >> 144
    coeff_lo = J*SCALE // (FIXED*(lambda_hi+sigma))
    coeff_hi = [ceiling(J*SCALE,FIXED*(lambda_lo-rem)) for rem in remainder[1:7]]
    cap = 4*FIXED
    need(max(coeff_hi)<1<<46 and coeff_lo>0, "coefficient width")
    def array(fn):
        return ",\n".join("{"+",".join(str(fn(t,s))+"ULL" for s in range(76))+"}" for t in range(76))
    term = array(lambda t,s:min(cap,(FIXED<<t)//3**(s+1)))
    sup = array(lambda t,s:min(cap,ceiling(FIXED<<t,3**s)))
    path.write_text(f"const uint64_t lower_coeff={coeff_lo}ULL;\n"
                    +"const uint64_t upper_coeff[6]={"+",".join(map(str,coeff_hi))+"};\n"
                    +"const uint64_t term[76][76]={"+term+"};\n"
                    +"const uint64_t sup[76][76]={"+sup+"};\n")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--release", type=Path, default=ROOT.parent)
    ap.add_argument("--repo", type=Path, default=ROOT.parent/"collatz-m130-k23-records")
    ap.add_argument("--output", type=Path)
    args=ap.parse_args()
    ladder=rows_from_release(args.release,args.repo)
    l2,h2=logs(3)
    l3,h3=logs(2)
    delta=ceiling(h3*F,l2)
    eps=ceiling(SCALE*F,(1<<71)*l2)
    need(h2<SCALE<l3 and h3*5<6*SCALE and h3*5<8*l2 and delta+eps<2*F,"log prerequisites")
    need(eps<F and 91*delta-F+eps<144*F, "one-step gate")
    for i,(r,b,m,bn) in enumerate(ladder):
        need(i==0 or b==ladder[i-1][3],"ladder discontinuity")
        need(b*F+(delta-F)*(m-r)-r*F+r*eps<bn*F,"ladder growth")

    @cache
    def classical(b,length):
        v,total=b*F,0
        for _ in range(length):
            total+=v
            v=ceiling(delta*v,F)-F+eps
        return ceiling(total,F)

    @cache
    def bound(b,length):
        best=classical(b,length)
        start=next((i for i,row in enumerate(ladder) if row[1]>=b),len(ladder))
        if start==len(ladder): return best
        rest=length
        mass=0
        end=ladder[start][1]
        for r,_,m,bn in ladder[start:]:
            if r>rest: break
            mass+=m-r
            rest-=r
            end=bn
        return min(best,mass+classical(end,rest))

    m=134
    @cache
    def parts(b,s,n):
        if s==1: return bound(b,n)
        return max(parts(b,s-1,n-i)+bound(b,i) for i in range(1,n-s+2))

    cf=convergents(l2,h2,l3,h3)
    unresolved=[]
    filtered=0
    for n,(p,q,ll,lh) in enumerate(cf[:-1]):
        lam=min(abs(ll),abs(lh))
        if lam*(1<<71)>=m*SCALE:
            filtered+=1
            continue
        bits=(ceiling(lam+m*SCALE,lam)-1).bit_length()
        exp=max(12,cf[n+1][1].bit_length()+2)
        odd_ub=min(bound(bits,m),bound(bits,m-1)+148*bits*exp**2)
        for b in (75,81,83,89):
            s=(lam*(1<<b)-m*SCALE)//(SCALE*((1<<(b-71))-1))+1
            if 1<=s<=m: odd_ub=min(odd_ub,parts(b,s,m))
        if odd_ub>=q: unresolved.append((n,bits,odd_ub))
    need(unresolved==[(43,81,307952045914398171629)], "unexpected frontier")
    _,initial,K_upper=unresolved[0]
    p,q,lambda_lo,lambda_hi=cf[43]
    need(q==205632218873398596256 and p==325919355854421968365 and 0<lambda_lo<=lambda_hi, "target interval")
    power=cf[-1][1].bit_length()-1
    tail=(1<<m)*(41*(power+4)**2+10)
    need(power>=360 and tail<1<<power and m.bit_length()+1<=10,"Laurent tail")
    exp=max(12,cf[44][1].bit_length()+2)
    gates=[0]+[81]*5+[144]*128
    margins=[]
    for j in range(1,m):
        b=gates[j]
        P0=148*initial*exp**2
        Pj=148*b*exp**2
        left=min(bound(initial,j),bound(initial,j-1)+Pj)
        right=min(bound(b,m-j),bound(b,m-j-1)+P0)
        need(left+right<q,f"gate at {j}")
        margins.append(q-left-right)
    gates[5]=91
    rem=[sum((SCALE>>g) for g in gates[j:]) for j in range(m)]
    global_lambda_upper=(SCALE>>71)+rem[1]
    detmax=q*global_lambda_upper+K_upper*lambda_hi
    need(detmax<l2 and gcd(p,q)==1 and q<=K_upper<2*q,"lattice determinant")
    need(lambda_lo>rem[1] and SCALE<(1<<74)*(lambda_lo-rem[1]),"x0 upper cutoff")
    need((1<<74)*lambda_hi<2*(SCALE-lambda_hi), "D<2")
    need((1<<75)*3**75 < (1<<121)*(1<<75), "3^75 width")
    need(((1<<74)+1)*3**75 < (1<<121)*(1<<75), "orbit width")
    source=ROOT/"prefix134.cpp"
    with tempfile.TemporaryDirectory() as work:
        wd=Path(work)
        make_table(wd/"prefix_constants.h",lambda_lo,lambda_hi,rem)
        binary=wd/"prefix134"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra","-I",str(wd),str(source),
                        "-lgmpxx","-lgmp","-o",str(binary)],check=True)
        scanner=subprocess.check_output([str(binary)],text=True)
    match=re.fullmatch(r"nodes=(\d+) max_depth=(\d+) direct_nodes=(\d+) candidates=(\d+) rejected=(\d+) survivors=(\d+)\n",scanner)
    need(match and int(match[4])==int(match[5]) and int(match[6])==0,"nonempty candidate set")
    report={"status":"PASS conditional exclusion of m=134, extending published m<=133",
            "finite_intervals":219,"threshold_filtered":filtered,
            "other_intervals_closed_by_existing_bounds":218-filtered,
            "newly_closed_index":43,"K_upper_before_refinement":K_upper,
            "K":q,"K_plus_L":p,"q_next":cf[44][1],
            "tested_gate_positions":len(margins),"smallest_gate_margin":min(margins),
            "gate_ranges":{"1..4":81,"5":91,"6..133":144},
            "tail_t":power,"tail_numerator":tail,"tail_denominator":1<<power,
            "reciprocal_start_upper":ceiling(SCALE,lambda_lo-rem[1]),
            "parity_search":dict(zip(("nodes","max_depth","direct_nodes","candidates","rejected","survivors"),map(int,match.groups()))),
            "scanner_sha256":hash_file(source)}
    output=json.dumps(report,indent=2)+"\n"
    if args.output:args.output.write_text(output)
    print(output,end="")

if __name__=="__main__": main()
