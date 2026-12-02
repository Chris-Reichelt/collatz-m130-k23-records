#!/usr/bin/env python3
"""Replay the m=137 frontier, seven cluster searches, and the all-m logarithmic-band check."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip
import json
import os
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PREVIOUS="9d1efae1305bfe6563ebf62881701e795226fffa"
DEPENDENCIES={
    "cycle_next/audit136.py":"f716eac76290941776bb4863f5ca7822f3d4fd468978b7afb741a4ba87c9331e",
    "cycle_next/verified_136.json":"a8e3946f67d3cef58046df840bec5a2729aff858b7f558255d26992c92aa4709",
    "collatz_research_135/cluster_check.cpp":"77d7328adb95cc0b8d137e393b740cf5078f1f3d6d9bfa53d3c13124735342f9",
    "collatz_research_cycle/audit134.py":"9e2b06713af1128643619a49c72be9b5f9c1f2e4bfadf2ddfcac9cfa274c3805",
}
MODES=("one_alone","one_adjacent_high","one_adjacent_medium","one_span_two","two_alone","two_adjacent","three_alone","uniform")
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def require(ok,message):
    if not ok:raise ValueError(message)

def audited_frontier(prior,repo):
    from frontier import frontier
    result=frontier(137,repo,prior)
    require(result["finite_intervals"]==219 and result["tail_pass"],"incomplete tail")
    remaining=result["survivors"]
    require(len(remaining)==1,"frontier size")
    row=remaining[0]
    require(row["index"]==43 and row["initial"]==81 and row["q"]==205632218873398596256 and
            row["Kmax"]==773608221884778239213 and row["det"] and row["lambda_sign"]==1,"wrong remaining interval")
    require(row["Kmax"]//row["q"]==3,"unexpected lattice points")
    for a in (1,2,3):
        gates=[b for b,count in row["gates"][a] for _ in range(count)]
        require(len(gates)==137,"positional coverage")
        low=4-a
        high=10-a
        end=133+a
        require(all(b>=86 for b in gates[low:high]),"small-anchor separation")
        require(all(b>=144 for b in gates[high:end+1]),"high positional gates")
    return result

def run_branch(mode,prior,work,logdir):
    env=os.environ.copy()
    env.pop("PYTHONOPTIMIZE",None)
    env["PYTHONDONTWRITEBYTECODE"]="1"
    env["COLLATZ_PRIOR_CYCLE"]=str(prior/"collatz_research_cycle")
    folder=work/mode
    subprocess.run([sys.executable,str(HERE/"prepare137.py"),mode,str(folder)],check=True,env=env,stdout=subprocess.DEVNULL)
    executable=folder/"check"
    source=prior/"collatz_research_135/cluster_check.cpp"
    subprocess.run(["c++","-O3","-std=c++17","-I",str(folder),str(source),"-lgmpxx","-lgmp","-o",str(executable)],check=True)
    cases=folder/"cluster_cases.tsv"
    result=subprocess.check_output([executable,cases])
    summary=re.fullmatch(rb"classes=(\d+) nodes=(\d+) direct=(\d+) survivors=(\d+)",result.splitlines()[-1])
    with cases.open() as f:
        count=sum(1 for _ in f)
    require(summary and int(summary[1])==count==result.count(b"\n")-1 and int(summary[4])==0,mode)
    if logdir:
        with (logdir/(mode+".log.gz")).open("wb") as file:
            with gzip.GzipFile(filename="",mode="wb",fileobj=file,mtime=0) as output:
                output.write(result)
    return dict(zip(("classes","nodes","direct","survivors"),map(int,summary.groups())),
                classes_sha256=digest(cases),constants_sha256=digest(folder/"cluster_constants.h"),
                full_log_sha256=sha256(result).hexdigest())

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--prior",type=Path,default=HERE.parent)
    parser.add_argument("--repo",type=Path,default=HERE.parent/"collatz-m130-k23-records")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--log-dir",type=Path)
    args=parser.parse_args();prior=args.prior.resolve()
    for name,value in DEPENDENCIES.items():require(digest(prior/name)==value,"unmatched prior input "+name)
    arith=audited_frontier(prior,args.repo.resolve())
    if args.log_dir:args.log_dir.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        outputs={mode:run_branch(mode,prior,Path(tmp),args.log_dir) for mode in MODES}
    uniform=outputs.pop("uniform")
    report={"status":"PASS conditional exclusion for exactly 137 local minima; independent all-m logarithmic-band obstruction",
            "prior_commit":PREVIOUS,"prior_input_sha256":DEPENDENCIES,"frontier":arith,"branches":outputs,
            "all_m_band":{"m_at_least":13,"lambda_numerators":[430,431],"lambda_denominator_power":82,
                          "lower_gates_1_to_12":[86,89,90,92,92,98]+[144]*6,
                          "excluded_tail_reciprocal_mass_at_most":"2^-86","search":uniform},
            "source_sha256":{p:digest(HERE/p) for p in ("audit137.py","frontier.py","prepare137.py","two_step.py")}}
    result=json.dumps(report,indent=2)+"\n"
    if args.output:args.output.write_text(result)
    print(result,end="")

if __name__=="__main__":main()
