#!/usr/bin/env python3
"""Replay the five predecessor gates and both branches of the last 135-minimum pair."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ROWS = ((2, 92, 94), (3, 92, 97), (4, 90, 103), (5, 89, 107))
PRIOR_HASH = "b6ef30032f883bd9c745391dbbfff0b0904d8cb3fd126e398c0e298334896393"
ARITHMETIC_HASH = "9e2b06713af1128643619a49c72be9b5f9c1f2e4bfadf2ddfcac9cfa274c3805"
SCANNER_HASH = "ca09faf39d455aa841ddaf590c8f986d7a0d72a40f37c397e64e378b3e94937f"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=ROOT.parent / "collatz_research_cycle")
    parser.add_argument("--repo", type=Path, default=ROOT.parent / "collatz-m130-k23-records")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--log-dir", type=Path)
    args = parser.parse_args()
    prior = args.prior.resolve()
    repo = args.repo.resolve()
    check(digest(prior / "verified_135_frontier.json") == PRIOR_HASH, "wrong m135 frontier data")
    check(digest(prior / "audit134.py") == ARITHMETIC_HASH, "wrong rational arithmetic source")
    check(digest(repo / "src/terras_super_ladder.c") == SCANNER_HASH, "wrong upstream scanner")
    env = os.environ.copy()
    env["COLLATZ_PRIOR_CYCLE"] = str(prior)
    env.pop("PYTHONOPTIMIZE", None)
    sys.path.insert(0, str(prior))
    from audit134 import SCALE, F, logs, ceiling
    l2, _ = logs(3)
    _, h3 = logs(2)
    delta = ceiling(h3 * F, l2)
    eps = ceiling(F * SCALE, (1 << 71) * l2)

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        logdir = args.log_dir or work
        logdir.mkdir(parents=True, exist_ok=True)
        binary = work / "short_gates"
        subprocess.run(["gcc", "-std=gnu11", "-O3", "-fopenmp", "-I", str(repo / "src"),
                        str(ROOT / "short_gates.c"), "-lgmp", "-lm", "-o", str(binary)], check=True)
        rows = []
        value = subprocess.check_output([sys.executable, str(ROOT / "one_run_gate.py")], text=True, env=env)
        match = re.fullmatch(r"r=1 B=98 min_odd=(\d+) starts=(\d+) reached_144=(\d+) unresolved=(\d+) max_extra_steps=(\d+)\n", value)
        check(match and int(match[4]) == 0, "single sequence gate failed")
        rows.append(dict(zip(("minimum_k", "starts", "reached_144", "unresolved", "max_extra_steps"), map(int, match.groups())), r=1, B=98))
        (logdir / "one_run_gate.log").write_text(value)
        lines = []
        for r, b, m in ROWS:
            check(b * F + (delta - F) * (m - r) - r * F + r * eps < 144 * F, f"growth gate {r}")
            out = subprocess.check_output([binary, *map(str, (r, b, m))], text=True)
            match = re.fullmatch(r"r=(\d+) B=(\d+) M=(\d+) hits=(\d+) trajectories=(\d+) reached_144=(\d+) unresolved=(\d+) max_extra_steps=(\d+)\n", out)
            check(match and tuple(map(int, match.groups()[:3])) == (r, b, m)
                  and int(match[4]) == int(match[5]) and int(match[7]) == 0, f"exception check {r}")
            fields = ("r", "B", "M", "hits", "trajectories", "reached_144", "unresolved", "max_extra_steps")
            rows.append(dict(zip(fields, map(int, match.groups()))))
            lines.append(out)
        (logdir / "local_gates.log").write_text("".join(lines))
        branches = {}
        for mode in ("pair", "singleton"):
            branch = work / mode
            subprocess.run([sys.executable, str(ROOT / "prepare_cluster.py"), mode, str(branch)], check=True, env=env, stdout=subprocess.DEVNULL)
            executable = branch / "check"
            subprocess.run(["c++", "-O3", "-std=c++17", "-I", str(branch), str(ROOT / "cluster_check.cpp"),
                            "-lgmpxx", "-lgmp", "-o", str(executable)], check=True)
            cases = (branch / "cluster_cases.tsv").read_text().splitlines()
            out = subprocess.check_output([executable, branch / "cluster_cases.tsv"], text=True)
            lines = out.splitlines()
            match = re.fullmatch(r"classes=(\d+) nodes=(\d+) direct=(\d+) survivors=(\d+)", lines[-1])
            check(match and int(match[1]) == len(cases) == len(lines) - 1 and int(match[4]) == 0, mode)
            branches[mode] = dict(zip(("classes", "nodes", "direct", "survivors"), map(int, match.groups())))
            branches[mode]["classes_sha256"] = digest(branch / "cluster_cases.tsv")
            branches[mode]["constants_sha256"] = digest(branch / "cluster_constants.h")
            (logdir / (mode + "_scan.log")).write_text(out)
    report = {"status": "PASS conditional exclusion for exactly 135 odd local minima",
              "prior_frontier_sha256": PRIOR_HASH, "upstream_scanner_sha256": SCANNER_HASH,
              "upstream_log_arithmetic_sha256": ARITHMETIC_HASH,
              "K": 205632218873398596256, "K_plus_L": 325919355854421968365,
              "local_gates": rows, "branches": branches,
              "source_sha256": {name: digest(ROOT / name) for name in
                                ("short_gates.c", "one_run_gate.py", "prepare_cluster.py", "cluster_check.cpp", "audit135.py")}}
    output = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
