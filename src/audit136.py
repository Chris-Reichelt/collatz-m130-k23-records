#!/usr/bin/env python3
"""Recompute all necessary bounds and finite searches for exactly 136 local minima."""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = "e326c17deeeac866a7c116d980a7463c035ec29a"
ROWS = ((2, 92, 94, 144), (3, 92, 97, 144), (4, 90, 103, 144), (5, 89, 107, 144), (6, 86, 114, 144))
DEPENDENCIES = {
    "collatz_research_cycle/audit134.py": "9e2b06713af1128643619a49c72be9b5f9c1f2e4bfadf2ddfcac9cfa274c3805",
    "collatz_research_135/verified_135.json": "dedfc2bb174911c3a885a1bbbb293f96ecef00677bcc48369a5ee2223c4a38f2",
    "collatz_research_135/cluster_check.cpp": "77d7328adb95cc0b8d137e393b740cf5078f1f3d6d9bfa53d3c13124735342f9",
    "collatz_research_135/cycle135_proof.txt": "7bc4966f07d28751de49b8ec7a53f386547e79ace27cd3bb808078a14a9ab6a8",
    "collatz_extension/verified_padic_133.json": "2b72254b0e50fb43228c42feee349efc30ad7ea72dac0c49f487b53dfbadeb87",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def previous_input(prior):
    for relative, expected in DEPENDENCIES.items():
        require(digest(prior / relative) == expected, "wrong dependency: " + relative)


def prefix_rows(repo, work):
    full = work / "all_hits"
    subprocess.run(["gcc", "-O3", "-fopenmp", "-I", str(repo / "src"), str(HERE / "all_hits.c"),
                    "-lgmp", "-lm", "-o", str(full)], check=True)
    results = []
    for r, b, m, _ in ROWS[:-1]:
        text = subprocess.check_output([full, str(r), str(b), str(m)], text=True)
        pattern = rf"r={r} B={b} M={m} hits=(\d+) trajectories=(\d+) unresolved=0 max_steps=(\d+)\n"
        found = re.fullmatch(pattern, text)
        require(found and found[1] == found[2], f"incomplete {r}-run enumeration")
        results.append(dict(r=r, B=b, M=m, hits=int(found[1]), unresolved=0, max_steps=int(found[3])))
    exe = work / "six_run"
    subprocess.run(["c++", "-O3", "-std=c++17", "-fopenmp", str(HERE / "six_run.cpp"),
                    "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
    starts = work / "six_starts.bin"
    text = subprocess.check_output([exe, "86", "114", "2", starts], text=True)
    found = re.fullmatch(r"B=86 M=114 k3=3\.\.107 words=10,11 hits=(\d+) unresolved=0 max_steps=(\d+)\n", text)
    require(found and starts.stat().st_size == 16 * int(found[1]), "incomplete six-run enumeration")
    results.append(dict(r=6, B=86, M=114, runs_enumerated=[10, 11], lower_runs_covered_by=5,
                        hits=int(found[1]), unresolved=0, max_steps=int(found[2]), residues_sha256=digest(starts)))
    return results


def joined_bounds(rows, delta, eps, unit, ceil):
    @cache
    def classical(b, n):
        v, accumulated = b * unit, 0
        for _ in range(n):
            accumulated += v
            v = ceil(delta * v, unit) - unit + eps
        return ceil(accumulated, unit)

    @cache
    def chain(b, n):
        bound = classical(b, n)
        for r, start, m, target in rows:
            if b <= start and n >= r:
                bound = min(bound, m - r + chain(target, n - r))
        return bound

    @cache
    def split(b, groups, n):
        if groups == 1:
            return chain(b, n)
        return max(chain(b, k) + split(b, groups - 1, n - k) for k in range(1, n - groups + 2))

    return chain, split


def intervals(cf, chain, split, scale, ceil):
    m = 136
    filtered, remaining, bounds44 = 0, [], None
    for i, (_, q, ll, lh) in enumerate(cf[:-1]):
        lam = min(abs(ll), abs(lh))
        if lam * (1 << 71) >= m * scale:
            filtered += 1
            continue
        b0 = (ceil(lam + m * scale, lam) - 1).bit_length()
        E = max(12, cf[i + 1][1].bit_length() + 2)
        upper = min(chain(b0, m), chain(b0, m - 1) + 148 * b0 * E ** 2)
        for b in (75, 81, 83, 89):
            groups = (lam * (1 << b) - m * scale) // (scale * ((1 << (b - 71)) - 1)) + 1
            if 1 <= groups <= m:
                upper = min(upper, split(b, groups, m))
        if upper >= q:
            remaining.append([i, b0, upper])
        if i == 44:
            bounds44 = upper
    return dict(filtered=filtered, remaining=remaining, K_upper_interval_44=bounds44)


def arithmetic(prior, repo):
    from audit134 import SCALE, F, ceiling, convergents, logs, rows_from_release
    baseline = rows_from_release(prior, repo)
    l2, h2 = logs(3)
    l3, h3 = logs(2)
    delta, eps = ceiling(h3 * F, l2), ceiling(SCALE * F, (1 << 71) * l2)
    require(h2 < SCALE < l3 and h3 * 5 < 6 * SCALE and h3 * 5 < 8 * l2 and delta + eps < 2 * F and eps < F,
            "log prerequisites")
    require(all(b * F + (delta - F) * (m - r) - r * F + r * eps < bn * F for r, b, m, bn in [*baseline, *ROWS]), "row growth")
    require(98 * F + (delta - F) * 80 - F + eps < 144 * F, "previous one-run short-length bound")
    cf = convergents(l2, h2, l3, h3)
    old = intervals(cf, *joined_bounds(baseline, delta, eps, F, ceiling), SCALE, ceiling)
    four = intervals(cf, *joined_bounds([*baseline, *ROWS[:-1]], delta, eps, F, ceiling), SCALE, ceiling)
    chain, split = joined_bounds([*baseline, *ROWS], delta, eps, F, ceiling)
    new = intervals(cf, chain, split, SCALE, ceiling)
    require(old["remaining"] == [[43, 81, 773608221884778239220], [44, 83, 7737773882667638082549]], "baseline frontier")
    require(four["remaining"] == [[43, 81, 773608221884778239207]], "four-row frontier")
    require(new["remaining"] == [[43, 81, 488092444794641388075]], "six-row frontier")
    p, q, ll, lh = cf[43]
    require((p, q) == (325919355854421968365, 205632218873398596256) and gcd(p, q) == 1 and 0 < ll <= lh, "lattice basis")
    b0, m = 86, 136
    E, Kmax = max(12, cf[44][1].bit_length() + 2), new["remaining"][0][2]

    def check_gate(j, b, minimum):
        first = min(chain(b0, j), chain(b0, j - 1) + 148 * b * E ** 2)
        second = min(chain(b, m - j), chain(b, m - j - 1) + 148 * b0 * E ** 2)
        require(first + second < minimum, f"unproved positional gate at {j} for {minimum}")

    weak = [71] * m
    for j in range(2, 135):
        weak[j] = 86 if j <= 7 else 144
        check_gate(j, weak[j], q)
    log_upper = sum(SCALE >> b for b in weak)
    require(q * log_upper + Kmax * lh < l2 and q <= Kmax < 3 * q, "weak-gate determinant")
    for j in range(1, m):
        check_gate(j, 86 if j <= 6 else 144, 2 * q)
    t = cf[-1][1].bit_length() - 1
    tail = (1 << m) * (41 * (t + 4) ** 2 + 10)
    require(t >= 360 and tail < 1 << t and m.bit_length() + 1 <= 10, "Laurent tail")
    return dict(finite_intervals=len(cf)-1, original=old, four_rows=four, all_rows=new,
                q44=cf[44][1], p43=p, q43=q, allowed_multipliers=[1, 2],
                determinant_LHS_upper_scaled=q * log_upper + Kmax * lh, log2_lower_scaled=l2,
                log_scale_bits=1024, tail_power=t, tail_numerator=tail)


def branch_searches(prior, work):
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env["COLLATZ_PRIOR_CYCLE"] = str(prior / "collatz_research_cycle")
    branches = {}
    for mode in ("double", "singleton", "pair"):
        folder = work / mode
        subprocess.run([sys.executable, str(HERE / "prepare136.py"), mode, str(folder)], check=True, env=env,
                       stdout=subprocess.DEVNULL)
        source = prior / "collatz_research_135/cluster_check.cpp"
        exe = folder / "search"
        subprocess.run(["c++", "-O3", "-std=c++17", "-I", str(folder), str(source), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        cases = folder / "cluster_cases.tsv"
        text = subprocess.check_output([exe, cases], text=True)
        summary = re.fullmatch(r"classes=(\d+) nodes=(\d+) direct=(\d+) survivors=(\d+)", text.splitlines()[-1])
        require(summary and int(summary[1]) == len(cases.read_text().splitlines()) == len(text.splitlines()) - 1
                and int(summary[4]) == 0, "incomplete branch " + mode)
        branches[mode] = dict(zip(("classes", "nodes", "direct", "survivors"), map(int, summary.groups())),
                              constants_sha256=digest(folder / "cluster_constants.h"), classes_sha256=digest(cases),
                              full_log_sha256=sha256(text.encode()).hexdigest())
    return branches


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=HERE.parent)
    parser.add_argument("--repo", type=Path, default=HERE.parent / "collatz-m130-k23-records")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    prior, repo = args.prior.resolve(), args.repo.resolve()
    previous_input(prior)
    sys.path.insert(0, str(prior / "collatz_research_cycle"))
    report = {"status": "PASS conditional exclusion for exactly 136 odd local minima", "prior_commit": PREVIOUS,
              "prior_input_sha256": DEPENDENCIES, "upstream_commit": "805ba3ef5342cab52f725ab7944cf4a8d321fac4",
              "upstream_scanner_sha256": "ca09faf39d455aa841ddaf590c8f986d7a0d72a40f37c397e64e378b3e94937f"}
    report["arithmetic"] = arithmetic(prior, repo)
    with tempfile.TemporaryDirectory() as tmp:
        report["cycle_specific_prefixes"] = prefix_rows(repo, Path(tmp))
        report["branches"] = branch_searches(prior, Path(tmp))
    report["source_sha256"] = {f: digest(HERE / f) for f in ("audit136.py", "all_hits.c", "six_run.cpp", "prepare136.py")}
    value = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(value)
    print(value, end="")


if __name__ == "__main__":
    main()
