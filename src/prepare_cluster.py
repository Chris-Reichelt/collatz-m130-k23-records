"""Generate directed integer bounds and congruence classes for one m=135 case."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import os
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, os.environ.get("COLLATZ_PRIOR_CYCLE", str(ROOT.parent / "collatz_research_cycle")))
from audit134 import SCALE, ceiling, convergents, logs

F = 1 << 52
J = 1 << 32
Q = Fraction


def ceil(x):
    return -((-x.numerator) // x.denominator)


def floor(x):
    return x.numerator // x.denominator


def array(values):
    return "{" + ",".join(str(x) + "ULL" for x in values) + "}"


def matrix(value):
    return "{\n" + ",\n".join(array(value(t, s) for s in range(76)) for t in range(76)) + "\n}"


def prepare(mode, output):
    l2, h2 = logs(3)
    l3, h3 = logs(2)
    p, q, lo, hi = convergents(l2, h2, l3, h3)[43]
    lam_lo, lam_hi = Q(lo, SCALE), Q(hi, SCALE)
    assert p == 325919355854421968365 and q == 205632218873398596256 and lam_lo > 0
    if mode == "singleton":
        gates = [0, 81, 89, 90, 92, 92, 98] + [144] * 127 + [81]
        sigma, run_count = Q(1, 1 << 81), 7
    else:
        gates = [0, 89, 90, 92, 92, 98] + [144] * 128
        sigma, run_count = Q(1, 1 << 144), 6
    remainder = [sum(Q(1, 1 << b) for b in gates[j:]) for j in range(len(gates))]
    assert lam_lo > remainder[1]
    lower = floor(Q(J, F) / (lam_hi + sigma))
    upper = [ceil(Q(J, F) / (lam_lo - remainder[j])) for j in range(1, run_count + 1)]
    assert max(lower, *upper) < 1 << 55
    header = [
        f"const int run_count={run_count};",
        "const int gates[]={" + ",".join(map(str, gates[:run_count + 1])) + "};",
        f"const uint64_t lower_coeff={lower}ULL;",
        "const uint64_t upper_coeff[]=" + array(upper) + ";",
        "const uint64_t term[76][76]=" + matrix(lambda t, s: min(8 * F, (F << t) // 3 ** (s + 1))) + ";",
        "const uint64_t sup[76][76]=" + matrix(lambda t, s: min(8 * F, ceiling(F << t, 3 ** s))) + ";",
    ]
    output.mkdir(exist_ok=True, parents=True)
    (output / "cluster_constants.h").write_text("\n".join(header) + "\n")
    cases = []
    if mode == "singleton":
        lower_y = max(1 << 71, ceil(1 / (lam_hi + sigma) - 1))
        upper_y = floor(1 / (lam_lo - remainder[1]))
        assert upper_y < 1 << 74
        cases.append((0, 0, 0, 1, lower_y, upper_y, 0, 0))
    else:
        # w+1 <= 2^81 and y>=2^71 force k<=81 and l<=60.
        assert 2 ** (61 + 71 + 81) > 3 ** 81 * 2 ** 81
        for k in range(1, 82):
            mod = 3 ** k
            for l in range(1, 61):
                beta, e = Q(mod, 1 << (k + l)), Q(1, 1 << l)
                a = beta - e
                lower_y = max(1 << 71, ceil((1 + a) / (lam_hi + sigma) - 1),
                              ceil(beta * ((1 << 71) + 1) - e))
                upper_y = min((1 << 81) - 1, floor(a + (1 + a) / (lam_lo - remainder[1])),
                              floor(beta * (1 << 81) - e))
                if lower_y > upper_y:
                    continue
                base = (-pow(2, -l, mod)) % mod
                if base > upper_y or (upper_y - base) // mod < ceiling(lower_y - base, mod):
                    continue
                assert 0 < a < 1025
                # If the original step is too large to matter, only base is in range.
                cases.append((k, l, base, min(mod, (1 << 82) + 1), lower_y, upper_y, floor(F * a), ceil(F * a)))
    (output / "cluster_cases.tsv").write_text("".join(" ".join(map(str, row)) + "\n" for row in cases))
    return len(cases)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("singleton", "pair"))
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    print(prepare(args.mode, args.output or ROOT / args.mode), "nonempty parameter classes")
