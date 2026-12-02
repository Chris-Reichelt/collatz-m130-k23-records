"""Generate directed integer bounds and congruence classes for one m=137 case."""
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
    # All arrays use n=m-1-h, where h terminal sequences are peeled.
    # hard is the first index with a 144-bit minimum.
    multiple, h, hard, high_count, terminal = {
        "uniform": (1,0,7,129,[86]),
        "one_alone": (1,0,9,126,[86,86]),
        "one_adjacent_high": (1,1,8,127,[92]),
        "one_adjacent_medium": (1,2,8,127,[]),
        "one_span_two": (1,2,7,128,[]),
        "two_alone": (2,0,8,128,[86]),
        "two_adjacent": (2,1,7,129,[]),
        "three_alone": (3,0,7,130,[]),
    }[mode]
    lam_lo *= multiple
    lam_hi *= multiple
    gates=[0]+[86]*(hard-7)+[86,89,90,92,92,98]+[144]*high_count+terminal
    assert (mode=="uniform" or len(gates)==137-h) and gates[hard]==144
    sigma,run_count=Q(1,1<<gates[-1]),hard
    remainder = [sum(Q(1, 1 << b) for b in gates[j:]) for j in range(len(gates))]
    if mode == "uniform":
        # All m>=13. Bound the tail at and beyond x_7 by a single
        # reciprocal-mass hypothesis, and keep x_7,...,x_12>=2^144.
        lam_lo, lam_hi=Q(430,1<<82),Q(431,1<<82)
        remainder=[sum(Q(1,1<<gates[i]) for i in range(j,hard))+Q(1,1<<86) for j in range(hard+1)]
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
    if h == 0:
        residual_lower_y = ceil(1 / (lam_hi + sigma) - 1)
        if mode == "uniform":
            assert residual_lower_y > 1 << 71
        lower_y = max(1 << 71, residual_lower_y)
        upper_y = floor(1 / (lam_lo - remainder[1]))
        assert upper_y < 1 << 74
        cases.append((0, 0, 0, 1, lower_y, upper_y, 0, 0))
    elif h == 1:
        # w+1 <= 2^86 and y>=2^71 force k<=86 and l<=70.
        assert 2 ** (71 + 71 + 86) > 3 ** 86 * 2 ** 86
        for k in range(1, 87):
            mod = 3 ** k
            for l in range(1, 71):
                beta, e = Q(mod, 1 << (k + l)), Q(1, 1 << l)
                a = beta - e
                lower_y = max(1 << 71, ceil((1 + a) / (lam_hi + sigma) - 1),
                              ceil(beta * ((1 << 71) + 1) - e))
                upper_y = min((1 << 86) - 1, floor(a + (1 + a) / (lam_lo - remainder[1])),
                              floor(beta * (1 << 86) - e))
                if lower_y > upper_y:
                    continue
                base = (-pow(2, -l, mod)) % mod
                if base > upper_y or (upper_y - base) // mod < ceiling(lower_y - base, mod):
                    continue
                assert 0 < a < (1 << 16)
                # If the original step is too large to matter, only base is in range.
                cases.append((k, l, base, min(mod, (1 << 87) + 1), lower_y, upper_y, floor(F * a), ceil(F * a)))
    else:
        from two_step import generate
        cases = generate(lam_hi+sigma,lam_lo-remainder[1], mode == "one_adjacent_medium")
    # Any branching node has at least 33 feasible values spaced mod*2^t.
    # Check state/depth bounds individually, including larger pair starts.
    for _, _, base, mod, lower_y, upper_y, _, _ in cases:
        quotient = (upper_y-lower_y)//(32*mod)
        if not quotient:
            continue
        last_t = quotient.bit_length()-1
        assert last_t < 75
        assert (upper_y+1)*3**last_t < (1<<125)*2**last_t
    (output / "cluster_cases.tsv").write_text("".join(" ".join(map(str, row)) + "\n" for row in cases))
    return len(cases)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("uniform","one_alone","one_adjacent_high","one_adjacent_medium","one_span_two","two_alone","two_adjacent","three_alone"))
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    print(prepare(args.mode, args.output or ROOT / args.mode), "nonempty parameter classes")
