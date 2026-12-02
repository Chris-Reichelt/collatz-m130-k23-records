"""Enumerate the two terminal odd/even sequences with small first and last minima."""
F = 1 << 52
FIX = 1 << 120
LOW, HIGH = 1 << 71, (1 << 86) - 1


def floor(q):
    return q.numerator // q.denominator


def ceil(q):
    return -((-q.numerator) // q.denominator)


def generate(lower_denom, upper_denom, medium=False):
    w_floor, w_high = ((1<<86), (1<<92)-1) if medium else (LOW, HIGH)
    k1max, k2max = (92, 86) if medium else (86, 137)
    # z>=2^71 gives l1<=77 even when w<2^92.
    l1max = 77 if medium else 70
    coeff_lo = floor(FIX / lower_denom)
    coeff_hi = ceil(FIX / upper_denom)
    cases = []
    powers = [3 ** k for k in range(224)]
    # After one sequence from w<2^86, z+1<=(3/2)^86*2^86+1<2^137.
    assert powers[86] + 1 < (1 << 137)
    assert powers[86] < 1 << (71+71)
    assert powers[92] < 1 << (71+78)
    for total_k in range(2, k1max+k2max+1):
        mod = powers[total_k]
        for t in range(max(total_k+2, mod.bit_length()-16), mod.bit_length()+(23 if medium else 17)):
            # In the small-small case 2^-16<beta<2^15. With a medium
            # first endpoint the weaker lower bound is 2^-22.
            length = t - total_k
            denominator = 1 << t
            inv = pow(denominator, -1, mod)
            wmin = mod*w_floor
            wmax = mod*w_high
            for k1 in range(max(1,total_k-k2max), min(k1max,total_k-1)+1):
                k2 = total_k-k1
                ck2 = powers[k2]
                c1 = powers[k1]-(1<<k1)
                fixed = ck2*c1
                step = ck2-(1<<k2)
                for l1 in range(1,min(l1max,length-1)+1):
                    # General composition A'num=3^k A_num+(3^k-2^k)2^T.
                    num = fixed+(step << (k1+l1))
                    residue = (num*inv) % mod
                    if residue > HIGH:
                        continue
                    # Arithmetic is deliberately rounded outward. The
                    # lower and upper endpoints only need to contain y.
                    lower = max(LOW, (wmin+num)//denominator,
                                (((denominator+num)*coeff_lo) >> (t+120))-1)
                    upper = min(HIGH, (wmax+num)//denominator,
                                (((denominator+num)*coeff_hi + num*FIX) >> (t+120))+1)
                    if lower>upper or residue>upper:
                        continue
                    if (upper-residue)//mod < -((residue-lower)//mod):
                        continue
                    assert 0<num<(1<<16)*denominator
                    cases.append((len(cases)+1,0,residue,min(mod,(1<<87)+1),lower,upper,
                                  (F*num)//denominator,-((-F*num)//denominator)))
    return cases
