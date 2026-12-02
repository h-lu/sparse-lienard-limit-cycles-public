"""Rational input profiles and the ordered sign lists in Section 6."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import pairwise

from flint import arb

from arithmetic import (changes, check, closed_root, enclosed, improper_pair, real,
                        sign, slope, value, variation)


from data import DEPTHS, EVEN, ODD, RADII, S
from rational_depths import decimal_bounds, enclose, polynomial_pair


@dataclass(frozen=True)
class Units:
    radius: int
    even: F
    odd: F


def assemble():
    units = [Units(1, F(1), F(1)), Units(6, EVEN[22]*6**22, ODD[21]*6**21),
             Units(S, EVEN[32]*S**32, ODD[31]*S**31)]
    even = {**EVEN, 40: -F(2479,500)*EVEN[32]/S**8, 42: F(99,25)*EVEN[32]/S**10}
    odd = {**ODD, 33: -F(12143,10000)*ODD[31]/S**2, 41: F(413,2000)*ODD[31]/S**10}
    return even, odd, units


def depth_integral(even, odd, h, units, cuts):
    S, d = units.radius, max(even)
    E = {n: c*S**n/units.even for n, c in even.items()}
    Q = {n: c*S**n/units.odd for n, c in odd.items()}
    direct_e, direct_q = enclosed(E), enclosed(Q)
    reverse_e = enclosed({d-n: c for n, c in E.items()})
    reverse_q = enclosed({2*d-3-n: c for n, c in Q.items()})
    height = real(h)

    def near(x):
        return height*x*value(direct_q, x)/(height+value(direct_e, x))**2

    def far(x):
        return height*value(reverse_q, x)/(height*x**d+value(reverse_e, x))**2

    return improper_pair(near, far, cuts)


@dataclass(frozen=True)
class Valley:
    crest: arb
    floor: arb
    landing: arb
    maximum: arb
    minimum: arb


def ordered_tests(even, odd, units, radii, test_depths, rational=False):
    E, Q = enclosed(even), enclosed(odd)
    f, U = enclosed(slope(even)), enclosed(variation(even, odd))
    coefficient_signs = [sign(even[n]) for n in sorted(even)]
    check(coefficient_signs[0] == 1 and changes(coefficient_signs) == 2*len(units),
          "Descartes bound on derivative roots")
    extrema = []
    last_max, last_floor = arb(0), arb(0)
    for unit in units:
        S = unit.radius
        crest = S*closed_root(lambda x: value(f, S*x), F(82,100), F(96,100), -1)
        floor = S*closed_root(lambda x: value(f, S*x), F(963,1000), F(102,100), steps=110)
        maximum, minimum = value(E, crest), value(E, floor)
        check(last_max < minimum < maximum and last_floor < crest < floor, "ordered extrema")
        check(last_floor < real(F(59,100))*S and real(F(88,100))*S < crest, "inner rising branch")
        landing = S*closed_root(lambda x: value(E, S*x)-minimum, F(59,100), F(88,100), steps=72)
        extrema.append(Valley(crest, floor, landing, maximum, minimum))
        last_max, last_floor = maximum, floor

    cuts = (F(0), *(F(1, 2**n) for n in range(40,-1,-4)))
    heights, depths = [], []
    ordinary, positive, negative = [], [], []
    offset, old_crest, old_floor = arb(0), arb(0), arb(0)
    for i, (unit, valley) in enumerate(zip(units, extrema)):
        S, c, a = unit.radius, valley.floor, valley.landing
        plateau = offset + value(U, a) + value(f, a)*value(Q, c)
        next_offset = plateau - value(U, c)
        vo, vi = [], []
        for j, sample in enumerate(radii[i]):
            r = real(sample)
            h = value(E, r)
            heights.append(h)
            if j < 3:
                check(old_floor < r < a and old_crest < h < valley.minimum,
                      "test on rise below floor")
                out = inc = offset + value(U, r)
            else:
                check(c < r, "post-floor rise")
                if i+1 < len(extrema):
                    check(r < extrema[i+1].crest and h < extrema[i+1].minimum,
                          "test before next crest and below next floor")
                inc = next_offset + value(U, r)
                if j == 3:
                    check(valley.minimum < h < valley.maximum, "test inside valley band")
                    out = plateau
                else:
                    check(valley.maximum < h, "test above crest")
                    out = inc
            vo.append(out)
            vi.append(inc)
        local_depths = [H/unit.even for H in test_depths[i]]
        integrals = [depth_integral(even, odd, h, unit, cuts) for h in local_depths]
        depths.extend(unit.even*h for h in local_depths)
        signs = [[sign(x) for x in values] for values in (vo, vi, integrals)]
        alternating = [1,-1,1,-1,1,-1,1]
        check(signs == [alternating, alternating, alternating[:5]], "all three sign lists")
        for total, row in zip((ordinary, positive, negative), signs):
            total.extend(row)
        action_unit = real(unit.even*unit.odd/S**2)
        print(f"  valley {i+1}, normalization radius {S}, floor={ (valley.minimum/real(unit.even)).str(12)}, "
              f"crest={ (valley.maximum/real(unit.even)).str(12)} (local height units)")
        print("    V_o / unit:", " ".join((x/action_unit).str(10) for x in vo))
        print("    V_i / unit:", " ".join((x/action_unit).str(10) for x in vi))
        print("    normalized depth integrals:", " ".join(x.str(12) for x in integrals))
        if rational:
            for j, (H, integral, expected) in enumerate(zip(test_depths[i], integrals, signs[2]), 1):
                lo, hi, panels = enclose(i, H, expected)
                check(real(lo) < integral < real(hi), "rational bounds contain the whole ball integral")
                print(f"    rational depth {j}: {decimal_bounds(lo, hi)}, {panels} panels")
        old_crest, old_floor, offset = valley.maximum, c, next_offset
    check(all(a < b for a,b in pairwise(heights)), "global launch-height order")
    check(all(a < b for a,b in pairwise(depths)), "global depth order")
    counts = tuple(changes(rows) for rows in (ordinary, positive, negative))
    check(counts == tuple(len(units)*n for n in (6,6,4)), "ordered variation counts")
    print("  changes", counts)
    return ordinary, positive, negative


def certify_valleys():
    even, odd, units = assemble()
    check(even[10] == odd[9] == 1 and even[42] > 0 and odd[41] > 0 and
          all(n == 9 or n > 10 for n in odd) and all(even.values()) and all(odd.values()),
          "preparation hypotheses and nonzero coefficients")
    check((even, odd) == polynomial_pair(), "two exact constructions of the final pair agree")

    # The isolated block is in radius r/S, with the incoming monomials normalized to one.
    isolated_even = {32: F(1), 40: -F(2479,500), 42: F(99,25)}
    isolated_odd = {31: F(1), 33: -F(12143,10000), 41: F(413,2000)}
    check(sum(n*c for n,c in isolated_even.items()) == 0 and
          sum(n*(n-1)*c for n,c in isolated_even.items()) > 0 and
          sum(isolated_even.values()) == F(1,500), "simple isolated floor at radius one")
    print("Isolated continuation from degree 32 to 42")
    ordered_tests(isolated_even, isolated_odd, units[:1], [[r/S for r in RADII[2]]],
                  [[H/units[2].even for H in DEPTHS[2]]])

    # The positive minimum of the even factor controls the entire truncated integral.
    trunc_even = {n:c for n,c in EVEN.items() if n <= 22}
    trunc_odd = {n:c for n,c in ODD.items() if n <= 21}
    a, b = -trunc_even[20], trunc_even[22]
    y = 5*a/(6*b)
    check(1-a*y**5/6 > 0, "positive minimum of the truncated E(r)/r^10")
    integral = depth_integral(trunc_even, trunc_odd, DEPTHS[0][1], units[0], (F(0), F(1)))
    check(real(F(".0024871")) < integral < real(F(".0024872")), "depth before coupling")
    print("Degree-22 truncation at H=0.057786:", integral.str(13))

    print("Coupled pair of degrees 32 and 31")
    ordered_tests(EVEN, ODD, units[:2], RADII[:2], DEPTHS[:2])
    print("All three valleys on the degree-42 preparation")
    lists = ordered_tests(even, odd, units, RADII, DEPTHS, rational=True)
    return set(even) | set(odd) | {5}, lists
