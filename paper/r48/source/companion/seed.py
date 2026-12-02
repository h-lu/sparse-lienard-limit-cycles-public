"""Finite degree-10 seed, including the errors from the actual inward legs."""

from fractions import Fraction as F
from flint import arb

from arithmetic import check, closed_root, hull, improper_pair, real


def certify_seed():
    C = 2**256
    eps = F(1, C**2)
    v = closed_root(lambda r: r**14 + 1 - 9*(r**10 + r**4) - 8*(r**9 + r**5),
                    1, 2, steps=150)
    B = 10*(v**5 + 1)/(9*(v**4 - 1))
    a0 = 2 + 9*B/5
    a = a0 + hull(-F(1, 2**80), F(1, 2**80))
    check(real(F("1.92194269")) < v < real(F("1.92194270")), "equal-level seed root")
    check(2 < B and B < 3 and 6 < a and a < 7, "seed coefficient range")

    def q(r, side):
        return r**10 + side*(B*r**9 - a*r**5)

    def stationary(r, side):
        return 10*r**5 + side*(9*B*r**4 - 5*a)

    def curvature(r, side):
        return 90*r**8 + side*(72*B*r**7 - 20*a*r**3)

    minima = {}
    for side, center in ((1, arb(1)), (-1, v)):
        margin = real(F(1, 2**57))
        check(stationary(center-margin, side) < 0 < stationary(center+margin, side),
              "minimum bracket for entire parameter interval")
        minima[side] = (center-margin).union(center+margin)
        level = q(minima[side], side)
        check(real(F("-2.92")) < level < real(F("-2.90")), "seed minimum level")
        check(q(arb(4), side) > 8192, "outer bound for launch turn")
    crest = closed_root(lambda r: stationary(r, -1), F(7,5), F(3, 2), -1, 53)
    check(13 < q(crest, -1) < 14 and minima[-1] > real(F(3, 2)), "inner crest")
    ratio = curvature(minima[-1], -1)/(minima[-1]**2 * curvature(minima[1], 1))
    check(ratio > real(F(9,5)), "nondegenerate seed curvature ratio")
    print(f"Finite seed: v={v.str(14)}, inner crest={q(crest,-1).str(12)}, C=2^256")

    action_bounds = ((20, F("-88.30"), F("-88.29")), (21, F("-88.36"), F("-88.35")),
                     (8192, 8_748_236, 8_748_237))
    ordinary_signs = [-1]  # The small launch is covered by the disk bound below.
    for height, low, high in action_bounds:
        level = hull(F(height) - F(4, C), height)
        actions = {}
        for side, start in ((1, F(9, 8)), (-1, F(2))):
            check(real(start) > minima[side], "last increasing branch")
            turn = closed_root(lambda r: q(r, side)-level, start, 4, steps=59)
            polynomial = {10: arb(1), 9: side*B, 5: -side*a}
            area = arb(0)
            for i, ai in polynomial.items():
                for j, aj in polynomial.items():
                    p = i + j - 2
                    area += i*j*ai*aj*(turn**p - minima[side]**p)/p
            actions[side] = area
        gap = actions[1] - actions[-1]
        check(real(low) < gap < real(high), "seed action bound")
        ordinary_signs.append(1 if gap < 0 else -1)
        print(f"  launch {height}: action difference {gap.str(13)}")

    incoming_signs = []
    for k, low, high in ((F(-31,10), F(-92, 1000), F(-91, 1000)),
                         (-8, F(72, 1000), F(73, 1000))):
        def difference(x):
            base, odd = x**10-real(k), B*x**9-a*x**5
            return 2*x*odd/((base+odd)*(base-odd))

        def tail(x):
            base, odd = 1-real(k)*x**10, B*x-a*x**5
            return 2*x**7*odd/((base+odd)*(base-odd))

        integral = improper_pair(difference, tail)
        check(real(low) < integral < real(high), "seed incoming bound")
        incoming_signs.append(1 if integral > 0 else -1)
        print(f"  incoming {k}: integral difference {integral.str(13)}")

    check(1-F(3,8)-F(7,8**5) > F(1,2) and 10-F(27,8)-F(35,8**5) > 6,
          "tail barriers for q and its slope")
    check(F(68,C) < F(1,2**81) and 2*257*2049*eps < F(1,1000),
          "balance and inward-graph errors")
    check(216*16**9 < C and eps*(72*16**8)**2 < 1, "compact action errors")
    check(36*(1-F(1,2**18))/18 > F(19,10) and 16**9 > 217, "tail action margin")
    check(128*eps + eps**2 < 1 and 2*real(eps)*abs(real(eps).log()) < 1, "gap prefactors")
    check(8*(72*4**8)**2 < 2**48 and 2**48+5 < 2**52, "action ceiling")
    check(11*C*F(2,100*C)**4 < F(1,100), "small-launch disk")
    check(ordinary_signs == [-1,1,1,-1] and incoming_signs == [-1,1], "finite seed signs")
    return ordinary_signs, incoming_signs
