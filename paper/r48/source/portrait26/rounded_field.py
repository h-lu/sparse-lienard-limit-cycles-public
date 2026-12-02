"""Exclude the six launch windows for the real polynomial with the drawing's binary inputs."""
import json
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx
from certify import (A, B25, C, D, HEIGHT_BOXES, N, Q15, R, ball, der, ev,
                     interval, isolate, pair, require, variations)


def round_significand_64(value):
    """Round a positive rational to 64 significand bits, nearest with ties to even."""
    x = Fraction(value)
    require(x > 0, "positive drawing parameter")
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    power = Fraction(2) ** exponent
    if x < power:
        power /= 2
    spacing = power / 2**63
    return round(x / spacing) * spacing


def rounded_midpoint(endpoints):
    lo, hi = (round_significand_64(x) for x in endpoints)
    require(lo == hi, "both endpoints round to the same binary value")
    return lo


def minimum_passed(outer, side):
    """Exhaust the positive extrema and bound every tested turn relative to the seed."""
    physical = {j: side**j * a for j, a in outer.items()}
    seed = {j: a * ball(Fraction(N)**(14-j)) for j, a in physical.items()}
    ds, dp = der(seed), der(physical)
    if side == 1:
        inner_box = ('0.97', '1.03')
    else:
        crest = isolate(lambda x: ev(ds, x), '0.9', '1.4', -1)
        require(ev(seed, crest) > 0, "reflected seed crest")
        inner_box = ('1.60', '1.72')
    rho = isolate(lambda x: ev(ds, x), *inner_box, 1)
    peak = isolate(lambda x: ev(dp, x), '0.89', '0.94', -1)
    floor = isolate(lambda x: ev(dp, x), '0.98', '1.02', 1)
    minimum = ev(seed, rho)
    require(variations(dp) == (3 if side == 1 else 4) and
            0 < rho and rho < 4 and 4 < N * peak and peak < floor and
            minimum < 0 < ev(physical, floor), "all extrema and the global minimum")
    first, last = HEIGHT_BOXES[0][0], HEIGHT_BOXES[-1][1]
    require(sum(abs(a)*4**j for j, a in seed.items()) + 4/arb(C) < ball(first)*N**14
            and ev(physical, ball(R)) > ball(last), "all six windows turn between 4/N and R")
    return minimum


def certificate():
    ctx.prec = 576
    full = json.loads(Path('certificate.json').read_text())
    narrow = json.loads(Path('seed_check.json').read_text())['refined_parameter']
    B, alpha = rounded_midpoint(full['B']), rounded_midpoint(narrow['alpha'])
    a, d, q15, q25 = map(round_significand_64, (A, D, Q15, B25))
    factored = {7: -alpha/N**7, 13: B/N, 14: Fraction(1), 15: -B*q15/N,
                24: -a, 25: B*q25/N, 26: d}
    expanded = dict(factored)
    expanded[15] = -round_significand_64(B*q15)/N
    expanded[25] = round_significand_64(B*q25)/N
    outer = {j: interval(factored[j], expanded[j]) for j in factored}
    minima = [minimum_passed(outer, side) for side in (1, -1)]
    # Each individual hit lies between its seed minimum minus RN/C and the minimum.
    gap = minima[0] - minima[1] + interval(-1, 1)*ball(R)*N/C
    require(ball('-6.424e-18') < gap and gap < ball('-6.422e-18'),
            "strict negative gap across every launch window")
    return {
        'significand_bits': 64,
        'parameters': {k: str(v) for k, v in zip(('B','alpha','A','D','Q15','B25'),
                                                  (B,alpha,a,d,q15,q25))},
        'expanded_coefficients': {str(j): str(v) for j,v in expanded.items()},
        'signed_gap_in_seed_units': pair(gap),
    }


if __name__ == '__main__':
    result = certificate()
    Path('rounded_field.json').write_text(json.dumps(result, indent=2) + '\n')
    print('64-significand-bit polynomial: -6.424e-18 < signed seed-scale gap < -6.422e-18 in all six windows.')
