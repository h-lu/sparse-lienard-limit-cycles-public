"""Polynomial operations and outward enclosures for the finite certificates."""

from fractions import Fraction as F
from itertools import pairwise

from flint import acb, arb, arb_series


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def real(number):
    if isinstance(number, F):
        return arb(number.numerator) / number.denominator
    return arb(number)


def hull(left, right):
    return real(left).union(real(right))


def enclosed(polynomial):
    return {n: real(a) for n, a in polynomial.items() if a}


def value(polynomial, x):
    return sum(a * x**n for n, a in polynomial.items())


def slope(even):
    """Coefficients of E'(r)/r."""
    return {n - 2: n * a for n, a in even.items()}


def variation(even, odd):
    """Integrate f Q' - f' Q term by term with U(0)=0."""
    result = {}
    for n, a in slope(even).items():
        for m, b in odd.items():
            power = n + m
            term = a * b * F(m - n, power)
            result[power] = result.get(power, 0) + term
    return {n: a for n, a in result.items() if a}


def sign(x):
    check(x > 0 or x < 0, "sign enclosure meets zero")
    return 1 if x > 0 else -1


def changes(values):
    return sum(a != b for a, b in pairwise(values))


def closed_root(function, left, right, orientation=1, steps=90):
    """One sign bracket for every admissible value of any ball parameters."""
    left, right = F(left), F(right)
    check(orientation * function(real(left)) < 0 and
          orientation * function(real(right)) > 0, "unresolved root endpoints")
    for _ in range(steps):
        midpoint = (left + right) / 2
        test = orientation * function(real(midpoint))
        if test > 0:
            right = midpoint
        elif test < 0:
            left = midpoint
        else:
            break  # The preceding two endpoint signs still enclose every root.
    return hull(left, right)


def real_panels(function, left, right, allowance):
    """Validated composite Simpson rule. The fourth jet coefficient is f''''/24."""
    total = arb(0)
    stack = [(left, right, allowance, 0)]
    while stack:
        a, b, budget, depth = stack.pop()
        midpoint = (a + b) / 2
        width = real(b - a)
        jet = arb_series([hull(a, b), 1], prec=5)
        try:
            error = width**5 * abs(function(jet)[4]) / 120
        except (ValueError, ZeroDivisionError):
            error = arb("nan")
        if error.is_finite() and error < budget:
            estimate = width * (function(real(a)) + 4 * function(real(midpoint))
                                + function(real(b))) / 6
            check(estimate.is_finite(), "nonfinite Simpson ordinate")
            total += estimate + (-error).union(error)
        else:
            check(depth < 100, "Simpson panel failed to resolve")
            stack.extend(((a, midpoint, budget / 2, depth + 1),
                          (midpoint, b, budget / 2, depth + 1)))
    return total


def improper_pair(inner, reciprocal, cuts=(F(0), F(1))):
    """Integrate [0,1] and the inverted tail by two independent quadratures."""
    complex_sum, real_sum = acb(0), arb(0)
    panel_budget = real(F(1, 2_000_000 * (len(cuts) - 1)))
    tolerance = real(F(1, 2**60))
    for function in (inner, reciprocal):
        for a, b in pairwise(cuts):
            # Rational evaluation on a complex box meeting a pole is nonfinite.
            integral = acb.integral(lambda x, analytic: function(x), real(a), real(b),
                                    rel_tol=tolerance, abs_tol=tolerance, depth_limit=160)
            check(integral.is_finite() and integral.imag.contains(0), "complex enclosure")
            complex_sum += integral
            real_sum += real_panels(function, a, b, panel_budget)
    check(complex_sum.real.overlaps(real_sum), "quadratures disagree")
    check(sign(complex_sum.real) == sign(real_sum), "quadratures do not resolve the same sign")
    return complex_sum.real  # Retain the whole enclosure for the rational cross-check.
