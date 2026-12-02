"""Exact rational enclosures for the terminal fold with two added even powers.

The independent coordinates on the matching rectangle are the descending
zero g (even shape) and the coefficient c of the odd monomial.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import comb

from arithmetic import check, slope, value, variation


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __mul__(self, other):
        values = [x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return Interval(min(values), max(values))

    def __sub__(self, other):
        return Interval(self.lo-other.hi, self.hi-other.lo)

    def __truediv__(self, other):
        check(other.lo > 0 or other.hi < 0, "rational denominator meets zero")
        return self * Interval(1/other.hi, 1/other.lo)

    def dyadic(self, bits):
        scale = 2**bits
        return Interval(F((self.lo*scale).__floor__(),scale),
                        F((self.hi*scale).__ceil__(),scale))

    def inside(self, low, high):
        return low < self.lo <= self.hi < high


def span(intervals):
    return Interval(min(i.lo for i in intervals), max(i.hi for i in intervals))


def polynomial_range(poly, domain):
    check(0 <= domain.lo <= domain.hi, "radial domain")
    terms = [(a*domain.lo**n, a*domain.hi**n) for n,a in poly.items()]
    return Interval(sum(min(t) for t in terms), sum(max(t) for t in terms))


def root(function, domain, orientation):
    lo, hi = domain.lo, domain.hi
    check(orientation*function(lo) < 0 < orientation*function(hi), "rational root bracket")
    for _ in range(128):
        mid = (lo+hi)/2
        test = orientation*function(mid)
        if test == 0:
            return Interval(mid, mid)
        if test > 0:
            hi = mid
        else:
            lo = mid
    return Interval(lo, hi)


A4, A6 = F(42,46), F(42,48)
NUM, DEN = {4: A4, 0: F(-1)}, {4: A4, 6: -A6}
G_BOX = Interval(F("1.02199"), F("1.02202"))
C_BOX = Interval(-1-F(1,10**6), -1+F(1,10**6))
EXT, REF, CUT = F(33,32), F(17,16), F(9,8)


def profile(eta):
    return {42: F(1), 46: A4*(eta-1), 48: -A6*eta}


def action(eta, c=-1):
    return variation(profile(eta), {41: F(1), 47: F(c)})


def trace(eta, c=-1):
    U = action(eta, c)
    return {**U, 0: -value(U, 1)}


def translate(poly, center):
    return [sum(a*comb(n,k)*center**(n-k) for n,a in poly.items() if n >= k)
            for k in range(max(poly)+1)]


def calibrated_polynomial():
    # With c=-1 the trace is T0 + eta*(T1-T0). Clear its denominator.
    zero, one = trace(F(0)), trace(F(1))
    difference = {n: one.get(n,0)-zero.get(n,0) for n in one.keys() | zero.keys()}
    coefficients = {}
    for factor, poly in ((DEN,zero), (NUM,difference)):
        for i, a in factor.items():
            for j, b in poly.items():
                coefficients[i+j] = coefficients.get(i+j,0) + a*b
    return {n: a for n,a in coefficients.items() if a}


def certify_terminal():
    den_box = polynomial_range(DEN, G_BOX)
    eta_box = polynomial_range(NUM, G_BOX) / den_box
    check(den_box.hi < 0 and eta_box.inside(3,5), "even shape on whole rectangle")
    for eta in (eta_box.lo, eta_box.hi):
        check(value(profile(eta),1) > F(1,10) and value(profile(eta),CUT) < -10,
              "crest and common exterior cutoff")
    check(C_BOX.lo < -1 < C_BOX.hi, "crest faces")
    print("Terminal shape, exact fractions")
    for g, direction, margin in ((G_BOX.lo,-1,F(1,1000)), (G_BOX.hi,1,F(1,1000))):
        eta = value(NUM,g)/value(DEN,g)
        check(value(profile(eta),g) == 0, "exact descending zero")
        tr = [value(trace(eta,c),g) for c in (C_BOX.lo,C_BOX.hi)]
        check(all(direction*x > margin for x in tr), "trace on full g face")
        print(f"  g={g}: sign {direction:+d}, absolute trace > {margin} throughout c interval")

    calibration = calibrated_polynomial()
    signs = [1 if x > 0 else -1 for x in translate(calibration, F(1)) if x]
    check(signs == [1]*2 + [-1]*93, "Descartes signs in g-1")
    g = root(lambda x: value(calibration,x), G_BOX, -1)
    eta = (polynomial_range(NUM,g) / polynomial_range(DEN,g)).dyadic(140)
    deriv = {n-1: n*a for n,a in calibration.items() if n}
    response = polynomial_range(deriv,g) / polynomial_range(DEN,g)
    check(response.inside(F("91.79"), F("91.80")) and eta.inside(F("4.04035"),F("4.04037")), "simple shape zero")
    print("  P(1+y): 2 positive then 93 negative nonzero coefficients; 91.79 < trace slope < 91.80")
    check(g.inside(F("1.02200331771"), F("1.02200331772")) and
          eta.inside(F("4.04035967045"), F("4.04035967046")), "reported calibrated values")
    print("  1.02200331771 < g* < 1.02200331772; 4.04035967045 < eta* < 4.04035967046")

    def at_shape(polynomial, interval):
        return span([polynomial_range(polynomial(e),interval) for e in (eta.lo,eta.hi)])

    crest_action = at_shape(action, Interval(F(1),F(1)))
    check(crest_action.inside(-F(136,10**6),-F(135,10**6)), "crest action")
    before = g.lo
    for a, direction, margin in ((F(4,5),1,F(2,10**10)), (F(9,10),-1,F(7,10**7)),
                                 (F(19,20),-1,F(3,10**5))):
        roots = []
        for e in (eta.lo,eta.hi):
            E = profile(e)
            roots.append(root(lambda x: value(E,x)-value(E,a), Interval(F(1),EXT), -1))
        z = span(roots)
        check(1 < z.lo <= z.hi < before, "descending inverses strictly ordered")
        before = z.lo
        point = Interval(a,a)
        U = at_shape(action, point)
        f = lambda e: slope(profile(e))
        fa, fz = at_shape(f,point), at_shape(f,z)
        check(fa.lo > 0 and fz.hi < 0, "regular flanks")
        reflected = U - fa * (at_shape(trace,z) / fz)
        for result in (U, reflected):
            check(min(direction*result.lo,direction*result.hi) > margin, "flank action margin")
        print(f"  a={a}: both signed flank actions have sign {direction:+d}, magnitude > {margin}")

    check(g.hi < EXT < REF < CUT, "exterior turns past calibrated zero")
    check(at_shape(trace,Interval(EXT,EXT)).lo > F(8606,10**7), "first exterior trace")
    for e in (eta.lo,eta.hi):
        derivative = {(n-81)//2: n*a for n,a in action(e).items()}
        check(min(translate(derivative,EXT**2)) > 0, "full exterior interval")
    v0 = at_shape(profile, Interval(EXT,EXT))
    vref = at_shape(profile, Interval(REF,REF))
    check(v0.inside(F("-0.4101"),F("-0.4100")) and vref.inside(F("-6.9984"),F("-6.9983")),
          "fixed exterior depths")
    print("  exterior trace > 0.0008606, every translated derivative coefficient is positive")
    print("  fixed depths: 0.4100 < s0 < 0.4101 and 6.9983 < S* < 6.9984")
