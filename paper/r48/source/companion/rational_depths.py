"""Independent rational enclosures on a compact interval for the final 15 depth integrals."""
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count
from math import comb, lcm
from functools import lru_cache
from data import DEPTHS, EVEN, ODD, S, LAST_PARAMETERS

# The quadratic controls are dyadic. Panel and integral bounds are rounded outwards.
UNIT = 1 << 96


def polynomial_pair():
    even, odd = dict(EVEN), dict(ODD)
    floor, b, q = LAST_PARAMETERS
    even[40] = -even[32]*(10-42*floor)/(2*S**8)
    even[42] = even[32]*(8-40*floor)/(2*S**10)
    odd[33] = -odd[31]*(1+b+q)/S**2
    odd[41] = odd[31]*b/S**10
    return even, odd


def raw_coefficients(s, eunit, qunit, height):
    """Coefficients of t^i(1-t)^(n-i), with one common positive scale for P,D."""
    even, odd = polynomial_pair()
    d = max(even)
    n = 2*d
    h = height/eunit
    energy = {0: h, **{i: c*s**i/eunit for i,c in even.items()}}
    denominator = [F(0)]*(n+1)
    for i,c in energy.items():
        for j,b in energy.items():
            denominator[i+j] += c*b
    numerator = [F(0)]*(n+1)
    for j,c in odd.items():
        weight = h*c*s**j/qunit
        for k,coefficient in enumerate((1,2,1)):
            numerator[j+1+k] += weight*coefficient
    scale = lcm(*(x.denominator for x in (*numerator,*denominator)))
    return tuple(int(x*scale) for x in numerator), tuple(int(x*scale) for x in denominator)


@lru_cache(maxsize=2)
def subdivision_matrix(n):
    return [tuple(comb(n-i,j-i) for i in range(j+1)) for j in range(n+1)]


def subdivide(raw):
    n = len(raw)-1
    matrix = subdivision_matrix(n)
    def left_side(values):
        return tuple(sum(a*b for a,b in zip(values,row)) << (n-j)
                     for j,row in enumerate(matrix))
    left = left_side(raw)
    right = tuple(reversed(left_side(tuple(reversed(raw)))))
    return left,right


def ceil_div(a,b):
    return -((-a)//b)


def panel_bounds(numerator, denominator, level):
    # At 1/2, all the raw basis weights are the same.
    if min(denominator[0], denominator[-1], sum(denominator))<=0:
        raise ArithmeticError("invalid squared energy at an interpolation node")
    left = (UNIT*numerator[0])//denominator[0]
    right = (UNIT*numerator[-1])//denominator[-1]
    midpoint = (UNIT*sum(numerator))//sum(denominator)
    middle_control = 2*midpoint-(left+right)//2
    total_control = left+middle_control+right
    p = (0,0) + numerator + (0,0)
    d = (0,0) + denominator + (0,0)
    lower = upper = None
    for i in range(2,len(d)):
        elevated = d[i]+2*d[i-1]+d[i-2]
        if elevated<=0:
            return None
        rem = UNIT*(p[i]+2*p[i-1]+p[i-2])
        rem -= left*d[i]+2*middle_control*d[i-1]+right*d[i-2]
        low,high = rem//elevated,ceil_div(rem,elevated)
        lower = low if lower is None else min(lower,low)
        upper = high if upper is None else max(upper,high)
    divisor = 3*(1<<level)
    return (total_control+3*lower)//divisor, ceil_div(total_control+3*upper,divisor)


def enclose(row, height, expected):
    scales = ((1,F(1),F(1)), (6,EVEN[22]*6**22,ODD[21]*6**21),
              (S,EVEN[32]*S**32,ODD[31]*S**31))
    p,d = raw_coefficients(*scales[row],height)
    heap = []
    seq = count()
    lo = hi = 0

    def insert(p,d,level):
        nonlocal lo,hi
        bounds = panel_bounds(p,d,level)
        if bounds is None:
            if level>=80:
                raise ArithmeticError("energy control signs unresolved")
            for a,b in zip(subdivide(p),subdivide(d)):
                insert(a,b,level+1)
            return
        lower,upper = bounds
        lo += lower
        hi += upper
        heappush(heap, (lower-upper,next(seq),level,p,d,lower,upper))

    insert(p,d,0)
    # In addition to the sign, require a relative-width certificate.
    while not ((lo>0 or hi<0) and 25*(hi-lo)<min(abs(lo),abs(hi))):
        _,_,level,p,d,lower,upper = heappop(heap)
        if level>=100 or len(heap)>40000:
            raise ArithmeticError("depth integral still unresolved")
        lo -= lower
        hi -= upper
        for a,b in zip(subdivide(p),subdivide(d)):
            insert(a,b,level+1)
    if not (lo>0 if expected>0 else hi<0):
        raise ArithmeticError(f"opposite sign at {height}")
    return F(lo,UNIT),F(hi,UNIT),len(heap)


def decimal_bounds(lo, hi, digits=12):
    factor = 10**digits
    a = (factor*lo).__floor__()
    b = (factor*hi).__ceil__()
    def show(n):
        return ('-' if n<0 else '')+f"{abs(n)//factor}.{abs(n)%factor:0{digits}d}"
    return f"[{show(a)}, {show(b)}]"


def certify(rows=(0,1,2), tests=(0,1,2,3,4)):
    for i in rows:
        for j in tests:
            lo,hi,panels = enclose(i,DEPTHS[i][j],(-1)**j)
            print(f"  valley {i+1}, depth {j+1}: {decimal_bounds(lo,hi)} over {panels} panels",
                  flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows',type=int,nargs='+',default=[1,2,3],choices=[1,2,3])
    parser.add_argument('--tests',type=int,nargs='+',default=[1,2,3,4,5],choices=[1,2,3,4,5])
    opts = parser.parse_args()
    certify(tuple(i-1 for i in opts.rows),tuple(j-1 for j in opts.tests))
