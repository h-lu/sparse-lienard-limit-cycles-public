#!/usr/bin/env python3
"""Finite degree-26 ordinary-return certificate. All decision tests use Arb."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
from flint import arb, ctx

C, N = 2**256, 2**48
REF, R = 2**29, Fraction(9, 4)
DEN = 2**198
A, D = Fraction(467, 80), Fraction(97, 20)
B25, QF = Fraction(17, 125), Fraction(1, 27)
Q15 = 1 + B25 + QF
HEIGHT_BOXES = [('0.00070','0.00080'), ('0.0110','0.0116'),
                ('0.0122','0.0128'), ('0.070','0.085'),
                ('82000','140000'), ('1000000','3000000')]
TURN_BOXES = [('0.59','0.62'),('0.732','0.736'),('0.739','0.741'),('1.010','1.035'),
              ('1.49','1.53'),('1.64','1.71')]

def ball(z):
    if isinstance(z, Fraction):
        return arb(z.numerator)/z.denominator
    return arb(z)

def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def sign(x):
    """Use only at a decision that needs a strict sign."""
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise ArithmeticError(f'no certified sign for {x}')

def variations(terms):
    """Descartes variations of an explicitly supported polynomial."""
    signs = [sign(terms[p]) for p in sorted(terms)]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def interval(lo, hi):
    return ball(lo).union(ball(hi))

def pair(z, digits=46):
    # Decimal serialization with outward rounding, including tiny inner units.
    if z.is_zero():
        return ['0','0']
    power = int((z.abs_upper().log()/arb(10).log()).lower().floor().unique_fmpz())
    unit = Fraction(10)**(power-digits+1)
    lo = int((z.lower()/ball(unit)).lower().floor().unique_fmpz())
    hi = int((z.upper()/ball(unit)).upper().ceil().unique_fmpz())
    return [f'{lo}e{power-digits+1}',f'{hi}e{power-digits+1}']

def from_pair(p):
    return interval(*p)

def isolate(fun, lo, hi, direction, bits=235):
    """Strict outer endpoints, including when coefficients are intervals."""
    lo, hi = ball(lo).lower(), ball(hi).upper()
    def value(x): return direction * fun(x)
    require(value(lo)<0 and value(hi)>0, f'root endpoint failure {lo} {hi}')
    for _ in range(bits):
        mid = ((lo+hi)/2).mid()
        t = value(mid)
        if t < 0: lo = mid
        elif t > 0: hi = mid
        else:
            l, r = ((lo+mid)/2).mid(), ((mid+hi)/2).mid()
            left, right = value(l)<0, value(r)>0
            if left: lo = l
            if right: hi = r
            if not (left or right): break
    require(value(lo)<0 and value(hi)>0, 'lost strict root bracket')
    return lo.union(hi)

def coeffs(B, alpha, side, inner=False):
    if inner:
        return {7:-side*alpha, 13:side*B, 14:arb(1),
                15:-side*B*ball(Q15)/N**2, 24:-ball(A)/N**10,
                25:side*B*ball(B25)/N**12, 26:ball(D)/N**12}
    return {7:-side*alpha/N**7, 13:side*B/N, 14:arb(1),
            15:-side*B*ball(Q15)/N, 24:-ball(A),
            25:side*B*ball(B25)/N, 26:ball(D)}

def ev(terms, x):
    return sum(c*x**p for p,c in terms.items())

def der(terms):
    return {p-1:p*c for p,c in terms.items()}

def cost_primitive(terms):
    a={}
    for i,ci in terms.items():
        for j,cj in terms.items():
            p=i+j-2
            a[p]=a.get(p,0)+i*j*ci*cj/p
    return a

def seed_data():
    terms = {20:1, 14:-13, 13:-12, 7:-12, 6:-13, 0:1}
    f = lambda x: ev(terms, x)
    require(f(0)>0 and f(1)<0 and f(Fraction(3,2))<0<f(Fraction(7,4)),
            'algebraic seed endpoint signs')
    require(variations(terms)==2, 'unique seed root above one')
    v=isolate(f,'1.65','1.67',1,ctx.prec-20)
    B=14*(v**7+1)/(13*(v**6-1))
    # A significand with 64 bits has spacing 2/M on [1,2].
    M=2**64
    require(1<B and B<2 and B+arb(2)/M<2, 'seed B and padded upper bound')
    return v,B,2+13*B/7

def seed_min(B, alpha, side, bits=248):
    coeff=coeffs(B,alpha,side,True)
    slope=der(coeff)
    partition=('0.97','1.03') if side==1 else ('1.60','1.72')
    r=isolate(lambda x:ev(slope,x),*partition,1,bits)
    return r,ev(coeff,r)

def anchor(B,alpha0):
    def min_gap(a):
        return seed_min(B,a,1)[1] - seed_min(B,a,-1)[1]
    alpha_m=isolate(min_gap,alpha0-arb(2)**-80,alpha0+arb(2)**-80,-1,142)
    integer=(alpha_m*DEN).floor().unique_fmpz()
    require(integer is not None,'ambiguous isolating integer')
    n=int(integer)
    ends=[Fraction(n-1,DEN),Fraction(n+2,DEN)]
    a=interval(*ends)
    require(a.lower()>alpha0-arb(2)**-80 and a.upper()<alpha0+arb(2)**-80,'seed box')
    s=arb(1)/(C*N**13)
    hit_uncertainty=s*ball(R)*N**14
    gaps=[min_gap(ball(k))+interval(-1,1)*hit_uncertainty for k in ends]
    require(0<a and a<6, 'parameter range')
    require(gaps[0]>arb('1.37e-58') and gaps[1]<-arb('1.28e-58'),
            'finite reference endpoint margins')
    return a,n,gaps

class Half:
    def __init__(self,B,alpha,side):
        require(0<B and B<2 and 0<alpha and alpha<6, 'physical coefficient bounds')
        self.side=side
        self.q=coeffs(B,alpha,side)
        self.inner=coeffs(B,alpha,side,True)
        self.slope=der(self.q)
        self.prim=cost_primitive(self.q)
        self.inner_r,self.inner_m=seed_min(B,alpha,side)
        self.rho=self.inner_r/N
        self.seed_crest=None
        if side==-1:
            sl=der(self.inner)
            self.seed_crest=isolate(lambda x:ev(sl,x),'0.9','1.4',-1)
            require(ev(self.inner,self.seed_crest)>0,'inner maximum')
        self.seed_top=(ev(self.inner,self.seed_crest)/N**14
                       if self.seed_crest is not None else arb(0))
        require(self.seed_top>=0,'nonnegative seed running maximum')
        self.p=isolate(lambda r:ev(self.slope,r),'0.89','0.94',-1)
        self.c=isolate(lambda r:ev(self.slope,r),'0.98','1.02',1)
        self.M=self.P(self.p)
        self.m=self.P(self.c)
        self.a=self.inverse(self.m,False)
        self.A0=self.action(self.rho)
        self.plateau=self.action(self.a)-self.A0
        self.Ac=self.action(self.c)
        self.L=sum(abs(a)*p*ball(R)**(p-2) for p,a in self.q.items())
        self.s=arb(1)/(C*N**13)
        self.eps=self.s**2
        self.dh=self.s*ball(R)
        self.error=3*self.dh*self.L+4*self.L**2*self.eps+self.eps*((-self.eps.log())+arb(3).log())
        require(set(self.q)=={7,13,14,15,24,25,26} and
                variations(self.slope)==(3 if side==1 else 4), 'Descartes exhaustion')
        require(0<self.rho and self.rho<self.a and self.a<self.p and self.p<self.c
                and self.c<2 and (side==1 or 0<self.seed_crest and self.seed_crest<self.inner_r),
                'disjoint extrema and regular floor landing')
        require(self.inner_m < 0 and 0 < self.m and self.m < self.M,'ordered extrema')
        require(self.P(ball(R))>REF and self.P(arb(2))+self.dh<REF and self.M+self.dh<REF,'reference barrier')
        require(self.L<43_580_000_000 and self.error<arb('3.65e-254') and
                self.error<arb(2)**-830 and ball(R)**2/2<3, 'finite cost error')
        self.ref_turn=self.inverse(arb(REF)-interval(0,1)*self.dh,True)
        require(self.ref_turn>2 and self.ref_turn<ball(R),'reference above all sample turns')

    def P(self,r): return ev(self.q,r)
    def action(self,r): return ev(self.prim,r)
    def inverse(self,h,exterior):
        l,u=(self.c.upper(),ball(R)) if exterior else (ball('0.43'),self.p.lower())
        return isolate(lambda r:self.P(r)-h,l,u,1,240)
    def h_turn(self,h):
        level=h-interval(0,1)*self.dh
        require(level>self.seed_top and h<REF, 'sample exceeds every seed maximum below reference')
        if h<self.M:
            return self.inverse(level,False),False
        require(level>self.M,'height straddles a crest')
        return self.inverse(level,True),True
    def min_cost(self,r,exterior):
        if exterior:
            return self.plateau+self.action(r)-self.Ac
        return (self.action(r)-self.A0).min(self.plateau)
    def log_cost(self,r,exterior):
        require((self.ref_turn**2-r**2)/2 > self.eps,'reference turn separation')
        return self.min_cost(r,exterior)+interval(-1,1)*self.error
    def cap(self,r,exterior):
        pt=self.P(r)
        require(self.M>self.seed_top and (exterior or pt>self.seed_top),
                'upper-envelope branch at prescribed radius')
        return pt.max(self.M) if exterior else pt

class Returns:
    def __init__(self,B,alpha):
        self.plus,self.minus=(Half(B,alpha,side) for side in [1,-1])
        require(self.plus.M>self.minus.M and self.plus.m<self.minus.m,'split crests and floors')

    def height_data(self,h):
        p,m=self.plus,self.minus
        rp,op=p.h_turn(h)
        rm,om=m.h_turn(h)
        return m.log_cost(rm,om)-p.log_cost(rp,op),rp,rm

    def right_data(self,rp,exterior):
        p,m=self.plus,self.minus
        require(rp>p.c if exterior else p.rho<rp and rp<p.p,'prescribed right turn branch')
        h=p.cap(rp,exterior)+interval(0,1)*p.dh
        rm,om=m.h_turn(h)
        require(om==exterior,'opposite turn branch')
        return m.log_cost(rm,om)-p.log_cost(rp,exterior),h,rm

def certified_field(bits):
    ctx.prec=bits
    v,B,alpha0=seed_data()
    alpha,n,gaps=anchor(B,alpha0)
    f=Returns(B,alpha)
    return f, {'N':N,'C':str(C),'reference_height':REF,'radius_bound':'9/4',
               'v':pair(v,72),'B':pair(B,72),'original_alpha0':pair(alpha0,72),
               'field':{'even':{'14':'1','24':str(-A),'26':str(D)},
                        'odd_shape':{'13':'1','15':str(-Q15),'25':str(B25)},
                        'odd_shape_multiplier':'B/N','seed_term':'-alpha*x^7/N^7',
                        'epsilon':'2^-1760','alpha_definition':'unique real alpha in the reference bracket with b_plus(D) = b_minus(D)'},
               'reference_bracket_index':str(n),'reference_denominator_bits':198,
               'alpha':pair(alpha,69),'reference_endpoint_hit_gaps_in_seed_units':[pair(z) for z in gaps],
               'arb_bits':bits}

def compute(bits):
    f,out=certified_field(bits)
    p,m=f.plus,f.minus
    out['geometry']=[{'side':z.side,'seed_min_X':pair(z.inner_r),'seed_min_level_in_seed_units':pair(z.inner_m),
                      'seed_max_X':pair(z.seed_crest) if z.seed_crest is not None else None,
                      'crest_radius':pair(z.p),'crest_height':pair(z.M),'valley_radius':pair(z.c),
                      'valley_height':pair(z.m),'floor_landing':pair(z.a),'reference_turn':pair(z.ref_turn),
                      'action_error_upper':pair(z.error)} for z in [p,m]]
    def E(r):return r**14*(1-ball(A)*r**10+ball(D)*r**12)
    nodes=[Fraction(1,2),Fraction(2,3),Fraction(59,80),1+Fraction(1,2**16),
           Fraction(5,4),Fraction(25,16),2]
    out['original_tests']=[]
    for i,t in enumerate(nodes):
        h=E(ball(t))
        z=f.height_data(h)[0]
        require((-1)**(i+1)*z>0 and abs(z)>arb(2)**-110,'original sign')
        out['original_tests'].append({'r':str(t),'h':pair(h),'eps_log_Gplus_over_Gminus':pair(z)})
    cycles=[]
    for i,(lo,hi) in enumerate(HEIGHT_BOXES):
        lo,hi=ball(lo),ball(hi)
        ends=[f.height_data(h)[0] for h in [lo,hi]]
        orientation=(-1)**i
        require(orientation*ends[0]<0 and orientation*ends[1]>0 and
                all(abs(z)>arb(2)**-110 for z in ends),f'height bracket {i+1} {ends}')
        # Refine independently in launch height wherever the crest permits it.
        # The definitive turn enclosure is then obtained by a second sign test
        # using a prescribed right radius for every cycle.
        hcheck=lo.union(hi)
        if i!=3:
            hcheck=isolate(lambda x:f.height_data(x)[0],lo,hi,orientation,102)
            hsign=[f.height_data(x)[0] for x in (hcheck.lower(),hcheck.upper())]
            require(orientation*hsign[0]<0 and orientation*hsign[1]>0 and
                    all(abs(z)>arb(2)**-310 for z in hsign),'refined launch signs')
        def diag(x): return f.right_data(x,i>=3)[0]
        rp=isolate(diag,*TURN_BOXES[i],orientation,151)
        end2=[diag(rp.lower()),diag(rp.upper())]
        require(orientation*end2[0]<0 and orientation*end2[1]>0 and
                all(abs(z)>arb(2)**-310 for z in end2),'right-turn signs')
        _,h,rm=f.right_data(rp,i>=3)
        require(h>hcheck.lower() and h<hcheck.upper(),'turn solution inside launch certificate')
        if i==3:
            require(p.P(rp)<p.M,'resolved crest passage')
        finepair=pair(rp,65)
        ez=[diag(ball(t)) for t in finepair]
        require(orientation*ez[0]<0 and orientation*ez[1]>0 and
                all(abs(z)>arb(2)**-310 for z in ez),'exported fine signs')
        cycles.append({'cycle':i+1,'h_bracket':HEIGHT_BOXES[i],
                       'signed_log_at_bracket':[pair(z) for z in ends],
                       'signs':[sign(z) for z in ends],'refined_variable':'right radius',
                       'refined_endpoints':finepair,'refined_signed_log':[pair(z) for z in ez],
                       'h':pair(h,66),'right':pair(rp,66),'left_radius':pair(rm,66)})
        print(i+1,'signs',*[sign(z) for z in ends],'h',h.str(25),'turns',rp.str(22),rm.str(22),flush=True)
    out['cycles']=cycles
    out['lower_hit_seed_units']=[pair(z.inner_m+interval(-1,0)*z.dh*N**14,65) for z in [p,m]]
    out['decimal_deficit_exponents']={}
    for h in (HEIGHT_BOXES[0][0],HEIGHT_BOXES[-1][1]):
        magnitudes=[]
        for z in (p,m):
            turn,exterior=z.h_turn(arb(h))
            magnitudes.append(pair(z.log_cost(turn,exterior)/(z.eps*arb(10).log()),20))
        out['decimal_deficit_exponents'][h]=magnitudes
    return out

def compare_saved(path,bits):
    old=json.loads(Path(path).read_text())
    f,params=certified_field(bits)
    require(params['reference_bracket_index']==old['reference_bracket_index'],'independent seed isolation')
    require(len(old['cycles'])==len(HEIGHT_BOXES) and len(old['original_tests'])==7,
            'complete endpoint lists')
    for i,c in enumerate(old['cycles']):
        require(c['cycle']==i+1 and tuple(c['h_bracket'])==HEIGHT_BOXES[i] and
                c['signs']==[(-1)**(i+1),(-1)**i], 'ordered height brackets')
        for key,fun,stored in (
                ('h_bracket',lambda x:f.height_data(x)[0],'signed_log_at_bracket'),
                ('refined_endpoints',lambda x:f.right_data(x,c['cycle']>=4)[0],'refined_signed_log')):
            require(len(c[key])==2 and len(c[stored])==2, 'two endpoints per bracket')
            for endpoint,sgn,enclosure in zip(c[key],c['signs'],c[stored]):
                z=fun(arb(endpoint))
                require(sgn*z>arb(2)**-310 and z.overlaps(from_pair(enclosure)),
                        'independent finite endpoint comparison')
    for i,test in enumerate(old['original_tests']):
        z=f.height_data(from_pair(test['h']))[0]
        # The source-node heights are algebraic or rational, enclosed by the stored decimals.
        require((-1)**(i+1)*z>arb(2)**-110 and z.overlaps(from_pair(test['eps_log_Gplus_over_Gminus'])),
                'original-node check')
    print(f'{bits} bits: all 12 height, 12 right-turn, and 7 original tests agree.')

if __name__=='__main__':
    par=argparse.ArgumentParser(description=__doc__)
    par.add_argument('--bits',type=int,default=448)
    par.add_argument('--output',default='certificate.json')
    par.add_argument('--compare',metavar='CERTIFICATE',help='re-enclose the saved exact endpoints')
    args=par.parse_args()
    require(args.bits>=400,'use at least 400 bits')
    if args.compare:
        compare_saved(args.compare,args.bits)
    else:
        result=compute(args.bits)
        Path(args.output).write_text(json.dumps(result,indent=2)+'\n')
