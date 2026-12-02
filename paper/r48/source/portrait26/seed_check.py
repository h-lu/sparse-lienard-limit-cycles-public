#!/usr/bin/env python3
"""Independent seed-scale checks for the same degree-26 field."""
import json
from pathlib import Path
from flint import arb,ctx
from certify import (A,D,B25,Q15,N,C,R,DEN,ball,coeffs,ev,der,seed_data,seed_min,
                     isolate,interval,pair,require,cost_primitive,from_pair)

def curvature_minorant(polynomial,rho):
    # Deflate q(X)-q(rho)-q'(rho)(X-rho) by (X-rho)^2.
    K={i:sum(a*(p-1-i)*rho**(p-2-i) for p,a in polynomial.items() if p>=i+2)
       for i in range(25)}
    stack=[(arb(0),arb(4))]
    panels=0
    while stack:
        l,r=stack.pop()
        x=l.union(r)
        if ev(K,x)>arb(1)/4:
            panels+=1
        else:
            require(r-l>arb(2)**-20,'quadratic minorant')
            m=(l+r)/2
            stack.extend([(l,m),(m,r)])
    return panels

def sharp_match(B,alpha0,cert):
    # The stationary-level balance is algebraic. The ordinary balance is
    # enclosed using a lower barrier for its actual finite return.
    def m_gap(a):
        return seed_min(B,a,1,418)[1]-seed_min(B,a,-1,418)[1]
    equal=isolate(m_gap,alpha0-arb(2)**-80,alpha0+arb(2)**-80,-1,294)
    finer_den=2**332
    n=(equal*finer_den).floor().unique_fmpz()
    require(n is not None,'fine isolating integer')
    lo,hi=(arb(int(n)+i)/finer_den for i in (-1,2))
    a=lo.union(hi)
    require(0<B and B<2 and 0<a and a<6, 'tail coefficient bounds')
    polys=[coeffs(B,a,i,True) for i in [1,-1]]
    ms=[seed_min(B,a,i,399) for i in (1,-1)]
    panels=[curvature_minorant(q,rho) for q,(rho,m) in zip(polys,ms)]
    # q>=X^14/4 from 4 to N/2. Thereafter q>=X^14/200 up to R*N.
    require(1-ball(A)/2**10-2*(1+ball(Q15)/4+ball(B25)/2**12)/4-arb(6)/4**7>arb(1)/4,'interior tail')
    a2=ball(A);d=ball(D)
    rc=(10*a2/(12*d)).sqrt()
    even_min=1-a2*rc**10+d*rc**12
    require(even_min>arb(1)/100,'global even factor')
    require(even_min-4*(1+ball(Q15)*ball(R)**2+ball(B25)*ball(R)**12)/N
            -arb(6)/(N//2)**7>arb(1)/200,'exterior tail')
    eps=arb(1)/C**2
    eta=eps**(arb(2)/3)
    # On [0,4], K>1/4 and X<=4, giving at most 8*pi/sqrt(eta).
    # Above 4, integral X/(q-m+eta) is < 200/(12*4^12) < 1.
    loss=eta+eps*(8*arb.pi()/eta.sqrt()+1)
    require(0<rc and rc<ball(R) and all(m<0 for _,m in ms) and
            arb(200)/(12*4**12)<1 and loss<arb('4.64e-102'), 'global barrier loss')
    hit_boxes=[m+interval(-1,0)*loss for _,m in ms]
    mean_abs=abs((hit_boxes[0]+hit_boxes[1])/2)
    require(mean_abs>2,'absolute mean of the two negative reference hits in seed units')
    ends=[m_gap(x)+interval(-1,1)*loss for x in [lo,hi]]
    require(ends[0]>0 and ends[1]<0 and all(abs(z)>arb(2)**-340 for z in ends),'sharp reference brackets')
    require(a.overlaps(from_pair(cert['alpha'])) and
            lo>arb(int(cert['reference_bracket_index'])-1)/DEN and hi<arb(int(cert['reference_bracket_index'])+2)/DEN,
            'nested reference box')
    places=102
    unit=10**places
    grid=(equal*unit).floor().unique_fmpz()
    require(grid is not None,'decimal grid isolation')
    decimal_ends=[str(int(grid)+j)+'e-'+str(places) for j in (0,1)]
    dl,du=map(arb,decimal_ends)
    require(dl>lo and du<hi,'same quadratic and tail bounds at the decimal neighbors')
    for q in polys:
        require(sum(abs(c)*arb(4)**p for p,c in q.items())+ball(R)*N/C
                <arb('0.00070')*N**14,'all displayed turns beyond the seed')
    decimal_gaps=[m_gap(x)+interval(-1,1)*loss for x in (dl,du)]
    require(decimal_gaps[0]>arb(2)**-340 and decimal_gaps[1]<-arb(2)**-340,
            'uniform actual signs at adjacent 102-place decimals')
    require(decimal_gaps[0]>arb('4.25e-102') and decimal_gaps[1]<-arb('2.19e-101'),
            'signed endpoint margins in Proposition S1')
    require(all(abs(z)/2>arb(2)**-341 for z in ends+decimal_gaps),
            'half the absolute signed endpoint gap in seed units')
    return {'absolute_mean_reference_hit_in_seed_units':pair(mean_abs),
            'alpha':decimal_ends,'excluded_decimal_places':places,
            'decimal_neighbor_gaps_in_seed_units':[pair(z) for z in decimal_gaps],
            'preliminary_alpha':pair(a,115),'fine_integer':str(n),'denominator_bits':332,
            'finite_level_error_in_seed_units':pair(loss),'minors_panels':panels,
            'reference_signed_gaps_in_seed_units':[pair(z) for z in ends]}

def seed_tests(B,alpha,cert):
    require(0<B and B<2 and 0<alpha and alpha<6, 'seed coefficient bounds')
    hlist=(21,22,32768)
    qpair=[coeffs(B,alpha,i,True) for i in (1,-1)]
    eps=arb(1)/C**2
    global_scale=N**26  # action in seed units / action in outer units
    costs=[[] for _ in hlist]
    for side,q,g in zip((1,-1),qpair,cert['geometry']):
        rho=from_pair(g['seed_min_X'])
        cost=cost_primitive(q)
        cv=lambda x:ev(cost,x)-ev(cost,rho)
        require(0<rho and rho<4 and ev(q,arb(4))>32768,'seed radial barrier')
        if side==-1:
            crest=ev(q,from_pair(g['seed_max_X']))
            require(crest<18 and crest+4/arb(C)<min(hlist), 'seed samples above the small crest')
        # Up to X=16 use the local inward-action error of Lemma 2.4.
        L16=sum(p*abs(a)*arb(16)**(p-2) for p,a in q.items())
        require(3*16*L16/C<1 and eps*L16**2<1,'seed local cost error')
        # On 8<=X<=N/8, q'(X)/X>=8 X^12; on 1<=X<=N/8 its local term norm
        # is <= 100 X^12 (bound terms of degree>14 by (X/N)^k).
        z=arb(1)/8
        rising=14-24*ball(A)*z**10-2*(13+15*ball(Q15)*z**2+25*ball(B25)*z**12)/8-42*arb(1)/8**7
        norm=14+24*ball(A)*z**10+26*ball(D)*z**12+2*(13+15*ball(Q15)*z**2+25*ball(B25)*z**12)+42
        require(rising>8 and norm<100,'seed intermediate slope')
        require(arb(64)*(1-arb(2)**-26)/26>2 and 300/arb(C)<1 and 16**26>2**67,'later rising cost')
        # For X>=N/8 even the least later outer envelope cost contains the
        # initial rise as far as r=1/8, since the outer floor lands above it.
        outer=coeffs(B,alpha,side)
        outer_prim=cost_primitive(outer)
        start=ev(outer_prim,z)-ev(outer_prim,rho/N)
        require(from_pair(g['floor_landing'])>z and start>arb(2)**-92,'outer cost barrier')
        require(from_pair(g['action_error_upper'])<arb(2)**-830 and
                (start-arb(2)**-830)*global_scale>2**67,'later costs above seed cost')
        for h,store in zip(hlist,costs):
            r=isolate(lambda x:ev(q,x)-(arb(h)-interval(0,1)*4/C),rho.upper(),4,1)
            I=cv(r)
            require(I<2**66 and I>0 and r**2/2+eps<128,'seed sample cost')
            store.append(I+interval(-4,4))
    # Upper length <3 N^2, lower length eps. This fits the +/-4 cost allowance.
    require(eps*(3*arb(N)**2).log()<1 and -eps*eps.log()<1,'seed reference lengths')
    diffs=[v[1]-v[0] for v in costs]
    require(diffs[0]>1000 and diffs[1]>1000 and diffs[2]<-1000,'ordinary finite seed signs')
    # Original physical (X,V=CW) small-launch polar comparison.
    beta=arb(1)/(100*C)
    small=2*beta
    require(C*sum(abs(a)*small**(p-1) for p,a in qpair[0].items())<arb(1)/100
            and C*sum(abs(a)*small**(p-1) for p,a in qpair[1].items())<arb(1)/100,
            'small disk')
    require((2*arb.pi()/99).exp()<2 and 32768<arb('0.00070')*N**14,
            'polar disk and disjoint seed and valley brackets')
    require(B*small**6*(1+ball(B25)*(small/N)**12)<alpha,'negative odd part on that disk')
    return {'W':[str(1)+'/('+str(100)+'*C^2)','21','22','32768'],'signs':[-1,1,1,-1],
            'eps_seed_log_Gplus_over_Gminus_at_last_three':[pair(d) for d in diffs]}

if __name__=='__main__':
    ctx.prec=576
    cert=json.loads(Path('certificate.json').read_text())
    v,B,alpha0=seed_data()
    # Prove the seed signs throughout the defining interval. The sharper
    # enclosure is used separately for the decimal tests and the portrait.
    checks=seed_tests(B,from_pair(cert['alpha']),cert)
    sharp=sharp_match(B,alpha0,cert)
    # A conventional rounded coefficient can be rejected at every displayed launch.
    rounded=arb('5.585365201205660845')
    from certify import Returns
    field=Returns(B,rounded)
    m=[z.inner_m for z in (field.plus,field.minus)]
    require(all(sum(abs(c)*arb(4)**p for p,c in z.inner.items())+4/arb(C)
                <arb('0.00070')*N**14 for z in (field.plus,field.minus)),
            'rounded-control turns traverse the seed minima')
    margin=m[0]-m[1]+interval(-1,1)*ball(R)*N/C
    require(margin>arb(2)**-58,'rounded coefficient gives one sign throughout all six brackets')
    record={'refined_parameter':sharp,'inherited_seed_brackets':checks,
            'rounded_control':{'alpha':'5.585365201205660845','signed_lower_hit_gap_in_seed_units':pair(margin)}}
    Path('seed_check.json').write_text(json.dumps(record,indent=2)+'\n')
    print('Narrow parameter enclosure:',sharp['alpha'])
    print('Additional seed signs:', checks['signs'],
          'fixed-shape 18-decimal alpha gives seed-scale gap', margin.str(8))
