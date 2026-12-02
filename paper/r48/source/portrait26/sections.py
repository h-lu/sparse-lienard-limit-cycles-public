#!/usr/bin/env python3
"""Independent enclosure of the nonzero sub-ulp ordinate increments at both axes."""
import json
from pathlib import Path
from flint import arb,acb,ctx
from certify import N,C,R,ball,coeffs,ev,interval,from_pair,pair,require

def integral(f):
    ans=acb.integral(lambda x,analytic:f(x),0,1,rel_tol=arb(2)**-73,abs_tol=arb(2)**-75)
    require(ans.is_finite() and ans.imag.contains(0) and ans.real.rad()<arb(2)**-62,'quadrature')
    return ans.real

def check(cert,shooting):
    ctx.prec=256
    B,alpha=from_pair(cert['B']),from_pair(cert['alpha'])
    dh=ball(R)/(C*N**13)
    checks=[]
    for row in shooting['mesh_checks'][-1]['shots']:
        side=row['side']
        c=cert['cycles'][row['cycle']-1]
        g=cert['geometry'][0 if side==1 else 1]
        h=from_pair(c['h'])
        t=from_pair(c['right' if side==1 else 'left_radius'])
        cut=t/4
        q=coeffs(B,alpha,side)
        require(sum(abs(a)*cut**p for p,a in q.items())<h/4 and dh/h<arb(1)/10,'upper denominator')
        upper=integral(lambda x:cut**2*x/(1-ev(q,cut*x)/h))
        upper+=interval(0,1)*2*cut**2*dh/h
        X=arb(3)/4
        m=from_pair(g['seed_min_level_in_seed_units'])
        q0=coeffs(B,alpha,side,True)
        require(from_pair(g['seed_min_X'])>X,'cut inside seed minimum')
        for i in range(8):
            z=interval(X*i/8,X*(i+1)/8)
            require(ev(q0,z)-m>1,'lower denominator')
        lower=-integral(lambda x:X**2*x/(ev(q0,X*x)-m))
        lower+=interval(0,1)*X**2*dh*N**14/2
        entry={'cycle':row['cycle'],'side':side,'upper_increment':pair(upper,26),'lower_increment':pair(lower,26)}
        for name,bound in [('upper',upper),('lower',lower)]:
            for solver in ['time','radial']:
                num=arb(str(row[name][solver+'_increment']))
                err=abs((num-bound)/bound)
                require(err<arb('4e-13'),'scaled finite section check')
                entry[name+'_'+solver+'_rel_error_bound']=float(err.upper())*(1+1e-14)
        checks.append(entry)
    return checks

if __name__=='__main__':
    cert=json.loads(Path('certificate.json').read_text())
    shots=json.loads(Path('shooting.json').read_text())
    result=check(cert,shots)
    Path('section_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Largest relative error against the independent finite-arc enclosures:',
          max(v for c in result for k,v in c.items() if k.endswith('bound')))
