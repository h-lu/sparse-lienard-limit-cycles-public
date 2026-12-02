#!/usr/bin/env python3
"""Finite-ODE multiple shooting in radial graphs, physical time and a turn chart."""
import csv
import gzip
import io
import json
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

from certify import A, D, B25, Q15, N
T = np.longdouble
if np.finfo(T).minexp > -4096 or np.finfo(T).nmant < 63:
    raise RuntimeError('Use an extended-range long double with at least 64 significand bits for shooting.')
S = np.ldexp(T(1), -880)
EPS = S*S
EPS_SEED = np.ldexp(T(1), -512)
SCALE = T(N)**14
POWERS = [7,13,14,15,24,25,26]

def mid(ab):
    return (T(ab[0])+T(ab[1]))/2

def rat(f):
    return T(f.numerator)/T(f.denominator)

def fmt(x):
    return np.format_float_scientific(T(x),precision=21,unique=False,trim='k')

class Profile:
    def __init__(self,cert,side):
        self.B=mid(cert['B'])
        self.alpha=mid(cert['alpha'])
        self.side=side
        self.g=cert['geometry'][0 if side==1 else 1]
        self.tiny=mid(self.g['seed_min_X'])/N
        self.p=mid(self.g['crest_radius'])
        self.c=mid(self.g['valley_radius'])
        self.co=[-side*self.alpha/T(N)**7,side*self.B/N,T(1),-side*self.B*rat(Q15)/N,
                 -rat(A),side*self.B*rat(B25)/N,rat(D)]
    def __call__(self,r):
        e=r**14*(1-rat(A)*r**10+rat(D)*r**12)
        q=r**13*(1-rat(Q15)*r**2+rat(B25)*r**12)
        return e+self.side*(self.B*q/N-self.alpha*(r/N)**7)
    def inner(self,x):
        r=x/N
        e=x**14*(1-rat(A)*r**10+rat(D)*r**12)
        q=x**13*(1-rat(Q15)*r**2+rat(B25)*r**12)
        return e+self.side*(self.B*q-self.alpha*x**7)

def positive_root(b,k):
    radical=np.sqrt(b*b+4*k)
    return (b+radical)/2 if b>=0 else 2*k/(radical-b)

def legs(profile,turn,n,cut):
    # Include actual critical radii, and mesh both the seed and valley scales.
    seed=np.linspace(T(0),T(4)/N,n//8+1,dtype=T)
    bridge=np.exp(np.linspace(np.log(T(4)/N),np.log(T('0.24')),n//4+1,dtype=T))
    macro=np.linspace(T('0.24'),turn,n+1,dtype=T)
    if profile.c < turn < T('1.05'):
        macro=np.concatenate((macro,np.linspace(profile.c,turn,n//8+1,dtype=T)))
    extra=[turn,cut,T('0.75')/N,profile.tiny,profile.p,profile.c,mid(profile.g['floor_landing'])]
    if profile.g['seed_max_X']: extra.append(mid(profile.g['seed_max_X'])/N)
    radius=np.unique(np.concatenate((seed,bridge,macro,np.array(extra,dtype=T))))
    radius=radius[(radius>=0)&(radius<=turn)][::-1]
    p=profile(radius)
    outward=np.empty_like(radius)
    inward=np.empty_like(radius)
    outward[0]=inward[0]=p[0]
    go=gi=T(0)
    for j in range(1,len(radius)):
        du=(radius[j-1]-radius[j])*(radius[j-1]+radius[j])/2
        pd=p[j-1]-p[j]
        go=positive_root(go+pd,EPS*du)
        gi=positive_root(gi-pd,EPS*du)
        outward[j]=p[j]+go
        inward[j]=p[j]-gi
    return radius,outward,inward

def axis_event(t,z):
    return z[0]
axis_event.terminal=True
axis_event.direction=0

def section_check(xcut,v0,force,factor,rtol,upper):
    # Time units give X'=v0+factor*Z-force(X), Z'=-X. Z is the
    # small, signed ordinate increment in units of eps/launch or C^-2.
    # Both ODE solvers keep this increment even if v0+factor*Z rounds to v0.
    def vx(x,z):
        return v0+factor*T(z)-force(T(x))
    def time_rhs(t,z):
        return [float(vx(z[0],z[1])),-z[0]]
    def radial_rhs(x,z):
        return [-x/float(vx(x,z[0]))]
    a=solve_ivp(time_rhs,(0,-6 if upper else 6),[float(xcut),0.0],method='DOP853',
                rtol=rtol,atol=rtol*1e-3,events=axis_event)
    b=solve_ivp(radial_rhs,(float(xcut),0),[0.0],method='Radau',rtol=rtol,atol=rtol*1e-3)
    if not(a.success and b.success and len(a.t_events[0])==1):
        raise ArithmeticError('axis continuation failed')
    x,z=a.y_events[0][0]
    rz=b.y[0,-1]
    return {'time_increment':float(z),'radial_increment':float(rz),
            'increment_rel_diff':float(abs(z-rz)/abs(rz)),'event_x':float(x),
            'axis_value':fmt(v0+factor*T(z))}

def meshes(cert):
    fields=[Profile(cert,x) for x in (1,-1)]
    levels=[(2048,2e-9),(8192,2e-11),(16384,2e-13)]
    report=[]
    with gzip.GzipFile('orbit_legs.csv.gz','wb',mtime=0) as raw, io.TextIOWrapper(raw,newline='') as fh:
        out=csv.writer(fh)
        out.writerow(['cycle','side','r','y_out','y_in'])
        for k,(n,rtol) in enumerate(levels):
            records=[]
            for c in cert['cycles']:
                h=mid(c['h'])
                upper_hits=[]
                lower_hits=[]
                for field in fields:
                    turn=mid(c['right' if field.side==1 else 'left_radius'])
                    cut=turn/4
                    r,wo,wi=legs(field,turn,n,cut)
                    iu=np.flatnonzero(r==cut)[0]
                    il=np.flatnonzero(r==T('0.75')/N)[0]
                    upper=section_check(cut,wo[iu]/h,lambda x:field(x)/h,EPS/h**2,rtol,True)
                    lower=section_check(T('0.75'),wi[il]*SCALE,field.inner,EPS_SEED,rtol,False)
                    upper_hits.append(wo[-1])
                    lower_hits.append(wi[-1]*SCALE)
                    records.append({'cycle':c['cycle'],'side':field.side,'upper_hit':fmt(wo[-1]),
                                    'lower_hit_seed_units':fmt(wi[-1]*SCALE),
                                    'upper':upper,'lower':lower,
                                    'upper_shoot_vs_time_rel':float(abs(wo[-1]/h-T(upper['axis_value']))),
                                    'lower_shoot_vs_time_rel':float(abs(wi[-1]*SCALE/T(lower['axis_value'])-1))})
                    if k==len(levels)-1:
                        out.writerows((c['cycle'],field.side,fmt(x),fmt(a),fmt(b)) for x,a,b in zip(r,wo,wi))
                records[-1]['upper_mismatch_over_h']=float(abs(upper_hits[0]-upper_hits[1])/h)
                records[-1]['lower_mismatch_over_hit']=float(abs(lower_hits[0]-lower_hits[1])/abs(lower_hits[0]))
            summary={key:max(abs(a[key]) for a in records if key in a) for key in
                     ('upper_mismatch_over_h','lower_mismatch_over_hit','upper_shoot_vs_time_rel','lower_shoot_vs_time_rel')}
            for half in ['upper','lower']:
                summary[half+'_scaled_increment_rel_diff']=max(a[half]['increment_rel_diff'] for a in records)
                summary[half+'_axis_event_abs']=max(abs(a[half]['event_x']) for a in records)
            report.append({'radial_cells':n,'IVP_rtol':rtol,'summary':summary,'shots':records})
            print(n,summary,flush=True)
    return report

def turn_chart(cert):
    """Actual right-turn-centred Taylor polynomial, including the finite coefficients."""
    p=Profile(cert,1)
    t=mid(cert['cycles'][0]['right'])
    k=sum(c*j*t**(j-1) for j,c in zip(POWERS,p.co))
    d=EPS*t/k**2
    v=k*d
    coef=[sum(c*comb(j,l)*t**(j-l) for j,c in zip(POWERS,p.co) if j>=l)*d**l/v
          for l in range(1,27)]
    # The first coefficient is identically one by the definitions of d,v.
    coef[0]=T(1)
    def rhs(tau,z):
        xi,eta=map(T,z)
        q=T(0)
        for a in reversed(coef): q=a+q*xi
        return [float(eta-xi*q),float(-1-d*xi/t)]
    rows=[]
    for stop in (-2.4,5.0):
        grid=np.linspace(0,stop,401)
        sol=solve_ivp(rhs,(0,stop),(0,0),method='DOP853',t_eval=grid,rtol=1e-13,atol=1e-15)
        if not sol.success: raise ArithmeticError(sol.message)
        rows.extend(zip(sol.t,sol.y[0],sol.y[1]))
    rows.sort()
    with open('turn_chart.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(['tau','xi','eta']);w.writerows(rows)
    return {'k':fmt(k),'radius_unit':fmt(d),'ordinate_unit':fmt(v),
            'max_difference_from_local_linear_solution':
              max(float(max(abs(x-(1-u-np.exp(-u))),abs(y+u))) for u,x,y in rows)}

if __name__=='__main__':
    cert=json.loads(Path('certificate.json').read_text())
    cert['alpha']=json.loads(Path('seed_check.json').read_text())['refined_parameter']['alpha']
    if np.finfo(T).nmant == 63:
        recorded = json.loads(Path('rounded_field.json').read_text())
        profile = Profile(cert, 1)
        actual = (profile.B, profile.alpha, rat(A), rat(D), rat(Q15), rat(B25))
        parameters = [Fraction(recorded['parameters'][k]) for k in ('B','alpha','A','D','Q15','B25')]
        coefficients = [Fraction(recorded['expanded_coefficients'][str(j)]) for j in POWERS]
        if any(Fraction(*v.as_integer_ratio()) != wanted
               for v,wanted in zip((*actual,*profile.co), parameters+coefficients)):
            raise ArithmeticError('The shooting field differs from the certified binary coefficients.')
    result={'mesh_checks':meshes(cert),'turn_chart':turn_chart(cert)}
    Path('shooting.json').write_text(json.dumps(result,indent=2)+'\n')
