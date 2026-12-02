#!/usr/bin/env python3
"""Outward coordinate and local turn-chart checks for the plotted finite orbits."""
import csv
import gzip
import json
from itertools import groupby
from math import comb, inf, nextafter
from pathlib import Path

from flint import arb,ctx
from certify import N, R, ball, coeffs, ev, der, from_pair, pair, require, interval

def suffix(r, t, pr, pt, extrema):
    maximum,minimum=pr.max(pt),pr.min(pt)
    for x,y in extrema:
        if x.upper()<r.lower() or x.lower()>t.upper(): continue
        mx,mn=maximum.max(y),minimum.min(y)
        if x.lower()>=r.upper() and x.upper()<=t.lower():
            maximum,minimum=mx,mn
        else:
            maximum,minimum=maximum.union(mx),minimum.union(mn)
    return maximum,minimum

def upper_bound(x): return nextafter(float(x.abs_upper()),inf)*(1+1e-14)

def verify_vertices(cert):
    ctx.prec=288
    alpha,B=from_pair(cert['alpha']),from_pair(cert['B'])
    dh=ball(R)*arb(2)**-880
    with gzip.open('orbit_legs.csv.gz','rt',newline='') as f:
        groups=groupby(csv.DictReader(f),lambda row:(int(row['cycle']),int(row['side'])))
        audits=[]
        for (i,side),rows in groups:
            c=cert['cycles'][i-1]
            geom=cert['geometry'][0 if side==1 else 1]
            q=coeffs(B,alpha,side)
            h=from_pair(c['h'])
            t=from_pair(c['right' if side==1 else 'left_radius'])
            pt=ev(q,t)
            rmin=from_pair(geom['seed_min_X'])/N
            extrema=[(rmin,from_pair(geom['seed_min_level_in_seed_units'])/N**14),
                     (from_pair(geom['crest_radius']),from_pair(geom['crest_height'])),
                     (from_pair(geom['valley_radius']),from_pair(geom['valley_height']))]
            if geom['seed_max_X']:
                rmax=from_pair(geom['seed_max_X'])/N
                extrema.append((rmax,ev(q,rmax)))
            xerr=yerr=step=seederr=dispstep=disperr=0.
            X_bound=arb('1.18' if side==1 else '1.76')
            inner=coeffs(B,alpha,side,True)
            second=der(der(inner))
            curvature=max(upper_bound(ev(second,interval(X_bound*j/128,X_bound*(j+1)/128))) for j in range(128))
            require(ev(inner,X_bound)/N**14<from_pair(geom['valley_height']),'inner rise precedes outer landing')
            inseterr=inset_x=inner_step=0.
            oldX=None
            n=0
            prev=None
            for row in rows:
                x=arb(row['r'])
                if n==0: ratio=t/x
                r=x*ratio
                wo,wi=arb(row['y_out']),arb(row['y_in'])
                cap,floor=suffix(r,t,ev(q,r),pt,extrema)
                # At this fraction of the genuine radius the entire finite leg
                # lies between the two finite-turn envelope bounds (2.4).
                eo=cap+interval(0,1)*dh
                ei=floor-interval(0,1)*dh
                delta=max(upper_bound(wo-eo),upper_bound(wi-ei))
                yerr=max(yerr,delta)
                xerr=max(xerr,upper_bound(x-r))
                disp=( (wo*1000).asinh(),(wi*1000).asinh() )
                disperr=max(disperr,upper_bound(disp[0]-(eo*1000).asinh()),
                            upper_bound(disp[1]-(ei*1000).asinh()))
                if x*N<arb('0.76'):
                    seederr=max(seederr,upper_bound((wi-ei)*N**14))
                if x*N<X_bound:
                    inseterr=max(inseterr,upper_bound((wi-ei)*N**14))
                    inset_x=max(inset_x,upper_bound((x-r)*N))
                    if oldX is not None:
                        inner_step=max(inner_step,upper_bound(r*N-oldX))
                    oldX=r*N
                if prev is not None:
                    step=max(step,upper_bound(prev[0]-wo),upper_bound(prev[1]-wi))
                    dispstep=max(dispstep,upper_bound(prev[2]-disp[0]),upper_bound(prev[3]-disp[1]))
                prev=wo,wi,*disp
                n+=1
            audits.append({'cycle':i,'side':side,'vertex_pairs':n,'x_error':xerr,
                           'y_error_over_h':yerr/float(h.lower())*(1+1e-14),
                           'segment_bound_over_h':(step+2*yerr)/float(h.lower())*(1+1e-14),
                           'asinh_vertex_error':disperr,'asinh_segment_bound':dispstep+2*disperr,
                           'lower_seed_y_error_X_le_0.76':seederr,
                           'seed_inset_vertex_W_error':inseterr,'seed_inset_vertex_X_error':inset_x,
                           'seed_inset_segment_W_error':inseterr+upper_bound(dh*N**14)*2+curvature*inner_step**2/8})
    require([(a['cycle'],a['side']) for a in audits]==
            [(i,side) for i in range(1,7) for side in (1,-1)] and
            sum(a['vertex_pairs'] for a in audits)==274509, 'complete portrait meshes')
    require(max(a['seed_inset_segment_W_error'] for a in audits)<0.013,'seed inset interpolation')
    require(max(a['y_error_over_h'] for a in audits)<2.4e-17,'vertex audit')
    require(max(a['segment_bound_over_h'] for a in audits)<0.00145,'segment audit')
    require(max(a['seed_inset_vertex_W_error'] for a in audits)<2.48e-16, 'seed inset vertices')
    return audits

def verify_chart(cert):
    ctx.prec=448
    q=coeffs(from_pair(cert['B']),from_pair(cert['alpha']),1)
    t=from_pair(cert['cycles'][0]['right'])
    k=ev(der(q),t)
    d=arb(2)**-1760*t/k**2
    v=k*d
    # On |xi|<=12 the nonlinear forcing relative to the exactly solved
    # linear part is bounded on the entire coefficient and turn boxes.
    require(k>0 and arb('3.015e-527')<d and d<arb('3.025e-527')
            and arb('5.275e-529')<v and v<arb('5.285e-529'), 'published turn chart units')
    force=12*d/t
    for j,a in q.items():
        force+=sum(abs(a)*comb(j,l)*t**(j-l)*(12*d)**l/v for l in range(2,j+1))
    require(force<arb(2)**-1700,'chart forcing')
    # The linear system has infinity matrix norm <=2. A bootstrap using
    # its exact solution keeps the trajectory inside |xi|<12 for -2.4<=tau<=5.
    defect=force*5*arb(10).exp()
    require(defect<arb(2)**-1670,'chart trajectory error')
    require(1+arb('2.4')-arb('2.4').exp()>-8 and 1-arb(5)-arb(-5).exp()>-5,'chart bootstrap')
    vertex=step=0.
    prev=None
    previous_time=None
    with open('turn_chart.csv',newline='') as f:
        for row in csv.DictReader(f):
            u,x,y=(arb(row[k]) for k in ['tau','xi','eta'])
            if previous_time is not None:
                require(u-previous_time<arb('0.01251') and (u-previous_time).lower()>-arb(2)**-200,'chart mesh')
            else:
                require(u.contains(arb('-2.4')),'chart start')
            previous_time=u
            vertex=max(vertex,upper_bound(x-(1-u-(-u).exp()))+upper_bound(defect),
                       upper_bound(y+u)+upper_bound(defect))
            if prev is not None: step=max(step,upper_bound(x-prev[0]),upper_bound(y-prev[1]))
            prev=x,y
    # Every smooth-turn local numerical vertex and all joining segments.
    # The small continuous interpolation error uses a bound on the exact
    # linear solution's second derivative; both endpoints of a segment are audited.
    require(previous_time.contains(5),'chart end')
    interp=arb('0.01251')**2*arb('2.4').exp()/8
    require(vertex<1.33e-12 and interp<arb('0.00022'),'local chart vertices and segments')
    return {'radius_unit':pair(d),'ordinate_unit':pair(v),'vertex_error':vertex,
            'segment_error':float(interp.upper())+vertex,'uniform_finite_vs_linear_bound':'2^-1670'}

if __name__=='__main__':
    cert=json.loads(Path('certificate.json').read_text())
    checks=verify_vertices(cert)
    chart=verify_chart(cert)
    result={k:max(c[k] for c in checks) for k in checks[0] if k not in ('cycle','side','vertex_pairs')}
    result.update({'vertex_pairs':sum(c['vertex_pairs'] for c in checks),'halves':checks,'chart':chart})
    Path('coordinate_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k not in ('halves','chart')},flush=True)
    print('Turn chart:',chart,flush=True)
