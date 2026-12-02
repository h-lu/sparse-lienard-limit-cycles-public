#!/usr/bin/env python3
"""Grayscale figure from checked full-ODE vertices; physical ordinate ticks in A."""
import csv
import gzip
import json
from fractions import Fraction
from itertools import groupby
from pathlib import Path

import os
import tempfile
cache = tempfile.TemporaryDirectory(prefix='.figure-cache-', dir='.')
os.environ['MPLCONFIGDIR'] = cache.name
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9.5,'axes.spines.top':False,
    'axes.spines.right':False,'axes.linewidth':0.65,'xtick.major.width':0.6,
    'ytick.major.width':0.6,'xtick.major.size':3.1,'ytick.major.size':3.1,
    'mathtext.fontset':'dejavusans','pdf.fonttype':42,'pdf.compression':9,
    'path.simplify':False,'savefig.facecolor':'white','axes.unicode_minus':True})
cert=json.loads(Path('certificate.json').read_text())
curves={}
with gzip.open('orbit_legs.csv.gz','rt',newline='') as f:
    for key,rows in groupby(csv.DictReader(f),lambda r:(int(r['cycle']),int(r['side']))):
        curves[key]=np.array([[float(v[k]) for k in ('r','y_out','y_in')] for v in rows]).T
heights=[float(c['h'][0]) for c in cert['cycles']]
N=cert['N']
shape=cert['field']
def field(x):
    # Only the dotted nullcline needs evaluation here. All trajectories come
    # from the archived coordinates, so redrawing needs no ODE or Arb runtime.
    even=sum(float(Fraction(a))*x**int(p) for p,a in shape['even'].items())
    odd=sum(float(Fraction(a))*x**int(p) for p,a in shape['odd_shape'].items())
    return even+float(cert['B'][0])*odd/N-float(cert['alpha'][0])*(x/N)**7
grey=['#252525','#444444','#252525','#141414','#343434','#171717']

def line(ax,x,y,**kw):
    # Clip long off-screen ranges and remove interior vertices of *exactly*
    # horizontal displayed segments. The original sampled polyline is preserved.
    xmin,xmax=ax.get_xlim()
    ymin,ymax=ax.get_ylim()
    inside=(x>=xmin)&(x<=xmax)&(y>=ymin)&(y<=ymax)
    if not inside.any(): return
    pad=inside.copy()
    pad[1:]|=inside[:-1]
    pad[:-1]|=inside[1:]
    ids=np.where(pad)[0]
    for part in np.split(ids,np.flatnonzero(np.diff(ids)>1)+1):
        if len(part)<2: continue
        sx,sy=x[part],y[part]
        keep=np.ones(len(part),dtype=bool)
        keep[1:-1]=(sy[:-2]!=sy[1:-1])|(sy[1:-1]!=sy[2:])
        ax.plot(sx[keep],sy[keep],solid_capstyle='round',solid_joinstyle='round',**kw)

def traces(ax,ids,trans=lambda y:y,sides=(1,-1),legs=(1,2),lw=1.0):
    for i in reversed(ids):
        for side in sides:
            data=curves[i,side]
            for j in legs:
                line(ax,side*data[0],trans(data[j]),lw=lw,color=grey[i-1],zorder=3)

def style(ax):
    ax.tick_params(labelcolor='#343434',color='#777777',pad=3)
    for s in ax.spines.values():s.set_color('#777777')
    ax.set_axisbelow(True)

def title(fig,x,y,letter,rest):
    fig.text(x,y,letter,weight='bold',size=10,ha='left',va='center')
    fig.text(x+.025,y,rest,weight='bold',size=10.5,ha='left',va='center')

def arrow(ax,a,b):
    ax.annotate('',xy=b,xytext=a,arrowprops=dict(arrowstyle='-|>',lw=.85,color='#202020',mutation_scale=10),
                zorder=6)

fig=plt.figure(figsize=(11.4,7.1))
fig.text(.071,.948,'Six ordinary cycles in one positive valley',size=21,weight='bold')
fig.text(.073,.917,'Degree 26  ·  Finite ODE trajectories  ·  Open circles mark the six upper launches',
         color='#464646',size=10.2)

main=fig.add_axes([.076,.127,.467,.695])
title(fig,.073,.867,'A','Six section crossings')
F=lambda y:np.arcsinh(y/1e-3)
main.set(xlim=(-1.81,1.81),ylim=(-.75,23.18))
style(main)
ticks=[0,.001,.01,.1,1,100,1e4,1e6]
main.set_yticks(F(np.array(ticks)),['0','0.001','0.01','0.1','1',r'$10^2$',r'$10^4$',r'$10^6$'])
main.set_xticks([-1.5,-1,-.5,0,.5,1,1.5],['−1.5','−1','−0.5','0','0.5','1','1.5'])
main.set_xlabel(r'$x$',labelpad=5)
main.set_ylabel(r'$y$  (asinh scale)',labelpad=5)
main.grid(axis='y',color='.91',lw=.55)
main.axvline(0,color='.67',lw=.65,ls=(0,(1.7,3.7)),zorder=1)
traces(main,range(1,7),F,lw=1.18)
for i,h in enumerate(heights,1):
    main.plot(0,F(h),'o',ms=3.8,mfc='white',mec=grey[i-1],mew=.9,zorder=4)
for i in (4,5,6):
    main.annotate(str(i),(-.56,F(heights[i-1])),xytext=(0,4),textcoords='offset points',
                  fontsize=9.5,weight='bold',ha='center')
main.annotate('1',(-.43,F(heights[0])),xytext=(0,4),textcoords='offset points',
              fontsize=9.5,weight='bold',ha='center')
main.annotate('2, 3',(0,F(.011)),xytext=(-.52,4.15),textcoords='data',ha='center',size=8.6,
              arrowprops=dict(arrowstyle='-',lw=.65,color='.4',shrinkB=5))
arrow(main,(.21,F(heights[5])),(.51,F(heights[5])))
# The seed crossing is invisible on the overview scale.
seed=main.inset_axes([.322,.433,.418,.232])
style(seed)
seed.set(xlim=(-1.74,1.16),ylim=(-3.25,.7))
seed.axvline(0,color='.67',lw=.65,ls=(0,(1.7,3.7)))
seed.axhline(0,color='.8',lw=.55)
for i in range(1,7):
    for side in (1,-1):
        r,o,wi=curves[i,side]
        line(seed,side*r*N,wi*float(N**14),color='#252525',lw=1.00)
seed.plot(0,0,'+',color='.34',mew=.75,ms=5.5)
seed.plot(0,-2.654783939,'o',color='#202020',ms=2.7)
arrow(seed,(-.28,-2.654783939),(-.62,-2.654783939))
seed.set_xticks([-1,0,1]);seed.set_yticks([-2.65,0],['−2.65','0'])
seed.tick_params(labelsize=7.3)
seed.set_title('Lower crossing of all six',loc='left',fontsize=9.1,pad=6.0)
seed.set_xlabel(r'$Nx$',fontsize=8,labelpad=0)
seed.set_ylabel(r'$N^{14}y$',fontsize=8.0,labelpad=0)
for side in ('top','right'):
    seed.spines[side].set_visible(True);seed.spines[side].set_linewidth(.45);seed.spines[side].set_color('.83')

zoom=fig.add_axes([.630,.692,.333,.132])
style(zoom)
title(fig,.607,.867,'B','First three right turns')
zoom.set(xlim=(.48,.77),ylim=(-.0005,.0147))
traces(zoom,(1,2,3),sides=(1,),lw=1.10)
for i in (1,2,3):
    t=float(cert['cycles'][i-1]['right'][0]);h=heights[i-1]
    zoom.plot(t,h,'o',ms=3.3,mfc='#202020',mec='none',zorder=4)
zoom.text(.505,.00152,'1',size=8.4,weight='bold')
zoom.text(.505,.0091,'2',size=8.4,weight='bold')
zoom.text(.505,.01298,'3',size=8.4,weight='bold')
zoom.set_xticks([.50,.60,.70,.75]);zoom.set_yticks([0,.006,.012],['0','0.006','0.012'])
zoom.set_xlabel(r'$x$',labelpad=0);zoom.set_ylabel(r'$y$',labelpad=0)

valley=fig.add_axes([.630,.417,.333,.145])
style(valley)
title(fig,.607,.602,'C','Fourth cycle through the valley')
valley.set(xlim=(.713,1.044),ylim=(-.002,.094))
xs=np.linspace(.71,1.05,1501)
valley.plot(xs,np.array(field(xs.astype(np.longdouble)),dtype=float),color='.48',lw=1.1,ls=(0,(2,2)),zorder=2)
traces(valley,(4,),sides=(1,),lw=1.28)
rp=float(cert['cycles'][3]['right'][0])
valley.plot(rp,float(field(np.longdouble(rp))),'o',color='.12',ms=3.3)
valley.text(.757,.0804,'4',size=8.5,weight='bold')
valley.annotate('floor',(1,.0125),xytext=(.940,.0225),ha='center',size=8,
                arrowprops=dict(arrowstyle='-',lw=.6,color='.45',shrinkB=2))
valley.annotate('nullcline',(.848,float(field(np.longdouble('.848')))),xytext=(.799,.054),
                color='.34',size=8,ha='center',arrowprops=dict(arrowstyle='-',lw=.55,color='.51'))
valley.set_xlabel(r'$x$',labelpad=0);valley.set_ylabel(r'$y$',labelpad=0)
valley.set_xticks([.75,.85,.95,1.03])
valley.set_yticks([0,.04,.08],['0','0.04','0.08'])

micro=fig.add_axes([.630,.129,.333,.157])
style(micro)
title(fig,.607,.331,'D','Finite rounding at the first right turn')
z=np.genfromtxt('turn_chart.csv',delimiter=',',names=True)
micro.set(xlim=(-8,.55),ylim=(-5.4,3.15))
micro.axvline(0,color='.78',lw=.55);micro.axhline(0,color='.78',lw=.55)
micro.plot(z['xi'],z['eta'],lw=1.25,color='#202020')
micro.plot(0,0,'o',ms=3.6,color='#202020')
for u in (-1.55,3.5):
    a,b=u,u+.34
    f=lambda a: (1-a-np.exp(-a),-a)
    arrow(micro,f(a),f(b))
micro.set_xticks([-8,-6,-4,-2,0])
micro.set_yticks([-4,0,2])
micro.set_xlabel(r'$(x-t)/d$',labelpad=0)
micro.set_ylabel(r'$(y-P(t))/v$',labelpad=0)
fig.text(.073,.045,r'$N=2^{48}$.   In D, $t$ is the actual right turn, with $d\approx 3.02\times 10^{-527}$ and $v\approx 5.28\times 10^{-529}$.',
         size=9.25,color='#353535')
fig.savefig('six_cycles.png',dpi=245)
fig.savefig('six_cycles.pdf',metadata={'Title':'Six ordinary cycles in one positive valley','Subject':'Finite degree-26 ordinary returns','CreationDate':None,'ModDate':None})
