import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path
from matplotlib.font_manager import FontProperties
fp=FontProperties(family='DejaVu Sans')
plt.rcParams.update({'font.size':12,'hatch.linewidth':.75,'pdf.fonttype':42,'font.family':'DejaVu Sans','mathtext.fontset':'dejavusans'})
v=np.array([3,2,4,1,4,2,5,3.])
def profile(x):
 j=np.minimum(np.floor(x).astype(int),6)
 p=v[j]+(v[j+1]-v[j])*(1-np.cos(np.pi*(x-j)))/2
 d=(v[j+1]-v[j])*np.pi/2*np.sin(np.pi*(x-j))
 return p,d
a=3+np.arccos(1-2/3)/np.pi
b=5+np.arccos(1-2/3)/np.pi
ranges=[(0,3),(a,5),(b,7)]
x=np.sort(np.r_[np.linspace(0,7,2201),a,b])
p,_=profile(x); ell=np.where(x<=3,1,np.where(x<=5,np.minimum(p,2),np.minimum(p,3)))
fig=plt.figure(figsize=(8.1,5.35),facecolor='white')
ax=fig.add_axes([.12,.595,.84,.285]);bx=fig.add_axes([.12,.15,.84,.28])
def f(x,y,s,n=12,**kw):fig.text(x,y,s,fontproperties=fp,fontsize=n,color='black',**kw)
def t(ax,x,y,s,n=11,**kw):ax.text(x,y,s,fontproperties=fp,fontsize=n,color='black',**kw)
for q in [ax,bx]:q.spines[['right','top']].set_visible(False)
f(.12,.938,r'(a) Solid: profile $p$.  Dashed: flat parts of the envelope $l$.',13)
ax.fill_between(x,ell,p,facecolor='#e4e4e4')
ax.plot(x,p,c='black',lw=2.7)
for c,d in ranges:
 ax.plot([c,d],profile(np.array([d]))[0].repeat(2),'k--',lw=2.7,dashes=(5,3),zorder=5)
ax.scatter([1,3,5,7],[2,1,2,3],color='black',s=28,zorder=8)
ax.set(xlim=(-.12,7.13),ylim=(.68,5.55),xticks=range(8),yticks=range(1,6))
for s,xy,xytext in [('Initial descent',(.23,2.87),(.10,4.38)),('Skipped minimum',(1,2),(.10,1.24)),('Retained rise',(3.28,1.55),(3.13,.85)),('Right endpoint',(7,3),(5.35,1.42))]:
 ax.annotate(s,xy=xy,xytext=xytext,fontproperties=fp,fontsize=10,arrowprops=dict(arrowstyle='->',lw=1))
ax.set_xlabel('Original coordinate $u$',fontproperties=fp,fontsize=10,labelpad=1)
f(.12,.479,'(b) Absolute slope over the accumulated vertical change',13)
s=0
for c,d in ranges:
 xx=np.sort(np.r_[np.linspace(c,d,1500),[j for j in range(8) if c<j<d]])
 h,der=profile(xx); shift=np.r_[0,np.cumsum(np.abs(np.diff(h)))]+s
 bx.fill_between(shift,0,np.abs(der),facecolor='#e4e4e4',edgecolor='#666666',hatch='////',linewidth=0)
 bx.plot(shift,np.abs(der),c='black',lw=1.35)
 if c>0: bx.vlines(shift[0],0,abs(der[0]),color='black',lw=1.0)
 s=shift[-1]
assert abs(s-14)<1e-10
M=1.5*np.pi
bx.plot([0,0,16,16],[0,M,M,0],c='black',lw=1.5)
bx.axvline(14,c='black',ls=':',lw=1.2)
bx.set(xlim=(-.15,16.3),ylim=(0,M*1.18),xticks=[0,1,3,6,8,10,12,14,16],yticks=[0,M],yticklabels=['0','M'])
bx.set_ylabel("Absolute slope $|p'|$",fontproperties=fp,fontsize=11)
bx.set_xlabel('Accumulated vertical change',fontproperties=fp,fontsize=11,labelpad=3)
t(bx,8,1.08*M,'Rectangle height: $M$',10,ha='center')
t(bx,15,.45*M,'Slack',11,ha='center')


fig.savefig(Path(__file__).with_suffix('.pdf'), metadata={'CreationDate':None,'ModDate':None})
