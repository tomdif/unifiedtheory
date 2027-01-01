#!/usr/bin/env python3
"""Return amplitudes of unrestricted hyperbolic shape bridges. See FREE_SHAPE_BRIDGE.md."""
import os
for env in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[env]='1'
import math
import json
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy import linalg as la,integrate
from scipy.special import roots_legendre,hyp2f1,loggamma
from winding_selector import full_square,square_target
from shape_plane_maxwell import eig
from shape_oscillator_exchange import weight_grid
ROOT=Path(__file__).resolve().parents[1]
PI=math.pi
G=.83

def f(y):
    return y/math.sinh(y) if y else 1.

@lru_cache(None)
def seeds(M):
    # Fourier variable y = pi * frequency. Split the integral to resolve the origin.
    def one(k):
        def h(y):
            b=(y*math.tanh(y)) if k==0 else (y/math.tanh(y) if y else 1.)
            return 2/PI**2*b*f(y)**M
        return sum(integrate.quad(h,a,b,epsabs=2.e-15,epsrel=2.e-13)[0]
                   for a,b in [(0,1),(1,5),(5,48)])
    return (4/PI)**M*one(0),one(1)

@lru_cache(None)
def weight(M,m):
    if m<=1: return seeds(M)[m]
    return (m-1)*(2/(m+1))**M+((3-m)/(m+1))**M*weight(M,m-2)

def moment(M,m):
    return weight(M,m)/weight(M,0)

def explicit(M,m):
    assert M%2==0 and m>=2
    return (sum((j-1)*(2*(j-1)/(m*m-1))**M for j in range(m,1,-2))+
            (weight(M,0)*(1/(m*m-1))**M if m%2==0 else 0.))

def moments():
    rows=[]
    for M in [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,48,64,96,128,256,512]:
        a,b=seeds(M)
        h=[moment(M,m) for m in range(13)]
        for m in range(2,21):
            v=explicit(M,m)
            assert abs(v-weight(M,m))<=2.e-12*max(1.e-280,v)
        if M==2: assert max(abs(np.array(h)-1))<1.e-13
        if M>=4: assert max(h[2:])<h[1]<1
        # Rigorous analytic bound after the last computed order K, from the integral test.
        K=64
        if M>=4:
            tail=sum(moment(M,m) for m in range(2,K+1))
            rem=K**3/(M-3)*(2/K)**M/a+K/(2*M-1)*(1/(K*K-1))**M
            # Drop the numerical display after underflow, the bound is symbolic in the note.
            if rem==0.: rem=None
        else: tail=rem=None
        rows.append(dict(M=M,Z=a,P1=b,coeff=h,asymptotic_ratio=h[1]/((M/3)*(PI/4)**M),
                         tail_through_64=tail,remainder_bound=rem))
    return rows

def radial_grid(end,order):
    x,w=roots_legendre(order)
    cuts=np.arange(0,end,2.)
    u=(cuts[:,None]+1+x).ravel()
    weights=np.tile(w,len(cuts))
    # Distance is O(sqrt(u)) at the center. Square-map the first panel.
    u[:order]=.5*(1+x)**2
    weights[:order]*=1+x
    return u,weights

def direct(Ms,m,end,order,beta=3.):
    # Raw T^M in angular sector zero. Radial variable u=-log(1-r^2).
    # Euler's identity moves the large near-boundary factor outside 2F1.
    u,w=radial_grid(end,order)
    a=(beta-1)/2
    z=-np.expm1(-u)
    v=np.exp(-a*u)*np.sqrt(w)
    g=np.exp(-u)
    D=g[:,None]+g[None,:]-np.outer(g,g)
    kernel=np.outer(v,v)/D**(2*a)
    kernel*=hyp2f1(1-(beta+m)/2,1-(beta-m)/2,1.,np.outer(z,z))
    assert np.isfinite(kernel).all()
    # Work from both ends. For M=2k the square gives the midpoint measure.
    out={}
    for j in range(1,max(Ms)//2+1):
        if 2*j in Ms:
            val=v@v
            distance=u+2*np.log1p(np.sqrt(z))
            out[2*j]=(val,float((v*v)@distance/val),float((v*v)@(distance**2)/val))
        v=kernel@v
    return out

def radial_checks():
    rows=[]
    seq=(2,4,6,8,12,16,24,30,40,64)
    for m in range(9):
        d=direct(seq,m,100,12)
        for M in seq:
            val,r,r2=d[M]
            target=weight(M,m)
            err=abs(val/target-1)
            assert err<1.e-7,(M,m,val,target,err)
            rows.append(dict(M=M,m=m,quadrature=val,formula=target,relative_error=err,
                             midpoint=r if m==0 else None,scaled_rms=math.sqrt(r2/M) if m==0 else None))
    # Independent exponential tilt of each overlap factor in the shape integral.
    h=.0005
    vals=[direct(seq,0,100,12,3+i*h) for i in (-2,-1,0,1,2)]
    # Second grid with a different outer cutoff and higher quadrature order.
    repeat=direct(seq,0,124,16)
    cost=[]
    for M in seq:
        a,b,c,d,e=[math.log(y[M][0])/M for y in vals]
        mean=(-a+8*b-8*d+e)/(12*h)
        variance=(-a+16*b-30*c+16*d-e)/(12*h*h)
        x=vals[2][M]
        err=max(abs(j/k-1) for j,k in zip(x,repeat[M]))
        assert err<1.e-7,(M,err)
        cost.append(dict(M=M,mean=mean,variance_rate=variance,mean_radius=x[1],
                         rms_distance=math.sqrt(x[2]),grid_change=err))
    return dict(diagonal=rows,costs=cost)

def tilted():
    rows=[]
    # Transform for general power b of h, q=(b-1)/2.
    for M in (4,8,16,32,64,128,256,512):
        def phi(b):
            q=(b-1)/2
            def integrand(y):
                s=2*M*(loggamma(q+1j*y/PI).real-loggamma(q))
                return 2*y*math.tanh(y)/PI**2*math.exp(s)
            integral=sum(integrate.quad(integrand,l,h,epsabs=1.e-15,epsrel=5.e-13)[0]
                         for l,h in [(0,1),(1,5),(5,48)])
            return math.log(integral)/M+2*(loggamma(q)-loggamma(q+.5))
        h=.002
        a,b,c,d,e=[phi(3+i*h) for i in (-2,-1,0,1,2)]
        assert abs(c-math.log(seeds(M)[0])/M)<1e-11
        rows.append(dict(M=M,mean=(-a+8*b-8*d+e)/(12*h),
                         variance_rate=(-a+16*b-30*c+16*d-e)/(12*h*h)))
    return rows

from fractions import Fraction as F
from math import factorial,comb

def poly_mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out

def pi_bounds():
    # Alternating rational bounds on Machin's formula.
    def at(q,n):
        return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))
    lo=16*at(5,32)-4*at(239,13)
    hi=16*at(5,33)-4*at(239,12)
    assert lo<hi and hi-lo<F(1,10**43)
    return lo,hi

def zeta_coeff(k):
    # Rational part of zeta(k) divided by pi^k for positive even k.
    assert k>0 and k%2==0
    B=[F(1)]
    for n in range(1,k+1):
        B.append(-sum(comb(n+1,j)*B[j] for j in range(n))/F(n+1))
    return abs(B[k])*2**(k-1)/factorial(k)

def exact_table(M):
    # Polynomial coefficients for expanded hyperbolic integrals, even M.
    m=M//2
    assert M==2*m
    a=[F(0)]*(M-1)
    poly=[F(1)]
    for j in range(1,M):
        for i,v in enumerate(poly): a[i]+=v*2**j
        poly=poly_mul(poly,[F(j-m,j),F(1,j)])
    assert all(not x for x in a[1::2])
    c=[F(1)]
    for i in range(1,m):
        c=poly_mul(c,[1,-i*i])
    a[0]-=2*(-1)**m*(1-F(1,2**(M+1)))
    fac=F(factorial(M+1)*4**M,2**(M+1))
    Z={-i:fac*v*zeta_coeff(M+2-i) for i,v in enumerate(a) if v}
    B={2*i:(M+1)*v*zeta_coeff(2*i+2) for i,v in enumerate(c)}
    lo,hi=pi_bounds()
    def enclosure(p):
        pairs=[sorted((q*lo**j,q*hi**j)) for j,q in p.items()]
        return [sum(z[k] for z in pairs) for k in [0,1]]
    s=enclosure(Z)
    b=enclosure(B)
    assert s[0]>0
    r=[b[i]/s[1-i] for i in (0,1)]
    gap=[(b[i]-F(2,3)**M)/s[1-i]-F(1,3)**M for i in (0,1)]
    assert max(abs(float(t)-u) for t,u in zip([s[0],b[0]],seeds(M)))<1.e-12
    return dict(M=M,zero=Z,first=B,Z=s,P=b,r=r,gap=gap)

def ranking():
    v=[exact_table(m) for m in (4,6,8,10)]
    assert v[0]['P'][0]>F(2,9) and v[2]['Z'][0]>v[1]['Z'][1]
    assert v[2]['gap'][0]>max(v[0]['gap'][1],v[1]['gap'][1],v[3]['r'][1])
    def serialize(r):
        u={'M':r['M']}
        for k in ['zero','first']: u[k]={str(i):str(z) for i,z in r[k].items()}
        for k in ['Z','P','r','gap']:
            l,h=r[k]
            assert h-l<F(1,10**32)
            u[k]=[math.floor(l*10**12)/10**12,math.ceil(h*10**12)/10**12]
        return u
    return [serialize(row) for row in v]

def sampled_bridges(M,n,seed):
    # Open hyperbolic walk with radial inverse CDF, accept using last overlap only.
    rng=np.random.default_rng(seed)
    saved=[]
    count=total=0
    block=65536
    while count<n:
        z=np.zeros(block,complex)
        hol=np.ones(block,complex)
        clos=np.ones(block)
        for _ in range(M-1):
            h=rng.random(block)
            a=np.sqrt(1-h*h)*np.exp(2j*PI*rng.random(block))
            D=1+z.conjugate()*a
            hol*=D.conjugate()/abs(D)
            clos*=h/abs(D)
            z=(z+a)/D
        assert max(clos)<1+1.e-11
        hits=rng.random(block)<clos**3
        saved.append(np.angle(hol[hits]))
        count+=int(sum(hits))
        total+=block
        assert total<5000000
    angles=np.concatenate(saved)[:n]
    theory=weight(M,0)/2**(M-1)
    estimates=[np.mean(np.cos(m*angles)) for m in range(1,7)]
    assert abs(count/total/theory-1)<.08
    assert max(abs(v-moment(M,i+1)) for i,v in enumerate(estimates))<5/math.sqrt(n)
    return angles,dict(M=M,paths=n,proposals=total,accepted=count,rate=count/total,
                       expected_rate=theory,observed=estimates,
                       predicted=[moment(M,i) for i in range(1,7)])

def recover():
    _,short=sampled_bridges(4,8192,6173)
    angles,test=sampled_bridges(8,4096,3178)
    rng=np.random.default_rng(826)
    cut=.5*(moment(8,1)+moment(8,2))
    eps=.5*(moment(8,1)-moment(8,2))
    rows=[]
    # Shuffled responses on 73 unnamed dials. Build scores from the two
    # real coordinates of the complex outputs. No subtraction of labels to fit.
    for sample in angles.reshape(8,512):
        nums=rng.permutation(np.arange(-36,37))
        read=np.exp(1j*nums[:,None]*sample)
        scores=(read@read.conj().T).real/len(sample)
        edges=scores>cut
        np.fill_diagonal(edges,False)
        true=abs(nums[:,None]-nums[None,:])==1
        assert np.array_equal(edges,true)
        # Trace the graph from an unlabelled degree-one vertex.
        i=int(np.flatnonzero(edges.sum(axis=1)==1)[0])
        path=[i]
        while len(path)<len(nums):
            unseen=set(np.flatnonzero(edges[path[-1]]))-set(path)
            assert len(unseen)==1
            path.append(int(unseen.pop()))
        assert abs(nums[path[0]]-nums[path[-1]])==72
        rows.append(dict(edges=int(edges.sum()//2),min_neighbor=scores[true].min(),
                          max_other=scores[~true&~np.eye(73,dtype=bool)].max()))
    return dict(sample4=short,sample8=test,threshold=cut,margin=eps,
                failure_bound=144*math.exp(-512*eps**2/2),trials=rows)

from collective_shape_motion import shifts

def transfer():
    base=square_target(1/G**2,24)
    ground_slope,gap_slope=shifts(1,24)
    def run(label,longest,b):
        x=2*G**2*b[1]**4
        r=1-G*math.sqrt(x)
        L=4*longest
        vals=eig(r,np.arange(7))
        direct_check=None
        if longest<=20:
            alpha=-math.log(r)
            pts=max(1024,2**math.ceil(math.log2(55/alpha)))
            W=weight_grid(L,alpha,pts)
            m=np.fft.rfft(W).real
            direct_check=max(abs(m[:7]/m[0]-vals))
            assert direct_check<1.e-10
            vals=m[:7]/m[0]
        # Reuse the exact four-link routine. Its convention is to take
        # the 2*N power, so pass N=1 and the positive square roots.
        low,high=[full_square(1,x,cut,vals,np.sqrt(b),seed=386+label) for cut in [4,6]]
        return dict(index=label,L=L,x=x,unit=-math.log(vals[1])/x,
                    ratio=math.log(vals[2])/math.log(vals[1]),check=direct_check,
                    low=low,high=high,cut_error=abs(high['gap']-low['gap']),
                    slope=(high['gap']-base['gap'])/b[1]**2,
                    corrected=high['gap']-gap_slope*b[1]**2)
    own=[]
    for M in [12,16,20,24,26,28,30]:
        b=np.array([moment(M,j) for j in range(13)])
        own.append(run(M,M,b))
    matched=[]
    for N in (3,5,7,9):
        y=(10/13)**(2*N)
        M=4
        while moment(M+2,1)>y: M+=2
        f=(y-moment(M+2,1))/(moment(M,1)-moment(M+2,1))
        b=np.array([f*moment(M,k)+(1-f)*moment(M+2,k) for k in range(13)])
        assert 0<f<1 and abs(b[1]-y)<1.e-14
        row=run(N,M+2,b)
        row.update(short=M,p_short=f)
        matched.append(row)
    Ms=(224,256,288,320,352)
    _,c=cap_spectrum(.69,48,Ms)
    capped=[run(M,M,b) for M,b in zip(Ms,c)]
    for rows in [own,matched,capped]:
        assert abs(rows[-1]['corrected']-base['gap'])<3.e-6
        assert abs(rows[-1]['slope']-gap_slope)<.08
    return dict(base=base,gap_slope=gap_slope,ground_slope=ground_slope,own=own,matched=matched,capped=capped)

def spread():
    # Midpoint density of r/sqrt(M). Integrate to distinguish width from mere support.
    rows=[]
    Ms=[8,16,32,64,128,256,512]
    end=200
    u,w=radial_grid(end,10)
    z=-np.expm1(-u)
    g=np.exp(-u)
    d=g[:,None]+g[None,:]-np.outer(g,g)
    v=g*np.sqrt(w)
    kernel=np.outer(v,v)/d**2*hyp2f1(-.5,-.5,1.,np.outer(z,z))
    radius=u+2*np.log1p(np.sqrt(z))
    for k in range(1,max(Ms)//2+1):
        if 2*k in Ms:
            M=2*k
            P=v*v/(v@v)
            x=radius/math.sqrt(M)
            assert abs(v@v/seeds(M)[0]-1)<3.e-7
            rows.append(dict(M=M,scaled_mean=P@x,scaled_rms=math.sqrt(P@(x*x)),
                             beyond_four=P@(radius>4),within_two=P@(radius<2)))
        v=kernel@v
    return rows

def joint():
    # Midpoint, integrated over the disk, conditioned at a prescribed total angle.
    # F_m^2 is the pointwise Fourier coefficient. Compare the resulting two
    # normalized distributions and the a priori TV estimate.
    u,w=radial_grid(70,12)
    g=np.exp(-u)
    z=-np.expm1(-u)
    d=g[:,None]+g[None,:]-np.outer(g,g)
    x=np.outer(z,z)
    start=g*np.sqrt(w)
    core=np.outer(start,start)/d**2
    radii=u+2*np.log1p(np.sqrt(z))
    Mlist=(16,24,32)
    hist={M:[] for M in Mlist}
    for m in range(9):
        T=core*hyp2f1((-1-m)/2,(-1+m)/2,1.,x)
        v=start
        for k in range(1,17):
            if k*2 in Mlist: hist[2*k].append(v*v)
            v=T@v
    out=[]
    for M,rows in hist.items():
        rows=np.array(rows)
        ref=rows[0]/rows[0].sum()
        tail=sum(moment(M,m) for m in range(1,65))
        tail+=64**3/(M-3)*(2/64)**M/seeds(M)[0]+64/(2*M-1)*(1/4095)**M
        bound=2*tail/(1-2*tail)
        for theta in [0.,PI/2,PI]:
            v=rows[0]+2*np.cos(np.arange(1,len(rows))*theta)@rows[1:]
            v/=v.sum()
            TV=.5*sum(abs(v-ref))
            assert TV<bound and min(v)>-1.e-12
            out.append(dict(M=M,angle=theta,TV=TV,bound=bound,
                            mean=v@radii,reference=ref@radii))
    return out

from shape_clock_connection import marker,phase
from shape_plane_maxwell import half

def laboratory():
    # Compare a whole closed path in the triangular laboratory frame to disk coordinates.
    rng=np.random.default_rng(8263)
    err=amp=0.
    for _ in range(512):
        a=np.r_[0j,.925*np.sqrt(rng.random(7))*np.exp(2j*PI*rng.random(7)),0j]
        u=v=1+0j
        for z,w in zip(a,a[1:]):
            h,D=marker(half(w),half(z))
            d=1-z*w.conjugate()
            amp=max(amp,abs(h-math.sqrt((1-abs(z)**2)*(1-abs(w)**2))/abs(d)))
            u*=phase(D)/h**2
            v*=abs(d)/d
        err=max(err,abs(u-v))
    assert max(err,amp)<1.e-11,(err,amp)
    return dict(loops=512,overlap_error=amp,phase_error=err)

def cap_spectrum(R,order,Ms):
    x,w=roots_legendre(order)
    k=-.5*math.log1p(-R**2)
    t=k*(1+x)
    z=-np.expm1(-t)
    v=np.exp(-t)*np.sqrt(k*w)
    p2=np.outer(z,z)
    base=np.outer(v,v)/(1-p2)**2
    modes=[]
    for m in range(13):
        K=base*hyp2f1((m-1)/2,-(1+m)/2,1.,p2)
        vals,V=la.eigh(K)
        amp=(v@V)**2
        norm=max(abs(vals))
        logs=[math.log(amp@((vals/norm)**(M-2)))+(M-2)*math.log(norm) for M in Ms]
        modes.append((norm,logs))
    a=np.array([t[0] for t in modes])
    b=np.array([t[1] for t in modes])
    return a,np.exp(b-b[0]).T

def caps():
    rows=[]
    for R in [.45,.60,.69,math.sqrt(.5)]:
        Ms=[8,32,64,128,256,384,512,640,768]
        a,b=cap_spectrum(R,28,Ms)
        c,d=cap_spectrum(R,48,Ms)
        err=max(np.max(abs(c-a)),np.max(abs(b-d)))
        assert err<1.e-10 and np.all(b[:,1]>np.max(b[:,2:],axis=1))
        rho=a[1]/a[0]
        assert math.sqrt(3)/2<rho<1
        rows.append(dict(R=R,rmax=2*math.atanh(R),grid_change=err,norms=a.tolist(),
                         rho=rho,exponent=math.log(a[2]/a[0])/math.log(rho),
                         first=[dict(M=M,delta=r[1],second=r[2]) for M,r in zip(Ms,b)]))
    return rows

from force_contact import from_logdet,finite_contact

def contrast():
    # All settings of the four-hop demonstration, using the two earlier readouts.
    results=[]
    worst=0.
    for j in range(10,70):
        r=j/100
        for sign in [1,-1]:
            nodes=[0j,sign*r+0j,1j*r,-sign*r+0j,0j]
            a=b=1+0j
            for z,w in zip(nodes,nodes[1:]):
                h,D=marker(half(w),half(z))
                a*=phase(D)/h**2
                raw=[]
                for u in (z,-z):
                    Q=from_logdet(u,w)
                    raw.append(Q[0,0]+1j*Q[1,0])
                rec,m,x=finite_contact(*raw)
                assert m==0 and x==1 and abs(rec-z*w.conjugate())<1.e-12
                b*=x
            err=abs(np.angle(a)+sign*2*math.atan(r*r))
            worst=max(worst,err)
            assert b==1. and err<1.e-12
            results.append(dict(radius=r,direction=sign,balanced_deg=math.degrees(np.angle(a)),
                                contact_deg=math.degrees(np.angle(b))))
    return dict(rows=results,angle_error=worst)

def report(t,key=''):
    if isinstance(t,dict):
        return {k:report(v,k) for k,v in t.items()}
    if isinstance(t,(list,tuple)): return [report(v) for v in t]
    if isinstance(t,(float,np.floating)):
        if key=='residual': return round(float(t),15)
        return float(format(t,'.11g'))
    if isinstance(t,np.integer): return int(t)
    return t

def main():
    a=radial_checks()
    t=tilted()
    for row in a['costs']:
        for item in t:
            if row['M']==item['M']:
                for key in ('mean','variance_rate'):
                    assert abs(row[key]-item[key])<1.e-7,(row,item)
    d=report(dict(moments=moments(),radial=a,tilted=t,recovery=recover(),transfer=transfer(),
                  spread=spread(),joint=joint(),caps=caps(),laboratory=laboratory(),contrast=contrast()))
    d['ranking']=ranking()
    dest=ROOT/'data'/'free_shape_bridge.json'
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Verified',len(a['diagonal']),'radial integrals, 512 laboratory loops,',
          len(d['recovery']['trials']),'shuffles and',sum(len(d['transfer'][k])
          for k in ['own','matched','capped']),'four-link calculations.')
    print('Maximum relative quadrature error',max(r['relative_error'] for r in a['diagonal']))
    for k in ['own','matched','capped']:
        row=d['transfer'][k][-1]
        print(k,row['index'],row['high']['gap'],row['corrected'],row['cut_error'])

if __name__=='__main__':
    main()
