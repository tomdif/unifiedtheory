#!/usr/bin/env python3
"""Replay the tests of SHAPE_PLANE_MAXWELL.md. All link phases start with marker overlaps.
The matter loops, sampling and time scalings are additions to the earlier carrier.
"""
from shape_clock_connection import marker, phase
import itertools
from functools import lru_cache
import math
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy import linalg as la

ROOT=Path(__file__).resolve().parents[1]
K=1/math.sqrt(2)
RHO=math.sqrt(K)
R=2*math.atanh(RHO)

def check(a,b,tol=2e-12):
    np.testing.assert_allclose(a,b,atol=tol,rtol=0)

def exact():
    t,x,y,z=coord=sp.symbols('t x y z',real=True)
    metric=sp.diag(-1,1,1,1)
    def d(f):
        return sp.Matrix([sp.diff(f,i) for i in coord])
    def dot(a,b):
        return (d(a).T*metric*d(b))[0]
    def box(f):
        return (sp.hessian(f,coord)*metric).trace()
    def residual(F):
        return sp.Matrix([sum(sp.diff((metric*F*metric)[i,j],c)
                              for i,c in enumerate(coord)) for j in range(4)]).applyfunc(sp.simplify)
    F=sp.zeros(4)
    for u,v in [(x,sp.cosh(t)),(z,y)]:
        assert sp.simplify(box(u)-2*dot(u,v)/v)==0
        assert sp.simplify(box(v)+(dot(u,u)-dot(v,v))/v)==0
        p=-1/(2*v)
        F+=d(p)*d(u).T-d(u)*d(p).T
    res=residual(F)
    w={t:sp.log(2),y:sp.Integer(1)}
    vals=[q.subs(w).rewrite(sp.exp).simplify() for q in [F[0,1],F[2,3],F[0,1]*F[2,3],res[1],res[3]]]
    assert vals==[sp.Rational(6,25),sp.Rational(1,2),sp.Rational(3,25),-sp.Rational(14,125),-1]
    p,q=x*x-2,t+z
    nullF=d(p)*d(q).T-d(q)*d(p).T
    rr=residual(nullF)
    assert rr==sp.Matrix([-2,0,0,2]) and d(p).dot(rr)==d(q).dot(rr)==0
    assert (nullF*metric*nullF.T*metric).trace()==nullF.det()==0
    # Symbolic determinant of the oriented hopping ring, with the holonomy on one edge.
    k,u=sp.symbols("k u",nonzero=True)
    mat=sp.eye(4)-k*sp.Matrix([[0,1,0,u],[1,0,1,0],[0,1,0,1],[1/u,0,1,0]])
    assert (mat.det()-1+4*k**2-k**4*(2-u-1/u)).expand()==0
    return dict(Ftx_Fyz_pf_Rx_Rz=[str(i) for i in vals],null_residual=[int(i) for i in rr],
                determinant='1-4*k^2+2*k^4*(1-cos(theta))')

def shapes(X):
    t,x,y,z=X
    return [(x,math.cosh(t)),(z,y)]

def smooth_flux(X,h,i,j):
    e,f=np.eye(4)[[i,j]]*h/2
    path=[shapes(X+a) for a in [-e-f,e-f,e+f,-e+f]]
    amplitude=1.
    for src,dst in zip(path,path[1:]+path[:1]):
        for a,b in zip(src,dst):
            H,D=marker(b,a)
            amplitude*=H*phase(D)
    return np.angle(amplitude)/h**2

def smooth():
    X=np.array([math.log(2.),.15,1.,-.22])
    rows=[]
    for h in [.08,.04,.02,.01,.005,.0025]:
        def values(i,j):
            e=np.eye(4)[i]*h
            return (smooth_flux(X,h,i,j),(smooth_flux(X+e,h,i,j)-smooth_flux(X-e,h,i,j))/(2*h))
        E,dE=values(0,1)
        B,dB=values(2,3)
        mixed=max(abs(smooth_flux(X,h,i,j)) for i in [0,1] for j in [2,3])
        assert mixed<2e-9
        rows.append(dict(step=h,E=E,B=B,pf=E*B,Rx=-dE,Rz=dB,mixed=mixed))
    check([E,B,E*B,-dE,dB],[.24,.5,.12,-.112,-1],2e-5)
    return rows

def half(z):
    w=1j*(1+z)/(1-z)
    return w.real,w.imag

def interp(z,w,t):
    if t==1: return w
    q=(w-z)/(1-z.conjugate()*w)
    u=math.tanh(t*math.atanh(abs(q)))*q/abs(q)
    return (z+u)/(1+z.conjugate()*u)

def hinge(phi,m=1):
    b=RHO*np.exp(1j*phi)
    corners=[0.,b,2*b.real/(1+K),b.conjugate(),0.]
    raw=1.
    worst=0.
    for z,w in zip(corners,corners[1:]):
        a=half(z)
        for j in range(1,m+1):
            c=half(interp(z,w,j/m))
            h,D=marker(c,a)
            worst=max(worst,abs(h-1/math.cosh(R/(2*m))))
            raw*=h*phase(D)
            a=c
    return raw/abs(raw),abs(raw),worst

def moment(n):
    if n==0: return 1.
    j=n//2
    return ((-1.)**j)*math.comb(2*j,j)/(2*4**j)

def hinges():
    # Quadrature in bend angle. Compare the finite oscillator product to the disk expression.
    angles=np.arange(1024)*math.pi/1024
    samples=[hinge(p) for p in angles]
    w=np.array([x[0] for x in samples])
    h=1-K*np.exp(2j*angles)
    err=np.max(abs(w-h.conjugate()/h))
    assert err<2e-12 and max(x[2] for x in samples)<1e-12
    cm=[np.mean(w**n) for n in range(41)]
    me=max(abs(x-moment(n)) for n,x in enumerate(cm))
    assert me<2e-12
    tail=[dict(N=N,bound=6*4.**(-N),
               partial=2*sum(moment(n)**(2*N) for n in range(1,301)),
               mean_plaquette=2.**(-8*N)) for N in (2,4,8,12)]
    loss=[]
    for m in [1,8,64,512,4096]:
        angle,amp,errh=hinge(.49,m)
        check(angle,hinge(.49)[0],2e-10)
        assert errh<1e-12
        expected=24*8*m*math.log(math.cosh(R/(2*m)))
        measured=-2*8*math.log(amp)
        check(measured,expected,3e-10)
        assert 0<=measured<=3*8*R**2/m
        loss.append(dict(segments=m,amplitude=amp**16,log_loss=measured))
    return dict(angles=len(w),phase_error=err,moment_error=me,
                moments=[x.real for x in cm[:9]],tails=tail,loss_N8=loss,
                side_length=R),w


def native_triangles():
    # Pin O, integrate two free vertices by the original b=3 invariant amplitude law.
    # (1-x)(1-y) radial weights. Gauss product with a periodic trapezoid in angle.
    def grid(count):
        x,w=np.polynomial.legendre.leggauss(count)
        x,w=(x+1)/2,w/2
        s=np.sqrt(x[:,None]*x[None,:])
        v=(1-x)*w
        weights=v[:,None]*v[None,:]
        moments=np.zeros(7)
        for theta in np.arange(16*count)*(math.pi/(16*count))+math.pi/(32*count):
            c=1-s*np.exp(1j*theta)
            omega=weights/abs(c)**3
            f=abs(c)/c
            d=1.
            for j in range(len(moments)):
                moments[j]+=np.sum(omega*d.real)
                d=d*f
        return moments/moments[0]
    # Independent series via the angular projection, common factor cancels.
    n=np.arange(7)
    a,b=(3+n)/2,(3-n)/2
    terms=np.ones(len(n))
    sums=terms.copy()
    for j in range(20000):
        terms*=(j+a)*(j+b)/(j+3)**2
        sums+=terms
    low=grid(28)
    fine=grid(80)
    estimate=sums/sums[0]
    check(estimate,fine,3e-5)
    # Match marker products to the disk measure at sample triangles.
    errors=[]
    for a,b,p in itertools.product([.11,.44,.85,.93],[.16,.52,.89],[.02,.61,2.23,4.12]):
        z=a*np.exp(1j*p)
        raw=1.
        vac=1.
        for s,t in [(0.,z),(z,b),(b,0.)]:
            h,D=marker(half(t),half(s))
            raw*=phase(D)
            vac*=h**3
        c=1-z*b
        errors.extend([abs(raw/abs(raw)-abs(c)/c),abs(vac-((1-a*a)*(1-b*b)/abs(c))**3)])
    assert max(errors)<2.e-12
    return dict(moments=estimate.tolist(),grid80=fine.tolist(),grid28=low.tolist(),
                marker_error=max(errors),first_power64=estimate[1]**64)

def blocks(dst,src,top,full=False):
    # Hermite generating function of the original real wavefunctions.
    from shape_clock_connection import frame
    M=np.vstack([frame(dst),frame(src)])
    S=M.T@M
    h=2/math.sqrt(la.det(S))
    G=2*M@la.solve(S,M.T)-np.eye(4)
    @lru_cache(None)
    def f(alpha):
        if sum(alpha)==0:
            return h
        i=next(i for i,a in enumerate(alpha) if a)
        lower=list(alpha)
        lower[i]-=1
        total=0.
        for j,v in enumerate(lower):
            if v:
                q=lower.copy()
                q[j]-=1
                total+=G[i,j]*math.sqrt(v/alpha[i])*f(tuple(q))
        return total
    if full:
        indices=[(n-i,i) for n in range(top+1) for i in range(n+1)]
        return np.array([[f(s+t) for t in indices] for s in indices])
    return [np.array([[f((n-i,i,n-j,j)) for j in range(n+1)] for i in range(n+1)])
            for n in range(top+1)]

def controls():
    ground=np.fft.rfft(np.ones(256))/256
    check(ground[1:],0.)
    # Even three copies limited to the first two shells lack the fourth flux.
    theta=np.arange(256)*2*math.pi/256
    cutoff=np.fft.rfft((1+.86*np.cos(theta))**3)/256
    check(cutoff[4:],0.)
    assert cutoff[3].real>0.
    z,w=.23j,.25
    rows=[]
    for top in (1,3,5,7,9,11):
        U=np.eye((top+1)*(top+2)//2)
        for src,dst in [(0.,z),(z,w),(w,0.)]:
            U=blocks(half(dst),half(src),top,full=True)@U
        err=np.max(abs(U[:3,:3]-np.eye(3)))
        rows.append(dict(cut=top,error=err,angle=np.angle(phase(U[1:3,1:3]))))
    assert err<1e-5 and rows[0]['angle']>.05
    return dict(unresolved=rows,ground_first=abs(ground[1]),cutoff_fourth=abs(cutoff[4]))

def oscillator():
    # A closed triangle transported by real, energy-resolved Hermite overlaps.
    z,w=.56*np.exp(1.17j),.61
    c=1-z*w
    theta=-np.angle(c)
    goal=np.array([math.sin((n+1)*theta)/math.sin(theta) for n in range(5)])
    rows=[]
    for m in [4,16,64,256,1024]:
        prod=[np.eye(n+1) for n in range(5)]
        for src,dst in [(0.,z),(z,w),(w,0.)]:
            a=half(src)
            for j in range(1,m+1):
                b=half(interp(src,dst,j/m))
                d=blocks(b,a,4)
                if j==1:
                    check(d[1],marker(b,a)[1])
                prod=[u@v for u,v in zip(d,prod)]
                a=b
        v=np.array([np.trace(q) for q in prod])
        err=np.max(abs(v-goal))
        rows.append(dict(m=m,traces=v.tolist(),max_error=err))
    assert err<.1 and err<rows[-2]['max_error']/3.5
    # Thermal traces computed by direct summation over each shell.
    testerr=0.
    for r in [.17,.6,.94]:
        for phi in [theta,.8,1.4,2.79]:
            total=sum(r**n*math.sin((n+1)*phi)/math.sin(phi) for n in range(1200))
            exact=1/(1-2*r*math.cos(phi)+r*r)
            testerr=max(testerr,abs(total-exact))
    assert testerr<2e-12
    return dict(angle=theta,targets=goal.tolist(),shells=rows,thermal_error=testerr)

def hopping(gamma):
    return 1/math.sqrt(2*(1+math.sqrt(1+1/(2*gamma))))

def det4(mat):
    # Fixed permutation order avoids vendor-dependent changes in reported roundoff.
    positive,negative=[],[]
    for p in itertools.permutations(range(4)):
        v=math.prod(complex(mat[i,p[i]]) for i in range(4))
        sign=sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        (negative if sign%2 else positive).append(v)
    return sum(positive)-sum(negative)

def rings(w):
    # Draw from the actual marker angles. Neither feed the plaquette phase into H
    # nor set three edges to one in this test.
    rng=np.random.default_rng(18249)
    err=0.
    gauge_err=0.
    mineig=1.
    for _ in range(96):
        links=np.prod(rng.choice(w,size=(4,16)),axis=1)
        links[-2:]=links[-2:].conjugate()
        V=np.exp(2j*math.pi*rng.random(4))
        H=np.zeros((4,4),complex)
        for i,u in enumerate(links):
            H[(i+1)%4,i]=u
        H+=H.conj().T
        H2=np.array([[complex(V[i])*complex(H[i,j])*complex(V[j]).conjugate()
                      for j in range(4)] for i in range(4)])
        for gamma in [.002,.2,12.,350.]:
            k=hopping(gamma)
            mat=np.eye(4)-k*H
            det=det4(mat)
            check(det,la.det(mat))
            mineig=min(mineig,la.eigvalsh(mat)[0])
            prediction=(1-4*k*k)*(1+gamma*(1-links.prod().real))
            err=max(err,abs(det-prediction))
            gauge_err=max(gauge_err,abs(det-det4(np.eye(4)-k*H2)))
    assert err<1e-12 and gauge_err<1e-12 and mineig>0
    return dict(rings=384,max_det_error=err,frame_error=gauge_err,min_precision_eigenvalue=mineig)

def eig(r,n):
    return r**n*(1+n*(1-r*r)/(1+r*r))

def triple(r,n):
    return r**n*(1+(3*n*(1-r**4)+n**2*(1-r*r)**2)/(2*(1+4*r*r+r**4)))

def gamma_from_r(r):
    return 2*r/(1-r)**2

def from_gamma(gamma):
    return gamma/(1+gamma+math.sqrt(1+2*gamma))

def test_fourier():
    n=np.arange(21)
    errs=[]
    theta=np.arange(32768)*(2*math.pi/32768)
    for r in [.132,.75,.938,.991,.999]:
        gamma=gamma_from_r(r)
        check(hopping(gamma)**4*2/(1-4*hopping(gamma)**2)/gamma,1.,2e-8)
        for count in [1,2,3]:
            wt=(1+2*gamma*np.sin(theta/2)**2)**(-count)
            raw=np.fft.rfft(wt)
            pred=[r**n,eig(r,n),triple(r,n)][count-1]
            errs.append(np.max(abs(raw[n]/raw[0]-pred)))
    assert max(errs)<5e-12
    # Independent angular integral over the four temporal vertex phases of
    # a square. A 3-site rule is exact here since exponents run from -2 to 2.
    v=np.exp(2j*math.pi*np.array(list(itertools.product(range(3),repeat=4)))/3)
    keep=[]
    for flux in itertools.product([-1,0,1],repeat=4):
        integral=np.mean(np.prod((v*np.roll(v.conj(),-1,axis=1))**np.array(flux),axis=1))
        check(integral,int(len(set(flux))==1))
        if abs(integral)>.5:
            keep.append(flux)
    return dict(error=max(errs),max_mode=20,gauss_allowed=keep,gauss_total=81)

def transfer():
    # a=1, no spatial truncation for the analytic coefficients.
    # The small single-square diagonalization uses a finite flux cutoff.
    g=.83
    def spectrum(cut,tau=None):
        n=np.arange(-cut,cut+1)
        if tau is None:
            A=np.diag(2*g*g*n**2+1/g**2)-np.diag(np.ones(len(n)-1),1)/(2*g*g)
            H=A+np.triu(A,1).T
            en=la.eigvalsh(H)
            return en[1]-en[0]
        r=1-g*math.sqrt(3*tau)
        u=from_gamma(tau/(3*g*g))
        # Four temporal faces, half of the electric factors on each side.
        q=triple(r,abs(n))**2
        M=q[:,None]*triple(u,abs(n[:,None]-n[None,:]))*q[None,:]
        vals=la.eigvalsh(M)
        return -math.log(vals[-2]/vals[-1])/tau
    ref=spectrum(20)
    check(ref,spectrum(10),1e-11)
    rows=[]
    for tau in [.04,.01,.0025,.000625,.00015625,.0000390625,.000009765625,.00000244140625,.0000006103515625]:
        r=1-g*math.sqrt(3*tau)
        electric=lambda n:-math.log(triple(r,n))/tau
        ratio=electric(2)/electric(1)
        gap=spectrum(20,tau)
        check(gap,spectrum(10,tau),1e-8)
        r2=1-g*math.sqrt(tau)
        rows.append(dict(tau=tau,three_copy_ratio=ratio,zero_angle_occupation=6*r/(1-r),
                         two_copy_ratio=math.log(eig(r2,2))/math.log(eig(r2,1)),one_copy_ratio=2.,
                         electric=electric(1),one_copy=-math.log(r)/tau,
                         magnetic=3*math.log1p(tau/(3*g*g))/tau,gap=gap,kappa=hopping(gamma_from_r(r))))
    assert abs(ratio-4)<.01 and abs(gap-ref)<.01
    return dict(g=g,limit_E1=g*g/2,limit_magnetic=1/g**2,limit_gap=ref,rows=rows)

def doubling():
    # The Fourier cut at flux one and two distinguishes the doubled loop
    # even when the gcd of the charges is one. Use an algebraic check and a direct transform.
    r,j=sp.symbols('r j')
    q=r**3
    h=(1-r*r)/(1+r*r)
    def series(poly):
        m=sp.Poly(poly,j)
        return m.nth(0)/(1-q)+m.nth(1)*q/(1-q)**2+m.nth(2)*q*(1+q)/(1-q)**3
    def coefficient(n,a,b):
        left=(1+(2*j+n)*a)*(1+j*b)
        right=(1+(2*(j+1)-n)*a)*(1+(j+1)*b)
        return r**n*series(left)+r**(3-n)*series(right)
    exact={}
    for key,a,b in [('12',0,0),('112',h,0),('122',0,h)]:
        c0=coefficient(0,a,b)
        f=[sp.factor((c0-coefficient(n,a,b))/(c0*(1-r)**2)) for n in [1,2]]
        exact[key]=[str(v.subs(r,1)) for v in f]
        if key=='12':
            assert f[0]==f[1]
    assert exact=={'12':['1','1'],'112':['1/10','2/5'],'122':['5/8','1/4']}
    rows=[]
    theta=np.arange(65536)*(2*math.pi/65536)
    for delta in [.2,.05,.0125,.003125,.00078125]:
        rate=gamma_from_r(1-delta)
        out=dict(delta=delta)
        for charges in ['1','2','11','12','111','112','122','222']:
            f=np.ones(len(theta))
            for k in charges:
                f/=1+2*rate*np.sin(int(k)*theta/2)**2
            mu=np.fft.rfft(f).real
            lam=mu[:13]/mu[0]
            if charges in ('2','222'):
                check(lam[1::2],0.,3e-12)
                out[charges]=None
            else:
                out[charges]=math.log(lam[2])/math.log(lam[1])
                if charges=='12':
                    check(lam[1],lam[2],2e-13)
                if charges in ('112','122'):
                    errors=[]
                    for n in range(1,13):
                        ref=n*n/10 if charges=='112' else n*n/16+9/32*(1-(-1)**n)
                        errors.append(abs((1-lam[n])/delta**2/ref-1))
                    out['relative_'+charges]=max(errors)
        rows.append(out)
    check([out[k] for k in ('1','11','12','111','112','122')],[2,4,1,4,4,.4],.004)
    assert max(out['relative_112'],out['relative_122'])<.001
    return dict(exact=exact,steps=rows)

def clock():
    # Linearizing the most general local energy, then substituting the inferred stiffnesses.
    a,b,mix=sp.zeros(3),sp.zeros(3),sp.zeros(3)
    p=sp.symbols("p0:21")
    for i,(j,k) in enumerate(itertools.combinations_with_replacement(range(3),2)):
        a[j,k]=a[k,j]=p[i]
        b[j,k]=b[k,j]=p[i+6]
    mix=sp.Matrix(3,3,p[12:])
    I=[sp.eye(6)[:,i] for i in range(6)]
    eq=[]
    alpha=sp.Rational(83,100)**2
    residual=[]
    wrong=[]
    for state in I+[u+v for u,v in itertools.combinations(I,2)]:
        D,B=state[:3,:],state[3:,:]
        eq.extend((a*D+mix*B).cross(B)+D.cross(b*B+mix.T*D))
        P=D.cross(B)
        residual.extend((alpha*D).cross(B/alpha)-P)
        wrong.extend((alpha*D).cross(11*B/(10*alpha))-P)
    rank=sp.Matrix(eq).jacobian(p).rank()
    assert rank==19 and max(map(abs,residual))==0 and max(map(abs,wrong))==sp.Rational(1,10)
    # The discrete curl complex on an 8^3 periodic box. Skip the three harmonic zero modes.
    n=0
    for k in itertools.product(range(8), repeat=3):
        if not any(k): continue
        d=np.exp(2j*math.pi*np.array(k)/8)-1
        x,y,z=d
        curl=np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
        check(curl@d,np.zeros(3))
        val=d.conj()@d
        check(la.eigvalsh(curl.conj().T@curl),[0,val,val])
        n+=1
    return dict(settings=21,linear_rank=rank,max_error=0,mistuned_max=.1,nonzero_momenta=n)

def waves():
    # Hamilton's equations in temporal gauge on the invariant z-only sector.
    rows=[]
    T=1.4
    for n in (16,32,64,128,256):
        a=2*math.pi/n
        z=a*np.arange(n)
        def target(t):
            return np.array([np.cos(z)*math.cos(t),np.sin(z)*math.sin(t),
                            -np.cos(z)*math.sin(t),np.sin(z)*math.cos(t)])
        def rhs(t,y):
            A=y.reshape(4,n)
            flux=np.sin(np.roll(A[:2],-1,axis=1)-A[:2])
            return np.vstack([A[2:],(flux-np.roll(flux,1,axis=1))/a**2]).ravel()
        sol=solve_ivp(rhs,[0.,T],(a*target(0.)).ravel(),method='DOP853',rtol=1e-12,atol=1e-14)
        assert sol.success
        state=sol.y[:,-1].reshape(4,n)/a
        err=np.max(abs(state-target(T)))
        curl=(np.roll(state[:2],-1,axis=1)-np.roll(state[:2],1,axis=1))/(2*a)
        pf=np.mean(-state[2]*curl[1]+state[3]*curl[0])
        rows.append(dict(n=n,state_error=err,mean_pf=pf))
    assert err<.0001 and abs(pf+.5*math.cos(2*T))<.00015
    return rows

def main():
    hs,w=hinges()
    results=dict(doubling=doubling(),exact=exact(),controls=controls(),native=native_triangles(),oscillator=oscillator(),smooth=smooth(),hinges=hs,rings=rings(w),
                 spectra=test_fourier(),transfer=transfer(),clock=clock(),wave=waves())
    out=ROOT/'data'/'shape_plane_maxwell.json'
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(results,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Exact counterexamples, marker loops, matter rings, spectra, Gauss and wave checks passed.')
    print('Final ratio %.8f, gap %.8f, wave error %.5g' %
          (results['transfer']['rows'][-1]['three_copy_ratio'],
           results['transfer']['rows'][-1]['gap'],results['wave'][-1]['state_error']))

if __name__=='__main__':
    main()
