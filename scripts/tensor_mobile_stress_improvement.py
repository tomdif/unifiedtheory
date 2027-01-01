"""Clock positivity, an elastic Bragg measurement and the native pressure calibration."""
import numpy as np
import scipy.linalg as la

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


def scalar_star():
    mass = 1.
    for a in (.5, .125, .03125):
        lows, highs = np.sort(np.roots([12.,(mass*a)**2,-(mass*a)**2/4]))
        def site(xi):
            e = np.eye(7)
            mat = mass**2*np.outer(e[0],e[0])/2
            for y in range(1,7):
                mat += np.outer(e[y]-e[0],e[y]-e[0])/(4*a*a)
                mat -= xi*(np.outer(e[y],e[y])-np.outer(e[0],e[0]))/a**2
            return la.eigvalsh(mat)[0]
        for endpoint in (lows,highs):
            assert abs(site(endpoint)) < 1e-11
            assert site(.99*endpoint)>0 and site(1.01*endpoint)<0
        print(f"3D positive local energies, ma={mass*a:g}: [{lows:.8f}, {highs:.8f}]")


def bragg():
    # A constant-transverse sector of the 3D periodic quadratic Hamiltonian.
    n,a,m,pindex=26,.5,1.,2
    pos=np.arange(n)
    p=2*np.pi*pindex/(n*a)
    q=2*p
    d=(np.roll(np.eye(n),1,axis=1)-np.eye(n))/a
    lap=-d.T@d
    energy=np.hypot(m,2*np.sin(a*p/2)/a)
    phat2=energy**2-m**2
    qhat2=(2*np.sin(a*q/2)/a)**2
    base=(energy**2+m**2-phat2*np.cos(a*q/2))/(2*energy)
    def splitting(xi, amplitude):
        lapse=1+amplitude*np.cos(q*a*pos)
        edges=(lapse+np.roll(lapse,-1))/2
        potential=np.diag(m*m*lapse-2*xi*(lap@lapse)) + d.T@(edges[:,None]*d)
        root=np.sqrt(lapse)
        frequencies=np.sqrt(la.eigvalsh(root[:,None]*potential*root[None,:]))
        neighbors=np.sort(frequencies[np.argsort(abs(frequencies-energy))[:2]])
        return (neighbors[1]-neighbors[0])/amplitude
    for xi in (-.05, 0., .05):
        measured=(4*splitting(xi,.0005)-splitting(xi,.001))/3
        predicted=base+xi*qhat2/energy
        np.testing.assert_allclose(measured,predicted,atol=3e-10)
        print(f"Propagating scalar Bragg doublet, xi={xi:+g}: slope {measured:.9f}, "
              f"inferred xi {energy*(measured-base)/qhat2:+.9f}")


def ward_and_tomography():
    eta=np.diag([-1.,1.,1.,1.])
    def trace(t):
        return np.sum(t*eta)
    def num(a,b):
        return np.sum((eta@a@eta)*b)-trace(a)*trace(b)/2
    def beam(t,px,py,m=1.):
        e=np.sqrt(m*m+t*t+px*px+py*py)
        p=np.array([e,px,py,-t])
        out=np.array([e,px,py,t])
        return (np.outer(out,p)+np.outer(p,out)-eta*(out@eta@p+m*m))/(2*e)
    q=np.array([0.,0.,0.,.79])
    q2=q@eta@q
    improved=np.outer(q,q)-eta*q2
    sa,sb=.084,-.119
    left,right=beam(q[-1]/2,.23,.61),beam(q[-1]/2,-.6,.24)
    for t in (left,right,improved):
        assert la.norm(q@eta@t)<1e-14
    shift=(num(left+sa*improved,right+sb*improved)-num(left,right))/q2
    predicted=(sa*trace(right)+sb*trace(left)-3*q2*sa*sb)/2
    np.testing.assert_allclose(shift,predicted,atol=1e-14)
    tdir=np.diag([0.,1.,-1.,0.])/np.sqrt(2)
    assert abs(np.sum(tdir*improved))<1e-14
    print(f"Transverse Ward identity and contact shift {shift:.9f}")
    ix=np.triu_indices(3)
    momenta=[(0.,0.),(.7,0.),(-.7,0.),(0.,.7),(0.,-.7),(.7,.7)]
    for xi in (-.05,0.,.05):
        blind=1/np.sqrt(.5-3*xi)
        ranks=[]
        for wave in (.95*blind,blind,1.05*blind):
            q=np.array([0.,0.,0.,wave])
            imp=np.outer(q,q)-eta*wave**2
            rows=[]
            for px,py in momenta:
                e=np.sqrt(1+px**2+py**2+wave**2/4)
                rows.append((beam(wave/2,px,py)+xi*imp/e)[:3,:3][ix])
            ranks.append(np.linalg.matrix_rank(rows,tol=1e-10))
        assert ranks==[6,5,6]
        print(f"xi={xi:+g}, loss of one measurable trace direction at Q/m={blind:.8f}")


def geometric_gain():
    symbols = symbol_functions(stencil_symbols()[0])
    gain, stress, slow = -.42,.67,.85
    p=np.array([.5,.5,0,0,0,0])
    tt=np.array([1.,-1.,0.,0.,0.,0.])/np.sqrt(2)
    q=np.array([0.,0.,.59])
    _, row, c, _ = symbols(q)
    row=row[0]
    ell=np.dot(2*np.sin(q/2),2*np.sin(q/2))
    r=0.
    for capacity in (4,16,64):
        stiff=capacity**2
        spring=(r+slow*ell)*np.eye(6)+stiff*c.conj().T@c
        loads=np.column_stack([gain*stiff*row.conj(),stress*p,stress*tt])
        measured=(loads.conj().T@la.solve(spring,loads,assume_a='pos')).real
        dust, mixed, grav = measured[0,0]-gain**2*stiff,measured[0,1],measured[2,2]
        ratio=-dust*grav/(2*mixed**2)
        expected=1+(r+slow*ell)/(2*stiff*ell**2)
        np.testing.assert_allclose(ratio,expected,rtol=2e-11)
        print(f"Full native stiffness, R={capacity}: residue ratio {ratio:.9f}, "
              f"contact-subtracted dust sign {np.sign(dust):+.0f}")


def multiport():
    from math import comb, factorial

    rng=np.random.default_rng(18418)
    c=rng.normal(size=(6,4))+1j*rng.normal(size=(6,4))
    form=rng.normal(size=(4,4))
    bare=form.T@form+np.eye(4)
    form=rng.normal(size=(6,6))
    penalty=form.T@form+.6*np.eye(6)
    vals,vec=la.eigh(penalty)
    root=(vec*np.sqrt(vals))@vec.T
    gain=rng.normal(size=6)
    press=rng.normal(size=4)
    metric=c@la.solve(bare,c.conj().T,assume_a='pos')
    eig,basis=la.eigh(root@metric@root)
    weights=abs(basis.conj().T@root@gain)**2
    assert max(abs(eig[:2]))<1e-12 and eig[2]>0
    order,step,x=4,.13,.47
    differences=np.array([(-1)**(order-j)*comb(order,j) for j in range(order+1)])
    worst=0.
    for strength in (1.,17.,311.):
        direct=[]
        bound=[]
        spectral=[]
        for y in x+step*np.arange(order+1):
            a=y*bare
            cc=y*c
            k=strength*penalty
            dd=la.inv(la.inv(k)+cc@la.solve(a,cc.conj().T,assume_a='pos'))
            cost=(gain@dd@gain).real
            mix=press@la.solve(a,cc.conj().T@dd@gain,assume_a='pos')
            loss=(press@(la.inv(a)-la.inv(a+cc.conj().T@k@cc))@press).real
            bound.append(abs(mix)**2/(cost*loss))
            # A regulator-divergent *quadratic local* counterterm of either sign.
            direct.append(cost-strength*(2+y-.4*y*y))
            spectral.append(strength*sum(weights[:2])+
                            sum(weights[2:]/(1/strength+y*eig[2:])))
            worst=max(worst,abs(cost-spectral[-1])/(1+cost))
        predicted=sum(w/e*factorial(order)*step**order/
                      np.prod(x+1/(strength*e)+step*np.arange(order+1))
                      for e,w in zip(eig[2:],weights[2:]))
        measured=np.dot(differences,direct)
        np.testing.assert_allclose(measured,predicted,rtol=3e-5,atol=2e-9)
        assert max(bound)<1 and measured>0
        print(f"Redundant six-port network kappa={strength:g}: squared Gram ratio "
              f"{max(bound):.6f}, fourth contact-free difference {measured:.9f}")
    assert worst<1e-10


def auxiliary_loophole():

    # Ground both ends so every localized source has an isolated finite graph response.
    lap=np.array([[2.,-1.],[-1.,2.]])
    cutoff=10
    ann=np.diag(np.sqrt(np.arange(1,cutoff)),1)
    number=np.diag(np.arange(cutoff)+.5)
    rho_a=np.array([.6,0.]); rho_b=np.array([0.,.4])
    for kappa in (3.,15.):
        spring=lap+np.eye(2)/kappa
        vals,unit=la.eigh(spring)
        freq=kappa*np.sqrt(vals)
        def ground(rho):
            value=kappa*(rho@rho)/2
            for i in range(2):
                shift=(unit[:,i]@rho)*kappa/np.sqrt(2*freq[i])
                micro=freq[i]*number-shift*(ann+ann.T)
                value+=la.eigvalsh(micro,subset_by_index=(0,0))[0]
            return value
        cross=ground(rho_a+rho_b)+ground(0*rho_a)-ground(rho_a)-ground(rho_b)
        predicted=-rho_a@la.solve(spring,rho_b)
        np.testing.assert_allclose(cross,predicted,rtol=1e-10)
        print(f"Local positive oscillators kappa={kappa:g}, closed quantum cross "
              f"energy {cross:.9f}, minimum excitation {min(freq):.6f}")

    # Integrate the longitudinal Fourier coordinate exactly. Its 1D inverse
    # has kernel exp(-|x|alpha)/(2 sinh(alpha)). Open Gauss nodes resolve
    # the remaining integrable corner without a large-time heat-kernel tail.
    nodes,weights=np.polynomial.legendre.leggauss(260)
    knot=np.pi*(1+nodes)/2
    chord=4*np.sin(knot/2)**2
    def green(distance,mass2):
        alpha=2*np.arcsinh(np.sqrt(chord[:,None]+chord[None,:]+mass2)/2)
        return weights@(np.exp(-distance*alpha)/(8*np.sinh(alpha)))@weights
    outer=12
    massless=green(outer,0.)
    for kappa in (500.,50000.,5.e6):
        finite=green(outer,1/kappa)
        print(f"3D attractive binding at separation {outer}, kappa={kappa:g}, "
              f"fraction of massless tail {finite/massless:.7f}")
        assert 0<finite<massless
    assert finite/massless>.99


if __name__=='__main__':
    scalar_star()
    bragg()
    ward_and_tomography()
    geometric_gain()
    multiport()
    auxiliary_loophole()
