"""Independent positive-volume, CMC clock and global-modulus test on a torus."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import spsolve
from scipy.special import i0


def frame(p, q):
    e = np.exp(p)
    B = np.array([[e,e*q],[e*q,1/e+e*q*q]])
    d = np.array([[[e,e*q],[e*q,-1/e+e*q*q]],[[0,e],[e,2*e*q]]])
    return B,d


class Torus:
    def __init__(self, n, strain_only=False):
        self.n = n
        self.gain, self.inertia, self.k = .87, 1.2, -.92
        h = 1/n
        d = (np.eye(n,k=1)-np.eye(n,k=-1))/(2*h)
        d[-1,0],d[0,-1] = 1/(2*h),-1/(2*h)
        self.der = [kron(d,eye(n)).tocsr(),kron(eye(n),d).tocsr()]
        angle = 2*np.pi*np.arange(n)/n
        x,y = np.meshgrid(angle,angle,indexing="ij")
        self.p = (.28*np.cos(x)).ravel()
        q = (.11*np.cos(y)).ravel()
        if not strain_only:
            self.p += (.09*np.sin(y)).ravel()
            q += (.08*np.sin(x)).ravel()
        self.Y = np.array([[D@self.p, np.exp(self.p)*(D@q)] for D in self.der])
        bottom = np.zeros_like(self.p)
        mp = bottom if strain_only else .55+.09*self.p
        mq = bottom if strain_only else .56*q
        self.m = np.array([mp,np.exp(-self.p)*mq])
        assert abs(np.mean(mq))<1e-14
        self.current = np.einsum("iam,am->im",self.Y,self.m)
        np.testing.assert_allclose(self.current.mean(axis=1),0,atol=1e-14)

    def response(self, moduli, mom, checks=False):
        B,dB = frame(*moduli)
        b = np.linalg.inv(B)
        p = moduli[0]
        gain, I, k, D = self.gain, self.inertia, self.k, self.der
        t = gain*(mom[0]*dB[0]+np.exp(-2*p)*mom[1]*dB[1])
        lap = -sum(b[i,j]*(D[i]@D[j]) for i in range(2) for j in range(2))
        lap=lap.tocsc()
        minor=lap[1:,1:].tocsc()

        def invert_ordinary_delta(rhs):
            assert abs(np.mean(rhs))<1e-11
            v = np.r_[0,spsolve(minor,-rhs[1:])]
            return v-v.mean()

        w = [invert_ordinary_delta(gain*c) for c in self.current]

        def tracefree_gradient(w):
            dw = np.array([[di@wj for wj in w] for di in D])
            div = np.einsum("ij,ijm->m",b,dw)
            return dw+dw.swapaxes(0,1)-B[:,:,None]*div

        L=tracefree_gradient(w)+t[:,:,None]
        ll=np.einsum("ijm,ik,jl,klm->m",L,b,b,L)
        f=gain*I*np.einsum("ij,iam,jam->m",b,self.Y,self.Y)/2
        g=(ll+gain*np.sum(self.m**2,axis=0)/I)/2
        mean_v = 2*(f.mean()+np.sqrt(f.mean()**2+k*k*g.mean()))/(k*k)
        sigma = np.full(self.n**2,np.log(mean_v)/2)
        for _ in range(15):
            v=np.exp(2*sigma)
            err=lap@sigma+k*k*v/4-f-g/v
            jac=lap+diags(k*k*v/2+2*g/v,format="csc")
            if np.max(np.abs(err))<5e-11:
                break
            sigma-=spsolve(jac,err)
        assert np.max(np.abs(err))<5e-11
        energy=v.mean()/(2*gain)
        if not checks:
            return energy
        lapse=spsolve(jac,v)
        assert np.min(lapse)>0
        weighted=L*(lapse/v)
        clock_rate=2*weighted.mean(axis=2)
        shift=[invert_ordinary_delta(-2*sum(
            b[i,j]*(D[i]@weighted[j,a]) for i in range(2) for j in range(2)
        )) for a in range(2)]
        err_shift=np.max(np.abs(tracefree_gradient(shift)+2*weighted-clock_rate[:,:,None]))
        assert err_shift<1e-10
        return energy,clock_rate,err_shift,dB


def test_moving_moduli():
    box=Torus(11)
    moduli=np.array([.23,.18]); mom=np.array([.16,-.21])
    energy, measured, shift_error, dB = box.response(moduli,mom,True)
    eps=1e-5
    rates=np.array([(box.response(moduli,mom+eps*d)-box.response(moduli,mom-eps*d))/(2*eps)
                    for d in np.eye(2)])
    predicted=np.einsum("a,aij->ij",rates,dB)
    np.testing.assert_allclose(measured,predicted,atol=2e-8,rtol=0.)
    print(f"York area energy {energy:.9f}, both Hamiltonian modulus rates {rates}, "
          f"shift error {shift_error:.2e}")


def test_finite_propagation():
    """Compare canonical evolution with the independent homogeneous rod metric."""
    gain, inertia, m = .87, 1.2, .47
    initial = np.array([.23,.18,.16,-.21])
    p,q,pp,pq = initial
    B,dB = frame(p,q)
    t=gain*(pp*dB[0]+np.exp(-2*p)*pq*dB[1])
    generator=np.linalg.solve(B,t)
    area_rate=np.sqrt(2*(np.trace(generator@generator)+gain*m*m/inertia))
    elapsed=.8   # logarithmic expansion time log(k_initial/k)
    target=B@expm((2*elapsed/area_rate)*generator)

    def canonical(_,data):
        p,q,pp,pq=data
        common=np.sqrt(pp**2+np.exp(-2*p)*pq**2+m*m/(2*gain*inertia))
        return np.array([pp,np.exp(-2*p)*pq,np.exp(-2*p)*pq**2,0])/common

    motion=solve_ivp(canonical,(0,elapsed),initial,rtol=2e-12,atol=1e-14)
    assert motion.success
    end=motion.y[:,-1]
    measured=frame(*end[:2])[0]
    np.testing.assert_allclose(measured,target,atol=2e-12,rtol=0.)
    assert abs(end[0]-p)>.1 and abs(end[1]-q)>.05
    print(f"finite homogeneous rod evolution to {end[:2]}, "
          f"matrix error {np.linalg.norm(measured-target):.2e}")


def test_stress_torque():
    # The measured area should vary with shape even at zero global momentum.
    eps=1e-5
    for n in (9,17,33):
        box=Torus(n,strain_only=True)
        plus=box.response(np.array([2*eps,0.]),np.zeros(2))
        minus=box.response(np.array([-2*eps,0.]),np.zeros(2))
        force=(minus-plus)/(2*eps)
        k_eff=n*np.sin(2*np.pi/n)
        discrete=(box.inertia/box.k**2)*k_eff**2*(
            .28**2-.11**2*np.mean(np.exp(2*box.p)))
        continuum=(box.inertia/box.k**2)*(2*np.pi)**2*(.28**2-.11**2*i0(.56))
        np.testing.assert_allclose(force,discrete,atol=2e-8)
        print(f"{n} cells per axis: stress-induced torque {force:.8f}, continuum {continuum:.8f}")
    assert abs(force-continuum)<.055


if __name__=="__main__":
    test_moving_moduli()
    test_finite_propagation()
    test_stress_torque()
