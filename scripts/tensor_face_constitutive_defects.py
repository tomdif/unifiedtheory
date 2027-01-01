"""Spatial and canonical defects in the flat-link face Hamiltonian."""
from functools import reduce

import numpy as np
import scipy.linalg as la
import sympy as sp


EPS = np.array([[[int(sp.LeviCivita(i,j,k)) for k in range(3)]
                 for j in range(3)] for i in range(3)])
I = np.eye(3)


def random_checks():
    rng = np.random.default_rng(53)
    residuals = []
    for _ in range(12):
        e = la.expm(rng.normal(scale=.3,size=(3,3)))
        de = rng.normal(size=(3,3,3))  # derivative, spatial component, frame index
        v = la.det(e)
        dual = la.inv(e)
        q = e@e.T
        b = v*dual.T
        grad_b = np.array([v*np.trace(dual@d)*dual.T-v*dual.T@d.T@dual.T for d in de])
        div_b = np.einsum("iia->a",grad_b)
        curl_e = np.einsum("kij,ija->ka",EPS,de)
        face = (np.trace(curl_e.T@q@curl_e)+div_b@div_b)/(2*v)
        t = np.einsum("bi,cj,ija->abc",dual,dual,de-de.swapaxes(0,1))
        z = np.einsum("dbc,abc->ad",EPS,t)/2
        V = np.einsum("aab->b",t)
        axial = np.trace(z)
        T = np.sum(t*t)/4+np.einsum("abc,cba->",t,t)/2-V@V
        residuals += [abs(face-v*T/2-v*(V@V+axial*axial/4)),
                      la.norm(V+div_b/v)]
        # Test the actual velocity and canonical-momentum contractions.
        l = rng.normal(size=(3,3))
        y = np.trace(l)*I-l.T
        sym = (l+l.T)/2
        skew = (l-l.T)/2
        lhs = (np.sum(y*y)-np.sum(sym*sym)+np.trace(l)**2)/2
        residuals.append(abs(lhs-np.trace(l)**2-np.sum(skew*skew)/2))
        pi = rng.normal(size=(3,3))
        pi = (pi+pi.T)/2
        qt = q@pi
        j = np.trace(qt)*I/v-2*v*la.inv(b)@pi@la.inv(b).T
        hkin = v*(np.sum(j*j)-np.trace(j)**2)/2
        exact = (2*np.trace(qt@qt)-np.trace(qt)**2)/v
        residuals.append(abs(hkin-exact))
        # Independently differentiate the physical metric chart in a raw-flux direction.
        db = rng.normal(size=(3,3))
        dq = (np.trace(la.solve(b,db))*q
              -v*v*la.inv(b).T@(la.solve(b,db).T+la.solve(b,db))@la.inv(b))
        momentum = v*la.solve(b.T,j)
        residuals.append(abs(np.sum(pi*dq)-np.sum(momentum*db)))
        # Exact controlled local detector with the four spatial defects plus trace charge.
        x = np.r_[V,axial/2,np.trace(j)/np.sqrt(2)]
        gap = 3.7
        marked = np.r_[np.sqrt(gap),-x]
        h = gap*np.eye(6)-np.outer(marked,marked)
        roots = la.eigvalsh(h)
        residuals.append(max(abs(roots-np.r_[-x@x,np.full(5,gap)])))
    assert max(residuals) < 1e-9
    print(f"General nonsymmetric triads, velocities, canonical pairs and auxiliary spectra: {max(residuals):.2e}")


def conformal_vacuum_test():
    x,u = sp.symbols("x u",real=True)
    psi = 1+u*x
    f = 2*sp.log(psi)
    d,dd = sp.diff(f,x), sp.diff(f,x,2)
    # Three-dimensional conformal Ricci components, from the Christoffel formula.
    ric = sp.diag(-2*dd,-dd-d*d,-dd-d*d)
    assert sp.simplify(sp.trace(ric)) == 0
    assert sp.simplify(ric.subs(x,0)-sp.diag(4,-2,-2)*u**2) == sp.zeros(3)
    energy = (2*sp.diff(psi**2,x)**2/psi**2 + sp.diff(psi**4,x)**2/psi**6)/2
    assert sp.simplify(energy-12*u*u) == 0
    print("Curved scalar-flat vacuum patch: R=0, raw face energy density=12u².")


def four_spin_defect_port():
    half = [np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.diag([1,-1])/2]
    spins = [[reduce(np.kron,[half[i] if site==j else np.eye(2) for site in range(4)])
              for i in range(3)] for j in range(4)]
    def product(first,second):
        return sum(a@b for a,b in zip(first,second))
    exchange = product(spins[0],spins[1])+product(spins[2],spins[3])+1.5*np.eye(16)
    d = [spins[0][i]-spins[1][i] for i in range(3)]
    f = [spins[2][i]-spins[3][i] for i in range(3)]
    position = product(d,f)/np.sqrt(3)
    momentum = 1j*(exchange@position-position@exchange)/2
    vector = [sum(2*EPS[i,j,k]*spins[0][j]@spins[1][k] for j in range(3) for k in range(3))
              for i in range(3)]
    ports = vector+[position/np.sqrt(2),momentum]
    levels,basis = la.eigh(exchange)
    transitions = np.array([basis[:,1:].conj().T@op@basis[:,0] for op in ports])
    susceptibility = np.real((transitions.conj()/levels[1:])@transitions.T)
    np.testing.assert_allclose(susceptibility,np.diag([1,1,1,.25,.5]),atol=3e-14)
    values = np.array([.4,-.7,.2,.6,-.9])
    drive = sum(x*op for x,op in zip(values,ports))
    def energy(g):
        return la.eigvalsh(exchange+g*drive)[0]
    g = .003
    shift = lambda g: (energy(g)+energy(-g)-2*energy(0))/(2*g*g)
    fitted = (4*shift(g/2)-shift(g))/3
    exact = -values@susceptibility@values
    np.testing.assert_allclose(fitted,exact,atol=1e-8)
    print(f"True four-spin ground coefficient {fitted:.9f}, exact {exact:.9f}.")


def quantum_band():
    rng = np.random.default_rng(74)
    n = 6
    ports = []
    for _ in range(5):
        a = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        ports.append((a+a.conj().T)/6)
    delta = 3.
    lift = np.vstack([np.sqrt(delta)*np.eye(n)]+[-x for x in ports])
    target = -sum(x.conj().T@x for x in ports)
    levels,modes = la.eigh(lift.conj().T@lift)
    iso = lift@(modes/np.sqrt(levels))@modes.conj().T
    ham = delta*np.eye(6*n)-lift@lift.conj().T
    err = la.norm(ham@iso-iso@target)
    np.testing.assert_allclose(la.eigvalsh(ham)[n:],delta,atol=1e-12)
    assert err < 1e-11 and la.norm(ports[0]@ports[1]-ports[1]@ports[0]) > .1
    print(f"Noncommuting local defect register, exact-band intertwining error {err:.2e}.")


if __name__ == "__main__":
    random_checks()
    conformal_vacuum_test()
    four_spin_defect_port()
    quantum_band()
