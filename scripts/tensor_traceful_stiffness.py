"""Traceful exchange from a positive STF canonical pair and fast scalar constraints."""

import numpy as np
from scipy.linalg import eigh


def stf_basis():
    diagonal = [np.diag([1.,-1.,0.])/np.sqrt(2), np.diag([1.,1.,-2.])/np.sqrt(6)]
    for i,j in ((0,1),(0,2),(1,2)):
        tensor = np.zeros((3,3))
        tensor[i,j] = tensor[j,i] = 1/np.sqrt(2)
        diagonal.append(tensor)
    return np.array(diagonal)


BASIS = stf_basis()
METRIC = np.diag([-1.,1.,1.,1.])


def einstein(a, b, q, omega):
    inner = np.sum((METRIC @ a.conj() @ METRIC)*b)
    return -(inner-np.trace(METRIC@a).conj()*np.trace(METRIC@b)/2)/(q@q-omega**2)


def split(a,b,q,omega):
    norm = q@q
    long = np.outer(q,q)/norm
    per = np.eye(3)-long
    def tt(t):
        spatial = per @ t[1:,1:] @ per
        return spatial-per*np.trace(spatial)/2
    sa,sb = np.trace(a[1:,1:]),np.trace(b[1:,1:])
    ea,eb = a[0,0],b[0,0]
    tensor = -np.vdot(tt(a),tt(b))/(norm-omega**2)
    repulsion = np.vdot(a[0,1:],(2*per+1.5*long) @ b[0,1:])/norm
    scalars = (sa.conj()*sb - (ea+sa).conj()*(eb+sb))/(2*norm)
    return tensor + repulsion + scalars


def regulated(a,b,q,omega,stiffness):
    div = 1j*np.einsum("kij,j->ik", BASIS, q)
    d2 = q@q
    np.testing.assert_allclose(div@div.conj().T, d2*np.eye(3)/2+np.outer(q,q)/6, atol=1e-13)
    gradient = div.conj().T @ div
    ke = np.eye(5) + stiffness*gradient
    kq = d2*np.eye(5) + stiffness*gradient
    cross = -1j*omega*np.eye(5)
    dynamic = np.block([[kq,cross],[cross.conj().T,ke]])
    def port(tensor):
        coordinate = np.einsum("kij,ij->k", BASIS, tensor[1:,1:])
        momentum = -stiffness*div.conj().T @ tensor[0,1:]
        return np.r_[coordinate,momentum]

    tensor = stiffness*np.vdot(a[0,1:], b[0,1:])-np.vdot(port(a),np.linalg.solve(dynamic,port(b)))
    ta,tb = np.trace(a[1:,1:]),np.trace(b[1:,1:])
    numerator = 1-omega**2/stiffness
    pressure = .5*numerator*ta.conj()*tb/(d2+numerator/stiffness)
    attraction = -.5*(a[0,0]+ta).conj()*(b[0,0]+tb)/(d2-omega**2/stiffness)
    return tensor + pressure + attraction


def massive_scalar(k, transfer, h, mass):
    def energy(p):
        return np.sqrt(mass**2+sum((2*np.sin(p*h/2)/h)**2))
    e,ep = energy(k),energy(k+transfer)
    mean = np.r_[(e+ep)/2, np.sin((k+transfer/2)*h)/h]
    return ep-e, np.outer(mean,mean)/np.sqrt(e*ep)


def main():
    rng = np.random.default_rng(61)
    largest = 0
    for _ in range(60):
        q = rng.normal(size=3)
        omega = (.56 if _%2 else 1.3)*np.linalg.norm(q)
        def random_source():
            t = np.empty((4,4),complex)
            spatial = rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))
            t[1:,1:] = (spatial+spatial.T)/2
            t[0,1:] = t[1:,0] = t[1:,1:]@q/omega
            t[0,0] = q@t[0,1:]/omega
            return t
        a,b = random_source(),random_source()
        largest = max(largest,abs(split(a,b,q,omega)-einstein(a,b,q,omega)))
    assert largest < 2e-10
    h, mass = .43, .71
    transfer = np.array([.72,0.,0.])
    q = 2*np.sin(transfer*h/2)/h
    omega,a = massive_scalar(np.array([.42,.37,.19]),transfer,h,mass)
    omega_b,b = massive_scalar(np.array([.42,-.37,-.19]),transfer,h,mass)
    assert np.isclose(omega,omega_b) and abs(np.trace(METRIC@a)) > .2
    np.testing.assert_allclose(np.r_[-omega,q] @ a, 0, atol=1.e-13)
    exact = einstein(a,b,q,omega)
    readings = np.array([regulated(a,b,q,omega,s).real for s in (30,100,300,1000,3000,10000)])
    errors = abs(readings-exact)
    assert np.all(errors[1:] < .4*errors[:-1]) and errors[-1] < .001
    # Isotropic softening keeps two tensor frequencies exactly at q, for every stiffness.
    div = 1j*np.einsum("kij,j->ik",BASIS,q)
    eigs = eigh(div.conj().T@div,eigvals_only=True)
    np.testing.assert_allclose(eigs/(q@q),[0,0,.5,.5,2/3],atol=1.e-13)
    print(f"Complex traceful Ward decomposition max error {largest:.3g}; "
          f"STF divergence eigenvalues {np.round(eigs/(q@q),6)}")
    print(f"Massive KG transition: omega={omega:.7f}, trace={np.trace(METRIC@a):.7f}; "
          f"exchange {np.round(readings,7)} -> Einstein {exact:.7f}")
    # q points along x. Isotropic pressure on its transverse screen is
    # conserved and is an especially sharp probe of unwanted helicity zero.
    pressure = np.diag([0.,0.,1.,1.])
    dust = np.diag([1.,0.,0.,0.])
    assert einstein(pressure,pressure,q,0.) == 0
    massive_limit = -(2-4/3)/(q@q)
    pressure_series = [regulated(pressure,pressure,q,0.,s).real for s in (30,300,3000,30000)]
    dust_result = regulated(dust,dust,q,0.,30).real
    assert abs(pressure_series[-1]) < .001 and np.isclose(dust_result,-.5/(q@q))
    print(f"Static screen pressure: {np.round(pressure_series,7)} -> 0, "
          f"massive-polarization limit {massive_limit:.7f}; dust {dust_result:.7f}")
    isolating = np.diag([1.,0.,-.5,-.5])
    ratios = []
    stiffness = 64
    for magnitude in (.5,.125,.03125):
        wave = np.array([magnitude,0.,0.])
        value = regulated(isolating,isolating,wave,0.,stiffness).real
        ratio = value/einstein(isolating,isolating,wave,0.)
        x = stiffness*magnitude**2
        np.testing.assert_allclose(ratio,x/(1+x)-1/(3+2*stiffness))
        ratios.append(ratio)
    print(f"Repulsive trace ratio at fixed stiffness, shrinking q: {np.round(ratios,7)}")


if __name__ == "__main__":
    main()
