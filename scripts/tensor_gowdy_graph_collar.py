"""Outgoing analytic-time collar for a tilted graph of the real massive Gowdy field."""

import numpy as np
from scipy.special import hankel2


def graph(z):
    return 1.12+.18*np.cos(z)+.10*np.sin(2*z), -.18*np.sin(z)+.20*np.cos(2*z)


def collar(y, z):
    f, slope = graph(z)
    real_time = np.hypot(f, y)
    d, b = y/real_time, f*slope/real_time
    w = real_time-1j*y
    jac = 1+1j*d
    return w, d, b, w*(1-b*b)/jac, -1j*b*w, w*jac


def mode(n, m, y, z):
    w, d, b, yy, yz, zz = collar(y, z)
    q = np.hypot(n, m)
    scale = np.sqrt(np.pi)*np.exp(1j*n*z)/2
    value = scale*hankel2(0,q*w)
    dt = -q*scale*hankel2(1,q*w)
    dy, dz = (d-1j)*dt, 1j*n*value+b*dt
    return value, dt, dy, dz, yy*dy+yz*dz, yz*dy+zz*dz


def checks():
    m = .7
    nodes, weights = np.polynomial.legendre.leggauss(130)
    depth = 28
    y = (depth*(1+nodes)/2)[:,None]
    z = (2*np.pi*np.arange(96)/96)[None,:]
    f, slope = graph(z)
    _, _, _, yy, yz, zz = collar(y,z)
    det = yy.real*zz.real-yz.real**2
    assert np.max(abs(det-f*f*(1-slope**2))) < 1e-12 and yy.real.min()>0
    modes = list(range(-3,4))
    values = [mode(n,m,y,z) for n in modes]
    gram = np.zeros((len(modes),len(modes)), complex)
    for i, (u, _, uy, uz, *_) in enumerate(values):
        for j, (v, _, vy, vz, *_) in enumerate(values):
            form = (uy.conj()*yy.real*vy + uz.conj()*zz.real*vz
                    + (uy.conj()*vz + uz.conj()*vy)*yz.real + m*m*zz.real*u.conj()*v)
            gram[i,j] = depth*np.sum(weights*form.mean(axis=1))
    assert np.max(abs(gram-np.eye(len(modes)))) < 2e-10
    print(f"All seven graph modes including n=0: bulk KG Gram error {np.max(abs(gram-np.eye(7))):.3g}.")
    for n in modes:
        u, ut, _, _, conormal, _ = mode(n,m,0,z)
        np.testing.assert_allclose(conormal,-1j*f*(ut+1j*n*slope*u),atol=3e-14)
    dy = dz = 1e-5
    for n in (-2,0,3):
        yp, zp = .87, .44
        residual = ((mode(n,m,yp+dy,zp)[4]-mode(n,m,yp-dy,zp)[4])/(2*dy)
                    +(mode(n,m,yp,zp+dz)[5]-mode(n,m,yp,zp-dz)[5])/(2*dz)
                    -m*m*collar(yp,zp)[5]*mode(n,m,yp,zp)[0])
        assert abs(residual) < 4e-9


def causal_zero_mode():
    t1, t2 = .8,1.14
    n = np.arange(0,500)
    z1, z2 = .25,1.84
    for m in (.7, .007, .00007):
        q = np.hypot(n,m)
        overlap = np.pi/4*hankel2(0,q*t1)*hankel2(0,q*t2).conj()
        terms = 2*overlap.imag*np.cos(n*(z1-z2))*np.exp(-(n/60)**2)
        full = terms[0]+2*sum(terms[1:])
        assert abs(full)<1e-11
        print(f"Spacelike commutator/i, mass {m:g}: full {full:.3g}, without n=0 {-terms[0]:.8f}.")
    np.testing.assert_allclose(terms[0], np.log(t2/t1), atol=2e-8)


if __name__ == "__main__":
    checks()
    causal_zero_mode()
