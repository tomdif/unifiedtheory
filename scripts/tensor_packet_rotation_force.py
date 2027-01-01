"""Select the spatial spin connection from the forces of three signed packet ports."""

from itertools import permutations

import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc

from tensor_lorentz_packet_transport import PAULI, port_energy

EPS = np.zeros((3,3,3))
for i,j,k in permutations(range(3)):
    EPS[i,j,k] = 1 if (j-i)%3 == 1 else -1
AXES = [(0,1,2),(1,2,0),(2,0,1)]
E0 = np.array([[1.12,.19,-.09],[.19,.92,.12],[-.09,.12,1.04]])
MASS = np.einsum('ijk,abc,kc->iajb',EPS,EPS,E0).reshape(9,9)
EIG,DIR = np.linalg.eigh(MASS)
GAIN = 1.2
NOISE = (DIR/np.sqrt(2*GAIN*np.abs(EIG))) @ DIR.T


def geometry(x,variation=None):
    phase = x[...,0]+x[...,2]
    s = .23*np.cos(x[...,0])-.13*np.sin(x[...,1])+.16*np.cos(phase)
    angle = .27*np.sin(x[...,0]+x[...,1])
    rot = np.broadcast_to(np.eye(3),(*x.shape[:-1],3,3)).copy()
    c,t = np.cos(angle),np.sin(angle)
    rot[...,0,0],rot[...,0,1],rot[...,1,0],rot[...,1,1] = c,-t,t,c
    if variation is not None:
        s = s+variation(x)
    f = np.exp(s)
    return f,rot,f[...,None,None]*(E0@rot)


def pin_at(x,a,g,variation=None):
    f,O,e = geometry(x,variation)
    diffs = np.stack([(e-geometry(x-a*u,variation)[2])/a for u in np.eye(3)],axis=-3)
    J = np.einsum('ijk,...jkb->...ib',EPS,diffs)
    shape = J.shape
    J0 = (J@O.swapaxes(-1,-2)).reshape(*shape[:-2],9)
    r = -(J0@np.linalg.inv(MASS)).reshape(shape)@O/f[...,None,None]
    fluctuation = (g@NOISE).reshape(shape)@O/np.sqrt(f)[...,None,None]
    return r,fluctuation,e


def quat(r,a):
    z = .5*a*np.linalg.norm(r,axis=-1)
    return np.concatenate([np.cos(z)[...,None],.5*a*np.sinc(z/np.pi)[...,None]*r],axis=-1)


def mul(l,r):
    t,x = l[...,:1],l[...,1:]
    u,y = r[...,:1],r[...,1:]
    return np.concatenate((t*u-np.sum(x*y,axis=-1,keepdims=True),t*y+u*x+np.cross(x,y)),axis=-1)


def adj(q):
    return q*np.array([1,-1,-1,-1])


def density(W,e,N,a):
    # Exact tagged Gaussian pin energy for a compact rotation; the desired
    # spatial-curvature sign is the negative of its lower level.
    w = a*a
    inc = np.expm1(-(1-W[...,0])*(N*N+np.sum(e*e,axis=-1))
                   -2j*N*np.sum(W[...,1:]*e,axis=-1))
    diag = a*inc.imag
    off2 = np.maximum(0.,-2*inc.real-w*abs(inc)**2)/4
    gap = a**-4-diag
    return (-diag+2*off2/(gap+np.sqrt(gap*gap+4*off2)))/a**3


def read(e,N,a,links):
    total = 0.
    for i,j,k in AXES:
        W = mul(mul(links[0][...,i,:],links[1+i][...,j,:]),
                mul(adj(links[1+j][...,i,:]),adj(links[0][...,j,:])))
        total += density(W,e[...,k,:],N,a)
    return total


def ricci_target(x):
    f,_,_ = geometry(x)
    xi,y,z = x.T
    c,s = np.cos(xi+z),np.sin(xi+z)
    grad = np.array([-.23*np.sin(xi)-.16*s,-.13*np.cos(y),-.16*s]).T
    qi = np.linalg.inv(E0@E0.T)
    lap = (-.23*np.cos(xi)*qi[0,0]+.13*np.sin(y)*qi[1,1]
           -.16*c*(qi[0,0]+2*qi[0,2]+qi[2,2]))
    return np.linalg.det(E0)*f*(2*lap+np.einsum('...i,ij,...j->...',grad,qi,grad))


def estimate(cells,points):
    a = 2*np.pi/cells
    # Periodic sites in two different smooth rod frames. All plaquettes in
    # each sample share links from a single product of local oscillator vacua.
    x = a*np.floor(points[:,:3]*cells)
    normals = ndtri(points[:,3:]).reshape(len(x),4,9)
    pins = [pin_at(x+v*a,a,normals[:,i]) for i,v in enumerate([np.zeros(3),*np.eye(3)])]
    e = pins[0][2]
    N = 1+.19*np.cos(x[:,0])-.13*np.sin(x[:,1]+x[:,2])
    means = read(e,N,a,[quat(r,a) for r,_,_ in pins])
    antithetic = sum(read(e,N,a,[quat(r+t*d,a) for r,d,_ in pins]) for t in (-1,1))/2
    return np.array([np.mean(means-N*ricci_target(x)),
                     np.mean(antithetic-means-N/(8*GAIN)),np.mean(N*ricci_target(x))])



def check_quantum_pin():
    # Direct oscillator spectra, including the two fermion sectors of each
    # eigenmode. Compress quadratic operators after forming the exact squares.
    size = 42
    lower = np.diag(np.sqrt(np.arange(1,size+1)),1)
    x = (lower+lower.T)/np.sqrt(2)
    p = (lower-lower.T)/(1j*np.sqrt(2))
    source = np.array([.2,-.5,.11,-.23,.32,.17,.28,-.15,.35])
    rotated = DIR.T@source
    energy,gaps,means,variances = [],[],[],[]
    for eigen,j in zip(EIG,rotated):
        force = eigen*x+j*np.eye(size+1)
        boson = ((p@p+GAIN**2*force@force)/2)[:size,:size]
        energies,vecs = np.linalg.eigh(boson)
        fermions = np.array([-.5,.5])*GAIN*eigen
        levels = np.sort((energies[:,None]+fermions).ravel())
        phi = vecs[:,0]
        mean = np.vdot(phi,x[:size,:size]@phi).real
        variance = np.vdot(phi,(x@x)[:size,:size]@phi).real-mean**2
        energy.append(levels[0])
        gaps.append(levels[1]-levels[0])
        means.append(mean)
        variances.append(variance)
    np.testing.assert_allclose(energy,0,atol=2e-10)
    np.testing.assert_allclose(min(gaps),GAIN*min(abs(EIG)),rtol=1e-9)
    np.testing.assert_allclose(DIR@means,-np.linalg.solve(MASS,source),atol=1e-9)
    np.testing.assert_allclose(variances,1/(2*GAIN*abs(EIG)),atol=1e-9)
    print('Nine-rotation quantum pin: total lowest energy, first gap, mean force norm',
          sum(energy),min(gaps),np.linalg.norm(MASS@(DIR@means)+source))


def check_volume_dynamics():
    """Read the conformal kinetic response from the oscillator energy levels."""
    flat = np.einsum('ijk,abk->iajb', EPS, EPS).reshape(9, 9)
    eigenvalues, modes = np.linalg.eigh(flat)
    size = 42
    lower = np.diag(np.sqrt(np.arange(1, size+1)), 1)
    position = (lower + lower.T) / np.sqrt(2)
    momentum = (lower - lower.T) / (1j*np.sqrt(2))
    squared_position = (position @ position)[:size, :size]
    squared_momentum = (momentum @ momentum)[:size, :size]
    for speed, gradient in ((1., np.zeros(3)), (.16, np.array([.37, -.15, .24]))):
        source = np.einsum('ija,j->ia', EPS, gradient).ravel()
        fidelity, inertia = 0., 0.
        for d, j in zip(eigenvalues, modes.T @ source):
            filled = int(d < 0)
            energy = (squared_momentum + (GAIN*d)**2 * squared_position)/2
            energy += GAIN*d*(filled - .5) * np.eye(size)
            levels, states = np.linalg.eigh(energy)
            force = GAIN**2 * (d*d*speed*squared_position
                               + d*j*position[:size, :size])
            force += GAIN*d*speed*(filled - .5) * np.eye(size)
            gaps = levels[1:] - levels[0]
            derivative = (states[:, 1:].conj().T @ force @ states[:, 0])/gaps
            weights = abs(derivative)**2
            fidelity += weights.sum()
            inertia += np.sum(weights/gaps)
        gradient_norm = gradient @ gradient
        np.testing.assert_allclose(fidelity, 9*speed**2/8 + GAIN*gradient_norm,
                                   atol=1e-10)
        np.testing.assert_allclose(inertia, 17*speed**2/(32*GAIN) + gradient_norm,
                                   atol=1e-10)
        print('Conformal vacuum fidelity coefficient and induced kinetic coefficient',
              fidelity, inertia, flush=True)


def check_ports():
    r = np.array([.4,-.22,.31])
    e = np.array([.3,.17,.91])
    a,N = .3,1.17
    q = quat(r,a)
    W = q[0]*np.eye(2)-1j*np.einsum('i,ijk->jk',q[1:],PAULI)
    exact = -port_energy(np.array([N,0,0,0]),np.r_[0,e],W,a)/a**3
    np.testing.assert_allclose(density(q,e,N,a),exact,atol=5e-14)
    np.testing.assert_allclose(np.linalg.det(MASS),-2*np.linalg.det(E0)**3)
    assert np.sum(EIG<0)==5 and np.sum(EIG>0)==4
    # One independent test of both coefficients by differentiating the
    # whole periodic array of true lowest levels at zero link angles.
    n = 7
    a = 2*np.pi/n
    x = np.stack(np.meshgrid(*(np.arange(n)*a,)*3,indexing='ij'),axis=-1)
    e = geometry(x)[2]
    r = np.random.default_rng(42).normal(size=(*x.shape[:-1],3,3))
    def total(t,flat):
        g = quat(t*r,a)
        if flat:
            return read(e,1.,a,[g,g,g,g]).mean()
        return read(e,1.,a,[g,*(np.roll(g,-1,axis=i) for i in range(3))]).mean()
    diffs = np.stack([(e-np.roll(e,1,axis=i))/a for i in range(3)],axis=-3)
    J = np.einsum('ijk,...jkb->...ib',EPS,diffs)
    step = 1.e-4
    np.testing.assert_allclose((total(step,False)-total(-step,False))/(2*step),
                               np.sum(J*r,axis=(-1,-2)).mean(),atol=5e-8)
    local_quad = sum(np.sum(e[...,k,:]*np.cross(r[...,i,:],r[...,j,:]),axis=-1) for i,j,k in AXES)
    np.testing.assert_allclose((total(step,True)+total(-step,True))/(2*step**2),
                               local_quad.mean(),atol=5e-8)


def check():
    check_ports()
    check_quantum_pin()
    check_volume_dynamics()
    # Replicated scrambled Sobol rules give an independent integration spread.
    seeds = (21,56,73,130)
    for cells in [16,64,256]:
        replicas = []
        for seed in seeds:
            points = qmc.Sobol(39,scramble=True,seed=seed).random_base2(15)
            replicas.append(estimate(cells,points))
        value = np.mean(replicas,axis=0)
        err = np.std(replicas,axis=0,ddof=1)/np.sqrt(len(seeds))
        print('cells',cells,'mean-link curvature error, excess above predicted vacuum bias, Ricci target',
              value,'quadrature SE',err,flush=True)
    assert abs(value[0])<.003 and abs(value[1])<.003+4*err[1]



def check_lattice_fluctuations():
    """Sample complete periodic vacua so overlapping plaquettes share links."""
    generator = np.random.default_rng(81273)
    scaled_deviations = []
    for n in (8, 16, 32):
        a = 1 / n
        x = np.arange(n)[:, None, None] / n
        lapse = 1 + .19 * np.cos(2 * np.pi * x)
        readings = []
        for _ in range(24):
            noise = generator.normal(size=(2, n, n, n, 9)) @ NOISE
            links = quat(noise.reshape(2, n, n, n, 3, 3), a)
            neighbors = [np.roll(links, -1, axis=i) for i in (1, 2, 3)]
            density_sample = read(E0, lapse, a, [links, *neighbors])
            readings.extend(density_sample.mean(axis=(1, 2, 3)))
        deviation = np.std(readings, ddof=1)
        scaled_deviations.append(n**1.5 * deviation)
        print('Whole lattice', n, 'mean, standard deviation, n^(3/2) times SD',
              np.mean(readings), deviation, scaled_deviations[-1], flush=True)
    np.testing.assert_allclose(np.mean(readings), 1/(8*GAIN),
                               atol=6*deviation/np.sqrt(len(readings)) + 2*a*a)
    assert max(scaled_deviations) < 2 * min(scaled_deviations)


def lapse_pair(x):
    X,Y,Z = x.T
    return np.array([1+.30*np.cos(X+Z),.9+.26*np.sin(X)-.18*np.cos(Y)])


def clock_test(cells,points):
    a = 2*np.pi/cells
    x = a*np.floor(points[:,:3]*cells)
    normals = ndtri(points[:,3:]).reshape(len(x),4,9)
    lapses = lapse_pair(x)
    def measured(which,step):
        def perturb(y):
            N,M = lapse_pair(y)
            return -step*(M if which==0 else N)*(M-N)
        pins = [pin_at(x+a*v,a,normals[:,i],perturb)
                for i,v in enumerate([np.zeros(3),*np.eye(3)])]
        return sum(read(pins[0][2],lapses[which],a,
                        [quat(r+t*g,a) for r,g,_ in pins]) for t in (-1,1))/2
    d = .0005
    response = ((measured(0,d)-measured(0,-d))-(measured(1,d)-measured(1,-d)))/(2*d)
    X,Y,Z = x.T
    N,M = lapses
    gradN = -.30*np.sin(X+Z)[:,None]*np.array([1,0,1])
    gradM = np.column_stack([.26*np.cos(X),.18*np.sin(Y),np.zeros_like(X)])
    f = geometry(x)[0]
    xi = ((N[:,None]*gradM-M[:,None]*gradN)@np.linalg.inv(E0@E0.T))/f[:,None]**2
    shift = -2*np.linalg.det(E0)*f**3*np.sum(xi*(gradM-gradN),axis=1)
    return np.mean(response),np.mean(shift)


def check_clock():
    for cells in (32,128,512):
        replicas = []
        for seed in (92,147,310,461):
            samples = qmc.Sobol(39,scramble=True,seed=seed).random_base2(14)
            replicas.append(clock_test(cells,samples))
        replicas = np.array(replicas)
        value,target = replicas.mean(axis=0)
        se = np.std(replicas[:,0]-replicas[:,1],ddof=1)/np.sqrt(len(replicas))
        print('Two-lapse trace response, cells',cells,'signed port',value,
              'spatial displacement',target,'paired integration SE',se,flush=True)
    assert abs(value-target)<.004+4*se


if __name__ == '__main__':
    check()
    check_lattice_fluctuations()
    check_clock()
