"""True occupied plaquette energy and its first variations on a conformal three-torus."""

from itertools import combinations
from math import pi, sqrt

import numpy as np

from tensor_weyl_ball_modular import PAULI


def fields(z, s, lapse_shift):
    shape = np.sin(z)+.17*np.cos(2*z)
    derivative = np.cos(z)-.34*np.sin(2*z)
    pulse = np.cos(z+.37)
    dpulse = -np.sin(z+.37)
    rate = 1+.25*np.sin(z)-.16*np.cos(2*z)+lapse_shift*pulse
    drate = .25*np.cos(z)+.32*np.sin(2*z)+lapse_shift*dpulse
    return s*shape,shape,derivative,rate,drate,pulse,dpulse


def continuum(s,lapse_shift):
    z = 2*pi*np.arange(1024)/1024
    u,shape,dshape,n,dn,pulse,dpulse = fields(z,s,lapse_shift)
    du = s*dshape
    integrand = 4*dn*du+2*n*du**2
    # Divide out transverse coordinate area and retain full longitudinal length.
    scale = -pi
    energy = scale*np.mean(np.exp(u)*integrand)
    metric = scale*np.mean(np.exp(u)*(shape*integrand+4*dn*dshape+4*n*du*dshape))
    lapse = scale*np.mean(np.exp(u)*(4*dpulse*du+2*pulse*du**2))
    return np.array([energy,metric,lapse])


def rotation(axis, angle):
    return np.cos(angle)[:,None,None]*np.eye(2)+1j*np.sin(angle)[:,None,None]*PAULI[axis]


def microscopic(size, s, lapse_shift, check_cell=False):
    a = 2*pi/size
    z = a*np.arange(size)
    u,_,_,n,_,_,_ = fields(z,s,lapse_shift)
    du = (np.roll(u,-1)-np.roll(u,1))/(2*a)
    # The spin connection Ω_i=[σ_i, σ·∇u]/4 has no z component.
    links = [rotation(1,-a*du/2),rotation(0,a*du/2),rotation(2,0*z)]
    gap = 1/a
    eta = a/gap
    base = sqrt(1+eta**2)
    scale = n*np.exp(u)/2  # common Nv L_ij, divided between two opposite plaquettes
    energy = 0.
    for i,j in combinations(range(3),2):
        bivector = (PAULI[i]@PAULI[j]-PAULI[j]@PAULI[i])/2
        for sign in (1,-1):
            # Construct the actual directed link product at base z. Only
            # moves along direction 2 change links in this test geometry.
            offset = 0
            holonomy = np.broadcast_to(np.eye(2),(size,2,2))
            for axis,direction in ((i,sign),(j,sign),(i,-sign),(j,-sign)):
                dz = int(axis==2)
                link_at = offset if direction>0 else offset-dz
                link = np.roll(links[axis],-link_at,axis=0)
                if direction<0:
                    link = link.conj().transpose(0,2,1)
                holonomy = holonomy@link
                offset += direction*dz
            rotated = holonomy@bivector.conj().T
            trace = np.trace(rotated,axis1=1,axis2=2).real
            root = np.sqrt(1+eta**2+eta*trace)
            if check_cell:
                index = size//8
                hop = np.eye(2)+eta*rotated[index]
                zero = np.zeros((2,2))
                block = np.block([[zero,hop],[hop.conj().T,zero]])
                eig = np.linalg.eigvalsh(block)
                np.testing.assert_allclose(eig,[-root[index]]*2+[root[index]]*2,atol=3e-15)
                # One true filled sea and four ordinary real oscillator vacua.
                expected = sum(eig[:2])+4*base/2
                np.testing.assert_allclose(expected,-2*eta*trace[index]/(root[index]+base),
                                           atol=3e-15)
                change = rotation(0,np.array([.32]))[0]
                gauge_trace = np.trace((change@holonomy[index]@change.conj().T)@
                                       (change@bivector@change.conj().T).conj().T)
                np.testing.assert_allclose(gauge_trace,trace[index],atol=2e-15)
            # Gauss-rationalized sum of physical energies; transverse site
            # density per unit coordinate area is 1/a².
            energy += np.sum(scale*(-2*gap*eta)*trace/(root+base))/a**2
    return energy


def rod_tests():
    from scipy.optimize import root
    from scipy.spatial.transform import Rotation
    eps = np.zeros((3,3,3))
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        eps[i,j,k],eps[i,k,j] = 1,-1
    rng = np.random.default_rng(617)
    for _ in range(12):
        k = rng.normal(size=(3,3))
        torsion = np.array([[np.cross(k[i],np.eye(3)[j])-np.cross(k[j],np.eye(3)[i])
                             for j in range(3)] for i in range(3)])
        t = np.einsum('kij,ija->ka',eps,torsion)/2
        np.testing.assert_allclose(t,np.trace(k)*np.eye(3)-k.T,atol=2e-14)
        direct = sum(np.cross(np.eye(3)[i],np.eye(3)[j])@np.cross(k[i],k[j])
                     for i,j in combinations(range(3),2))
        formula = np.trace(t)**2/4-np.trace(t@t)/2
        np.testing.assert_allclose(direct,formula,atol=2e-14)
    basis = np.eye(9).reshape(9,3,3)
    quadratic = np.array([[np.trace(u)*np.trace(v)/4-np.trace(u@v)/2 for v in basis] for u in basis])
    np.testing.assert_allclose(np.linalg.eigvalsh(quadratic),[-.5]*5+[.25]+[.5]*3,atol=2e-14)

    size = 36
    a = 2*pi/size
    eta = a*a
    base = sqrt(1+eta**2)
    z = a*np.arange(size)
    n = 1+.3*np.sin(z)+.1*np.sin(2*z)
    f = (np.roll(n,-1)-np.roll(n,1))/(2*a)
    def energy(amplitude, penalty):
        rod = rotation(1,-a*amplitude*f/2)
        # Positive and negative x,z circuits, all other directions trivial.
        prior = np.roll(rod,1,axis=0)
        after = np.roll(rod,-1,axis=0)
        adjoint = lambda u:u.conj().transpose(0,2,1)
        loops = (rod@adjoint(after),adjoint(rod)@prior)
        value = 0.
        for loop in loops:
            trace = np.trace(loop@(1j*PAULI[1]),axis1=1,axis2=2).real
            value -= np.sum(a*n*trace/(a*a*(np.sqrt(1+eta**2+eta*trace)+base)))
        # Only the transported unit z rod changes in the x,z closure.
        value += penalty*np.sum(a*n*4*np.sin(a*amplitude*f/2)**2/a**2)
        return value
    step = 1e-5
    predicted = -np.sum(a*f*f)/base
    for penalty in (0.,1.,100.):
        observed = (energy(step,penalty)-energy(-step,penalty))/(2*step)
        np.testing.assert_allclose(observed,predicted,atol=5e-12)
        print(f'Flat rods, varying lapse, penalty {penalty:g}: link derivative {observed:.9f}')

    # Infer all three links from the nine local closure equations,
    # starting only with the coframe samples (identity initial guess).
    z0, s = .77,.41
    u0,_,dshape,_,_,_,_ = fields(z0,s,0.)
    expected = np.array([[0.,s*dshape,0.],[-s*dshape,0.,0.],[0.,0.,0.]])
    previous = None
    for side in (64,128,256,512):
        a = 2*pi/side
        u1 = fields(z0+a,s,0.)[0]
        rod = np.exp(u0)*np.eye(3)
        neighbors = [rod,rod,np.exp(u1)*np.eye(3)]
        def closure(angles):
            r = Rotation.from_rotvec(angles.reshape(3,3)).as_matrix()
            return np.concatenate([r[i]@neighbors[i][j]-rod[j]-r[j]@neighbors[j][i]+rod[i]
                                   for i,j in combinations(range(3),2)])
        solution = root(closure,np.zeros(9),tol=1e-11)
        assert np.linalg.norm(closure(solution.x))<2e-13
        error = np.linalg.norm(solution.x.reshape(3,3)-a*expected)
        if previous is not None:
            assert error < .27*previous
        previous = error
        print(f'{side} sites: exact-closing link angle error {error:.8f}')


def main():
    s, shift, step = .41,.07,1e-5
    target = continuum(s,shift)
    print('Continuum energy, metric force derivative, lapse derivative',target)
    previous = None
    for side in (32,64,128,256):
        energy = microscopic(side,s,shift,check_cell=True)
        ds = (microscopic(side,s+step,shift)-microscopic(side,s-step,shift))/(2*step)
        dn = (microscopic(side,s,shift+step)-microscopic(side,s,shift-step))/(2*step)
        result = np.array([energy,ds,dn])
        err = abs(result-target)
        if previous is not None:
            assert np.max(err)<.29*previous
        previous = np.max(err)
        print(f'{side} sites per axis: {result}; absolute errors {err}')
        np.testing.assert_allclose(microscopic(side,0.,shift),0.,atol=5e-15)
    # Free links need not minimize at the Levi-Civita connection. Here
    # the flat coframe and lapse are held fixed throughout.
    coupling = .7
    for size in (32,128,512):
        a = 2*pi/size
        eta = a*a
        tx = rotation(0,np.array([a*coupling]))[0]
        ty = rotation(1,np.array([-a*coupling]))[0]
        for x,y in ((tx,ty),(tx.conj().T,ty.conj().T)):
            loop = x@y@x.conj().T@y.conj().T
            trace = np.trace(loop@(-1j*PAULI[2])).real
            np.testing.assert_allclose(trace,np.sin(2*a*coupling)**2,atol=3e-15)
        density = -2*trace/(a*a*(np.sqrt(1+eta**2+eta*trace)+np.sqrt(1+eta**2)))
        assert density < 0
    np.testing.assert_allclose(density,-4*coupling**2,rtol=.0002)
    print(f'Flat metric with independent spin links: energy density {density:.8f}, '
          f'continuum target {-4*coupling**2:.8f}')


if __name__=='__main__':
    main()
    rod_tests()
