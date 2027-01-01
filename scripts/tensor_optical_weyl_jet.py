"""Can the optical records at a vertex belong to one Weyl tensor and one vacuum jet?"""
from math import comb
from itertools import product

import numpy as np
import sympy as sy


def spin_cell():
    components = np.array([.39+.11j, -.23+.05j, .17-.24j, -.08+.31j, .26+.12j])
    # Original four spins. The fully symmetric sector is their unique spin-two.
    spin = np.array([components[sum(bits)]/np.sqrt(comb(4,sum(bits)))
                     for bits in product(range(2), repeat=4)])
    for z in (.4+.8j, -.73+.2j, 0., 1., 2.1j):
        half = np.array([1,z.conjugate()])/np.sqrt(1+abs(z)**2)
        ray = np.kron(np.kron(half,half), np.kron(half,half))
        signal = np.vdot(ray, spin)*(1+abs(z)**2)**2
        np.testing.assert_allclose(signal, sum(np.sqrt(comb(4,m))*c*z**m
                                              for m,c in enumerate(components)), atol=1e-13)

    # Independent real Lorentzian Weyl tensor from arbitrary STF electric
    # and magnetic matrices. Fix the screen orientation with n=i m cross m*.
    e = np.array([[.5,-.12,.23],[-.12,-.15,.08],[.23,.08,-.35]])
    b = np.array([[-.04,.31,.09],[.31,.12,-.18],[.09,-.18,-.08]])
    eps = np.array([np.cross(unit,np.eye(3)) for unit in np.eye(3)])
    weyl = np.zeros((4,4,4,4))
    weyl[0,1:,0,1:] = e
    weyl[0,1:,1:,1:] = np.einsum('jkl,li->ijk',eps,b)
    weyl[1:,1:,0,1:] = weyl[0,1:,1:,1:].transpose(1,2,0)
    weyl[1:,1:,1:,1:] = -np.einsum('ijm,kln,mn->ijkl',eps,eps,e)
    weyl[1:,0,:,:] = -weyl[0,1:,:,:]
    weyl[:,:,1:,0] = -weyl[:,:,0,1:]
    np.testing.assert_allclose(np.einsum('ac,abcd->bd',np.diag([-1.,1,1,1]),weyl),0,atol=1e-15)
    for z in (.13-.82j,.45+.5j,-.67,1.3j):
        m = np.array([1-z*z,1j*(1+z*z),-2*z])/(np.sqrt(2)*(1+abs(z)**2))
        n = np.real(1j*np.cross(m,m.conjugate()))
        k, tangent = np.r_[1,n], np.r_[0,m]
        tide = np.einsum('abcd,a,b,c,d->',weyl,k,tangent,k,tangent)
        np.testing.assert_allclose(tide, 2*m@(e-1j*b)@m, atol=2e-14)
    z = sy.symbols('z')
    m = sy.Matrix([1-z*z,sy.I*(1+z*z),-2*z])
    basis = [sy.diag(1,-1,0),sy.diag(1,0,-1)]
    for i,j in ((0,1),(0,2),(1,2)):
        a = sy.zeros(3)
        a[i,j] = a[j,i] = 1
        basis.append(a)
    polys = [sy.Poly((m.T@a@m)[0],z) for a in basis]
    assert sy.Matrix([[p.nth(i) for p in polys] for i in range(5)]).rank()==5
    # An incompatible change in the sixth rescaled complex shear record.
    diffs = sy.Matrix([(-1)**(5-i)*comb(5,i) for i in range(6)])
    rays = sy.Matrix([[i**j for j in range(5)] for i in range(6)])
    assert diffs.T*rays == sy.zeros(1,5)
    assert diffs[-1]==1
    print('four-spin coherent readings and direct 4D Weyl tides give the same quartic space, rank five')


def bianchi_jet():
    # X[a,b,m] is ∇_{aa'} Ψ_{BCDE}, where m counts 1s among the four
    # symmetric unprimed indices and b is the primed index. The radial
    # polynomial is in z (degree five) and z* (degree one).
    cols = list(product(range(2),range(2),range(5)))
    polynomial = sy.Matrix([[comb(4,m) if (m+a,b)==(power,prime) else 0
                             for a,b,m in cols] for prime in range(2) for power in range(6)])
    divergence = sy.Matrix([[int((a,b,m)==(0,prime,j+1))-int((a,b,m)==(1,prime,j))
                             for a,b,m in cols] for prime in range(2) for j in range(4)])
    assert polynomial.rank() == 12
    assert polynomial.col_join(divergence).rank() == 20
    invisible = polynomial.nullspace()
    assert len(invisible)==8 and (divergence*sy.Matrix.hstack(*invisible)).rank()==8
    augmented = polynomial
    selected = []
    for frame, (t0,t1) in enumerate(((1,1),(2,sy.Rational(1,2)))):
        for z in range(5):
            row = sy.Matrix([[comb(4,m)*z**m*([t0,t1][a] if a==b else 0)
                              for a,b,m in cols]])
            candidate = augmented.col_join(row)
            if candidate.rank() > augmented.rows:
                augmented = candidate
                selected.append((frame,z))
    assert augmented.rank() == 20 and len(selected)==8
    print(f'radial data rank 12/20, unseen divergence rank 8; completing timelike comparisons {selected}')


def microscopic_bianchi():
    """Apply the four Pauli derivatives to arbitrary unconstrained oscillator data."""
    cells = 5
    rng = np.random.default_rng(116)
    o = np.eye(2)
    pauli = [np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    bits = list(product(range(2),repeat=4))
    def symmetric_data():
        coeff = rng.normal(size=(cells,cells,cells,5))+1j*rng.normal(size=(cells,cells,cells,5))
        return np.stack([coeff[...,sum(b)] for b in bits],axis=-1)
    def diff(v,axis):
        return (np.roll(v,-1,axis)-np.roll(v,1,axis))/2
    def wave(v):
        return sum(diff(diff(v,d),d) for d in range(3))
    def slot(matrix,j):
        square = np.array([[1]])
        for i in range(4):
            square = np.kron(square,matrix if i==j else o)
        return square
    sigmas = [[slot(a,j) for a in pauli] for j in range(4)]
    def spatial(v,j):
        return sum(diff(v,i)@s.T for i,s in enumerate(sigmas[j]))

    jets = [symmetric_data(),symmetric_data()]
    for _ in range(4):
        jets.append(wave(jets[-2]))
    for j in range(4):
        jets = [dv-spatial(v,j) for v,dv in zip(jets,jets[1:])]
    result,velocity = jets
    assert np.linalg.norm(result)>1
    for j in range(4):
        np.testing.assert_allclose(velocity+spatial(result,j),0,atol=7e-14)
    for bit in bits:
        i, j = bits.index(bit), bits.index(tuple(sorted(bit)))
        np.testing.assert_allclose(result[...,i],result[...,j],atol=5e-14)

    # The full rank-one symbol and the derivative order needed to obtain it.
    k = np.array([2.,3.,6.])/7
    spin = sum(component*s for component,s in zip(k,pauli))
    one = o+spin
    field = np.kron(np.kron(one,one),np.kron(one,one))
    assert np.linalg.matrix_rank(field)==1
    m = np.arange(-2,3)
    annihilator = np.array([1,-4,6,-4,1])
    for power in range(4):
        assert annihilator@(m**power)==0
    assert annihilator@np.array([0,0,0,0,1])==1
    def residue(scale):
        return np.linalg.norm(scale**4*field,2)**2/(2*scale)
    np.testing.assert_allclose(residue(.5)/residue(1.),2.**-7)
    print('four lattice Pauli operations give exact flat vacuum Bianchi on all slots; '
          'unconstrained-oscillator curvature residue scales as momentum to the seventh power')


if __name__ == '__main__':
    spin_cell()
    bianchi_jet()
    microscopic_bianchi()
