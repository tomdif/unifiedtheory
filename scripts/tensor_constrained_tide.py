"""Helicity-resolved native tensor pole, freely shearing beams, and a crossing tide."""
from itertools import product

import numpy as np
import scipy.linalg as la
import sympy as sy

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


def helical_pole():
    evaluate = symbol_functions(stencil_symbols()[0])
    components = [(0,0),(1,1),(2,2),(0,1),(1,2),(2,0)]
    modes = [(1,0,0),(1,2,0),(1,-2,3)]
    for m in modes:
        residues = []
        for n in (16,32,64,128,256):
            k = 2*np.pi*np.array(m)/n
            chord = 2*np.sin(k/2)
            size = la.norm(chord)
            omega = np.hypot(size,n**-2.)
            _,_,constraint,_ = evaluate(k)
            # Normalizing the symbol rows removes the k vs. k^2 conditioning
            # difference without changing their null space.
            kernel = la.null_space(constraint / la.norm(constraint, axis=1)[:,None])
            polar = np.exp([.5j*(k[i]+k[j]) for i,j in components])
            cartesian = kernel*polar.conj()[:,None]
            tensors = np.zeros((2,3,3),dtype=complex)
            for l,(i,j) in enumerate(components):
                tensors[:,i,j] = tensors[:,j,i] = cartesian[l]/(1 if i==j else np.sqrt(2))
            np.testing.assert_allclose(tensors@chord,0,atol=6e-15)
            np.testing.assert_allclose(np.trace(tensors,axis1=1,axis2=2),0,atol=20*np.finfo(float).eps/size**2)
            cross = np.cross(chord,np.eye(3)).T
            curls = .5j*(cross@tensors-tensors@cross)
            c = np.einsum('aij,bij->ab',tensors.conj(),curls)
            np.testing.assert_allclose(la.eigvalsh(c),[-size,size],atol=3e-15)
            multipliers = ((omega**2+size**2)*np.eye(2)+2*omega*c)/4
            weak, strong = la.eigvalsh(multipliers)
            np.testing.assert_allclose(weak,(n**-4/(omega+size))**2/4,atol=6e-15)
            mass_factor = (n**-2/(omega+size))**8
            residues.append(n**3*strong**2/(2*omega))
            assert abs((weak/strong)**2-mass_factor) < 2e-15
        target = (2*np.pi*la.norm(m))**3/2
        assert abs(residues[-1]/target-1)<.002
        print(f'oblique pole m={m}: scaled bright weight {residues[-1]:.7f}, continuum {target:.7f}')


def rods_and_crossing():
    # Beam centroid matrices are exact Heisenberg first moments for free
    # particles. Pick two independent pencils through the same event.
    s,b = sy.symbols('s b',real=True)
    d = sy.diag(1+b*s,1-b*s)
    r = sy.sqrt(d.det())
    shape = d.T*d/r**2
    speed0 = sy.trace((shape.inv()*shape.diff(s))**2).subs(s,0)/2
    assert sy.simplify(speed0-4*b**2)==0
    assert sy.simplify(r.diff(s,2).subs(s,0)+speed0/4)==0
    # Local Riemann observable for an oblique null beam in two crossing waves.
    # At the intersection F=G=0, F'=G'=1, both F'' and G'' vanish.
    # The 2-jet of the symmetry-reduced solution in the characteristic
    # coordinates is sufficient. Pure amplitude squares can be dropped.
    t,z,e,dlt = sy.symbols('t z e d')
    p = e*(t-z)+dlt*(t+z)
    twice_w = -e*dlt*(t-z)*(t+z)/2
    metric = sy.diag(-(1+twice_w),1+p+p**2/2,1-p+p**2/2,1+twice_w)
    at = {t:0,z:0}
    g = metric.subs(at)
    inv = g.inv()
    coords = (t,sy.Symbol('x'),sy.Symbol('y'),z)
    first = [metric.diff(c).subs(at) for c in coords]
    second = [[metric.diff(v,w).subs(at) for w in coords] for v in coords]
    def symbol(i,j,l):
        return sum(inv[l,k]*(first[i][k,j]+first[j][k,i]-first[k][i,j])/2 for k in range(4))
    def lowered(a,b,c,d):
        deriv = (second[b][c][a,d]+second[a][d][b,c]
                 -second[b][d][a,c]-second[a][c][b,d])/2
        gg = sum(g[l,l]*(symbol(b,c,l)*symbol(a,d,l)-symbol(b,d,l)*symbol(a,c,l))
                 for l in range(4))
        return (deriv+gg).expand().coeff(e,1).coeff(dlt,1)
    tide = sy.Matrix([[sum(lowered(a,i,c,j) for a,c in product((0,1),repeat=2))
                       for j in (2,3)] for i in (2,3)])
    assert tide == sy.diag(-sy.Rational(3,2),sy.Rational(3,2))
    # A linear tidal driver has zero STF optical response at mixed order
    # on a round beam. This also holds for nonaligned native polarizations.
    a,b,c,d = sy.symbols('a b c d')
    one,two = sy.Matrix([[a,b],[b,-a]]),sy.Matrix([[c,d],[d,-c]])
    symmetric = (one*two+two*one)/2
    assert (symmetric-symmetric.trace()*sy.eye(2)/2).applyfunc(sy.simplify)==sy.zeros(2)
    print(f'flat beams fix unit focusing; transverse mixed Einstein tide eigenvalues {tide.diagonal()}')


if __name__=='__main__':
    helical_pole()
    rods_and_crossing()
