"""Recover a local Fierz–Pauli chain from a finite positive shear quadrature."""

from itertools import combinations
from math import pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from tensor_unitary_matter_induction import shear_spectrum


def pole_data(nodes, weights):
    def form(z):
        return np.sum(weights/(z+nodes))
    masses = [0.]
    for a,b in zip(nodes[:-1],nodes[1:]):
        masses.append(brentq(lambda s:form(-s),np.nextafter(a,b),np.nextafter(b,a),xtol=1e-13))
    residues = [1/form(0.)]
    for mass in masses[1:]:
        residues.append(1/(mass*np.sum(weights/(nodes-mass)**2)))
    return np.array(masses),np.array(residues)


def jacobi_chain(masses, residues):
    # Columns of Q are the Jacobi site vectors written in the pole basis.
    # Use negative off-diagonals to make the lowest eigenvector positive.
    q = np.zeros((len(masses),len(masses)))
    q[:,0] = np.sqrt(residues/residues.sum())
    for site in range(len(masses)-1):
        vector = masses*q[:,site]
        basis = q[:,:site+1]
        vector -= basis@(basis.T@vector)
        q[:,site+1] = -vector/np.linalg.norm(vector)
    np.testing.assert_allclose(q.T@q,np.eye(len(masses)),atol=1e-11)
    j = q.T@(masses[:,None]*q)
    frame = q[0,:]
    assert np.all(frame>0)
    planck = frame/(frame[0]*np.sqrt(residues.sum()))
    edge = -np.diag(j,1)*planck[:-1]*planck[1:]
    assert np.all(edge>0)
    incidence = np.diff(np.eye(len(masses)),axis=0)
    laplacian = incidence.T@(edge[:,None]*incidence)
    np.testing.assert_allclose(laplacian,planck[:,None]*j*planck[None,:],atol=1e-13)
    return planck,laplacian,q.T


def check_physical_quadrature():
    center, split = 2.,.7
    edges = np.array([4*(center-split),7.,9.,12.,18.,34.,70.])
    nodes = (edges[:-1]+edges[1:])/2
    weights = np.diff(edges)*shear_spectrum(nodes,center,split)/(2*nodes)
    masses,residues = pole_data(nodes,weights)
    planck,laplacian,rotation = jacobi_chain(masses,residues)
    contact = 1/sum(weights)
    np.testing.assert_allclose(planck[0]**2,sum(weights)**2/(weights@nodes),rtol=1e-12)
    np.testing.assert_allclose(planck@planck,weights@(1/nodes),rtol=1e-12)
    cubic = np.einsum('ja,jb,jc,j->abc',rotation,rotation,rotation,1/planck)
    np.testing.assert_allclose(cubic[0],np.eye(len(masses))/np.linalg.norm(planck),atol=2e-9)
    np.testing.assert_allclose(np.linalg.norm(cubic)**2,sum(1/planck**2),rtol=2e-11)
    largest = 0.
    for z in np.geomspace(.03,1e4,20):
        diagonal = np.linalg.inv(z*np.diag(planck**2)+laplacian)[0,0]
        response = 1/(z*np.sum(weights/(nodes+z)))
        largest = max(largest,abs((diagonal+contact)/response-1))
        massive = np.sum(residues[1:]/(z+masses[1:]))
        dust = residues[0]/(2*z)+2*massive/3
        np.testing.assert_allclose(dust-diagonal/2,massive/6,rtol=4e-11)
    assert largest<2e-12
    print(f'{len(nodes)} sites, massless plus {len(nodes)-1} massive modes; '
          f'largest source-kernel relative error {largest:.3g}')
    print(f'Zero-mode EH cubic {cubic[0,0,0]:.6g}, '
          f'largest two-zero/one-massive cubic {np.max(abs(cubic[0,0,1:])):.3g}')


def check_cubic_freedom():
    # g^(-1)f=I+tD with D a spacetime-traceless spatial stretch.
    d = np.array([0.,1.,1.,-2.])
    def e3(t):
        k = -t*d/(1+np.sqrt(1+t*d))
        return sum(np.prod(k[list(ids)]) for ids in combinations(range(4),3))
    t = .0001
    odd = (e3(t)-e3(-t))/(2*t**3)
    np.testing.assert_allclose(odd,.25,rtol=2e-8)
    print(f'Additional e3 edge interaction, cubic coefficient {odd:.9f}')


def ultraviolet_boundary():
    center, split = 2.,.7
    s0 = 4*(center-split)
    tail = split**2/(64*pi**2)
    for multiple in (1e4,1e10,1e24):
        stop = np.log(multiple)
        def spectral(t):
            return shear_spectrum(s0*np.exp(t),center,split)/2
        # In log s, the endpoint-normalized first moment has no huge numbers.
        breaks = np.log(4*np.array([center,center+split])/s0)
        w = quad(spectral,0,stop,points=breaks,epsabs=1e-14)[0]
        first_scaled = quad(lambda t:spectral(t)*np.exp(t-stop),0,stop,points=breaks,epsabs=1e-14)[0]
        ratio = w**2/(first_scaled*tail*stop**2)
        boundary = w**2/(first_scaled*s0*multiple)
        print(f'S/s₀={multiple:.0e}, M_boundary²={boundary:.6g}, '
              f'ratio to log²(S/s₀)/S law {ratio:.6f}')
    assert abs(ratio-1)<.04


if __name__=='__main__':
    check_physical_quadrature()
    check_cubic_freedom()
    ultraviolet_boundary()
