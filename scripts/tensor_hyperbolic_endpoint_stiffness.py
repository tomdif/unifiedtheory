"""Interacting Dirichlet chain endpoint curvature with one or two mobile shapes."""
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import diags, eye, kron
from tensor_quantum_hyperbolic_shears import radial_ground


def two_bonds(A, J):
    # radial_ground takes kinetic coefficient 2A and potential J(cosh r-1).
    e, grid, ground, _ = radial_ground(A/2, 2*J, 3200, 30.)
    weights = ground**2
    axial = (J/2)*np.average(grid, weights=weights)
    print(f"two bonds, interacting radial E0={e[0]:.9g}, normalized stiffness {2*axial/J:.9g}")
    assert axial > J/2


def one_site(A, J, grid_count, extent, modes):
    mesh = 2*extent/(grid_count+1)
    q = -extent + mesh*np.arange(1, grid_count+1)
    x, y = (v.ravel() for v in np.meshgrid(q, q, indexing="ij"))
    neg_d2 = diags([-np.ones(grid_count-1), 2*np.ones(grid_count), -np.ones(grid_count-1)],
                   [-1, 0, 1])/mesh**2
    unit = eye(grid_count)
    kinetic = A*(kron(neg_d2, diags(1/np.cosh(q)**2)) + kron(unit, neg_d2))
    kinetic += diags(A*(1+1/np.cosh(y)**2)/4)
    c = np.cosh(x)*np.cosh(y)
    h = kinetic+diags(J*(c-1))
    # Use deterministic diagonalization of the single-site matrix. The
    # resulting two-site basis is the product of its lowest modes.
    energies, basis = eigh(h.toarray(), subset_by_index=(0, modes-1))
    return energies, basis, (c, np.sinh(x)*np.cosh(y), np.sinh(y)), y


def three_bonds(A, J, grid_count, retained):
    e, basis, observables, y = one_site(A, J, grid_count, 3.2, retained)
    c, s, r = (basis.T @ (v[:, None]*basis) for v in observables)
    one = np.eye(retained)
    unit = np.eye(retained**2)
    h = np.diag(np.add.outer(e, e).ravel()) + J*(np.kron(c,c)-np.kron(s,s)-np.kron(r,r)-unit)
    energies, states = eigh(h)
    ground = states[:, 0]
    dip = (J/2)*(np.kron(s,one)-np.kron(one,s))
    dia = (J/4)*(np.kron(c,one)+np.kron(one,c))
    trans = states[:, 1:].T @ dip @ ground
    stiffness = ground @ dia @ ground - 2*np.sum(trans**2/(energies[1:]-energies[0]))
    step = .02
    shifted = h+4*(np.cosh(step/2)-1)*dia+2*np.sinh(step/2)*dip
    e1 = eigh(shifted, subset_by_index=(0,0), eigvals_only=True)[0]
    np.testing.assert_allclose(2*(e1-energies[0])/step**2, stiffness, rtol=2e-4)
    position_state = basis @ ground.reshape((retained, retained)) @ basis.T
    u = 1/np.cosh(y)
    series = u[:, None]+np.outer(u,u)+u[None, :]
    conditional_bound = J*np.sum(position_state**2/series)
    print(f"three bonds, grid {grid_count}² and {retained} states/site, E={energies[0]:.9g}, "
          f"3E''/J={3*stiffness/J:.9g}, transverse-path bound={3*conditional_bound/J:.9g}")
    if retained == 36:
        sampled_y = np.unique(y)
        weights = np.array([basis[y == val].T @ basis[y == val] for val in sampled_y])
        sech = 1/np.cosh(sampled_y)
        resistance = sech[:, None] + np.outer(sech, sech) + sech[None, :]
        projected_excess = np.einsum("ab,aij,bkl->ikjl", 1/resistance-1/3,
                                     weights, weights, optimize=True).reshape(unit.shape)
        for chi in (.7, 1.5):
            physical = h + 4*(np.cosh(chi/2)-1)*dia+2*np.sinh(chi/2)*dip
            actual = eigh(physical, eigvals_only=True, subset_by_index=(0,0))[0]-energies[0]
            tilted = h + J*chi**2*projected_excess/2
            gain = eigh(tilted, eigvals_only=True, subset_by_index=(0,0))[0]-energies[0]
            classical = 3*J*(np.cosh(chi/3)-1)
            assert actual > classical + gain > classical
            print(f"chi {chi}, interacting cost {actual:.9g}, "
                  f"transverse bound {classical+gain:.9g}, classical {classical:.9g}")
    return stiffness, conditional_bound


if __name__ == "__main__":
    inertia, coupling = .5, 1.2
    two_bonds(inertia, coupling)
    values = []
    for grid_count, retained in [(19, 16), (25, 25), (31, 36)]:
        stiffness, bound = three_bonds(inertia, coupling, grid_count, retained)
        assert stiffness >= .99*bound and bound > coupling/3
        values.append(stiffness)
    assert abs(values[-1]-values[-2])/values[-1] < .015
    width = .5
    kinetic_bound = 1/(2*width**2)+.5+2*(coupling/inertia)*np.expm1(2*width**2)
    xi = 1/(np.sqrt(1+kinetic_bound)+np.sqrt(kinetic_bound))**2
    print("uniform normalized lower bound for all N≥2", 1/(1-xi/2))
