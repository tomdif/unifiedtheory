"""Verify the local positive ADM representative and the finite-penalty comparison."""

import numpy as np
from scipy.integrate import simpson, solve_ivp
from scipy.linalg import expm, expm_frechet, solve_banded

from reduced_tensor_hamiltonian_audit import christoffel_lower


def tracefree_basis():
    basis = [np.diag([1, -1, 0])/np.sqrt(2), np.diag([1, 1, -2])/np.sqrt(6)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        plane = np.zeros((3, 3))
        plane[i, j] = plane[j, i] = 1/np.sqrt(2)
        basis.append(plane)
    return basis


def spatial_gram(h, jets):
    inv = expm(-h)
    metric_jets = np.array([[expm_frechet(h, derivative, compute_expm=False) for derivative in jet]
                            for jet in jets])
    gamma = np.einsum('kn,anij->akij', inv, christoffel_lower(metric_jets))
    bulk = np.einsum('ij,akil,bljk->ab', inv, gamma, gamma)
    crossed = np.einsum('alik,bkil->ab', jets, jets)
    gram = -bulk + crossed/2
    return (gram + gram.T)/2


def check_spatial_squares():
    basis = tracefree_basis()
    jets = np.array([axis[:, None, None]*e for axis in np.eye(3) for e in basis])
    flat = spatial_gram(np.zeros((3, 3)), jets)
    assert np.allclose(flat, np.eye(15)/4, atol=2e-15)
    radius = np.log(19/18)/5
    random = np.random.default_rng(381)
    for _ in range(8):
        h = sum(a*e for a, e in zip(random.normal(size=5), basis))
        h *= radius/np.linalg.norm(h, ord=2)
        gram = spatial_gram(h, jets)
        assert np.linalg.eigvalsh(gram)[0] >= 1/8
        assert np.linalg.norm(gram-flat, ord=2) <= (9/4)*np.expm1(5*radius)
        lower = np.linalg.cholesky(gram)
        assert np.allclose(lower @ lower.T, gram)
    print(f"15-component spatial Gram: flat value I/4, analytic lower bound I/8 at radius {radius:.8f}")

    for t in (0.05, 0.125, 0.25):
        h = np.diag([2*t, -2*t, 0])
        waves = np.array([np.eye(3)[2, :, None, None] * e for e in [basis[0], basis[2]]])
        stiffness = 4*spatial_gram(h, waves)
        mass_inverse = np.diag([1, (2*t/np.sinh(2*t))**2])
        assert np.allclose(mass_inverse @ stiffness, np.eye(2), atol=2e-14)
    print("Local curvature Gram and logarithmic kinetic energy recover both unit characteristic speeds.")


def check_curved_slab():
    print("Curved maximal vacuum slab, absolute difference between bulk squares and boundary flux")
    previous = None
    for intervals in (24, 48, 96, 192):
        z = np.linspace(0, 1, intervals+1)
        step = 1/intervals
        # Unit determinant gamma = diag(exp(u),exp(-u),1), t^xy=t^yx=s.
        # The trace and momentum constraints then hold for arbitrary smooth u(z),s(z).
        du = 0.35*np.pi*np.sin(2*np.pi*z)
        stress = 2*(0.7*np.sin(np.pi*z))**2
        bands = np.vstack([-np.ones(intervals-1), 2*np.ones(intervals-1),
                           -np.ones(intervals-1)]) / step**2
        psi = np.ones_like(z)
        for _ in range(100):
            source = (stress*psi**-7 + du**2*psi/2)/8
            improved = 1 + solve_banded((1, 1), bands, source[1:-1])
            error = np.max(abs(improved-psi[1:-1]))
            psi[1:-1] = improved
            if error < 3e-15:
                break
        else:
            raise AssertionError("Nonlinear slab solve did not converge")
        dpsi = np.gradient(psi, step, edge_order=2)
        bulk = simpson(stress*psi**-8 + 8*(dpsi/psi)**2 + du**2/2, x=z)
        flux = -8*(dpsi[-1]-dpsi[0])
        defect = abs(bulk-flux)
        if previous is not None:
            assert defect < 0.33*previous
        previous = defect
        print(f"  intervals={intervals:3d}   bulk={bulk:.9f}   flux={flux:.9f}   error={defect:.3g}")


def check_stiff_dynamics():
    times = np.linspace(0, 2, 401)
    options = dict(t_eval=times, rtol=2e-11, atol=2e-13, method="DOP853")
    reduced = solve_ivp(lambda _, s: [s[1], -s[0]-s[0]**3], (0, 2), [0.45, 0.2], **options)
    assert reduced.success
    for b in (8, 32, 128):
        def field(_, s):
            q, p, y, v = s
            fast = b*(1+q*q)
            return [p+v, -q-q**3-y-b*q*(y*y+v*v), p+fast*v, -q-fast*y]

        full = solve_ivp(field, (0, 2), [0.45, 0.2, 0, 0], **options)
        assert full.success
        normal = np.max(np.linalg.norm(full.y[2:], axis=0))
        tangent = np.max(np.linalg.norm(full.y[:2]-reduced.y, axis=0))
        assert normal < 2/b and tangent < 3/b
        print(f"  b={b:3d}   maximum normal displacement={normal:.8f}   reduced-flow error={tangent:.8f}")


def check_quantum_normals():
    t = 0.25
    frequencies = np.array([2*t/np.expm1(2*t), -2*t/np.expm1(-2*t)])
    target = t/np.tanh(t)-1
    assert np.isclose(frequencies.sum()/2-1, target)
    print(f"Shear-dependent vector vacuum shift per b*k^2 = {target:.9f}")
    for capacity in (16, 64, 128):
        levels = np.arange(1, capacity+1)
        lowering = np.diag(np.sqrt(levels*(1-(levels-1)/capacity)), 1)
        x = (lowering+lowering.T)/np.sqrt(2)
        p = (lowering-lowering.T)/(1j*np.sqrt(2))
        energies = []
        for frequency in frequencies:
            real_square = (x@x+frequency**2*(p@p))/2
            energies.append(np.linalg.eigvalsh(real_square)[0])
            row = x + 1j*frequency*p
            hc = (real_square + 0.5j*frequency*(x@p-p@x))
            assert np.allclose(row.conj().T@row/2, hc)
            # Each block here has even capacity and its lowering/raising sum
            # has a null vector by parity imbalance in the finite spin basis.
            assert abs(np.linalg.eigvalsh(hc)[0]) < 2e-12
        difference = sum(energies)-1
        assert abs(difference-target) < 0.15/capacity
        print(f"  full spin dimension={capacity+1:3d}   real-square vacuum shift={difference:.9f}")


if __name__ == "__main__":
    check_spatial_squares()
    check_curved_slab()
    check_stiff_dynamics()
    check_quantum_normals()
