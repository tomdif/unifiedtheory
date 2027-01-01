"""Autonomous matter hops and mixed Born coefficients from collective spin matrices."""
import numpy as np
from scipy.linalg import block_diag, eigh, expm

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def oscillator(capacity):
    n = np.arange(capacity+1, dtype=float)
    lowering = np.diag(np.sqrt(n[1:]*(1-(n[1:]-1)/capacity)), 1)
    slow = np.diag(n-n**2/capacity+n**3/capacity**2)
    return lowering, slow


def coherent(z, dimension):
    entries = np.empty(dimension, complex)
    entries[0] = np.exp(-abs(z)**2/2)
    for j in range(1, dimension):
        entries[j] = z*entries[j-1]/np.sqrt(j)
    return entries


def mobile_overlap():
    alpha, beta = .35, .4j
    z = np.array([0., beta, alpha, alpha+beta])
    sx, eye = np.array([[0., 1.], [1., 0.]]), np.eye(2)
    hopping = .65*np.kron(sx,eye) + .45*np.kron(eye,sx)
    overlap = np.exp(z.conj()[:, None]*z[None, :]-(abs(z[:, None])**2+abs(z[None, :])**2)/2)
    around = [(2,0),(3,2),(1,3),(0,1)]
    flux = np.angle(np.prod([overlap[next_site, last_site] for next_site, last_site in around]))
    np.testing.assert_allclose(flux, -2*np.imag(alpha.conjugate()*beta))
    time = 1.7
    contrast = np.array([1.,0.,0.,0.])
    effective = np.diag(abs(z)**2)+hopping*overlap
    chi = expm(-1j*time*effective) @ contrast
    errors = []
    for capacity in (8, 24, 64):
        b, slow = oscillator(capacity)
        unit = np.eye(len(b))
        stiff = [b-v*unit for v in z]
        h = block_diag(*(capacity**2*k.conj().T@k+slow for k in stiff)) + np.kron(hopping,unit)
        vals, states = eigh(h)
        initial = np.zeros(len(h)); initial[0] = 1.
        actual = states @ (np.exp(-1j*time*vals)*(states.conj().T@initial))
        predicted = np.concatenate([c*coherent(v,len(b)) for c,v in zip(chi,z)])
        errors.append(np.linalg.norm(actual-predicted))
        print(f"Mobile quantum registers R={capacity}: evolution error {errors[-1]:.7f}, "
              f"predicted loop phase {flux:.6f}")
    assert errors[-1] < errors[0]/5


def finite_gain_mixed_derivative():
    transfer, angle = .63, .71
    x, y = np.exp(1j*angle), np.exp(-1j*angle)
    target = (1-transfer)*x + (1+transfer)*y
    sx = np.array([[0.,1.],[1.,0.]])
    za, zb = np.kron(sx,np.eye(2)), x*np.kron(np.eye(2),sx)
    matter = np.diag([0.,transfer,transfer,2*transfer])
    errors = []
    for capacity in (4, 12, 32):
        b, slow = oscillator(capacity)
        normal = np.kron(b,np.eye(4))
        ma = np.kron(np.eye(len(b)),za)
        mb = np.kron(np.eye(len(b)),zb)
        base = np.kron(slow,np.eye(4)) + np.kron(np.eye(len(b)),matter)
        gamma = capacity**2
        delta = 1-1/capacity+1/capacity**2
        exact = gamma*((delta-transfer)*x/(gamma+delta-transfer)
                       +(delta+transfer)*y/(gamma+delta+transfer))
        def feshbach(a, c):
            k = normal-a*ma-c*mb
            h = gamma*k.conj().T@k+base
            folded = h[:4,:4] + h[:4,4:] @ np.linalg.solve(
                transfer*np.eye(len(h)-4)-h[4:,4:], h[4:,:4])
            return folded[2,1]
        step = .0002
        measured = (feshbach(step,step)-feshbach(step,-step)
                    -feshbach(-step,step)+feshbach(-step,-step))/(4*step**2)
        np.testing.assert_allclose(measured,exact,rtol=1e-6)
        errors.append(abs(exact-target))
        print(f"On-shell energy transfer R={capacity}: mixed coefficient {exact:.8f}, "
              f"direct derivative error {abs(exact-measured):.3g}")
    assert errors[-1] < errors[0]/4


def six_channel_exchange():
    rows = thin_carrier_constraint()
    section = np.kron([1.,-1.], [1.,0.,1.,0.,0.,0.])/2
    eta = rows @ section
    transfer = .02
    predicted = -2j * transfer * (section @ section)
    errors = []
    for capacity in (1, 2):
        stiff, slow, _ = finite_parent(capacity, rows)
        _, modes = finite_operators(12, 6, capacity, 2*capacity)
        b = sum(w*a for w,a in zip(rows.T@eta,modes) if w).toarray()
        levels, states = eigh(capacity**2*stiff+slow)
        ground = states[:,0]
        gaps = levels[1:]-levels[0]
        assert gaps[0] > transfer
        # The two emitters enter the same row with relative phase i. The
        # instantaneous mixed contact vanishes and the two orderings differ.
        va = -capacity**2*(b.T+b) @ ground
        vb = -1j*capacity**2*(b.T-b) @ ground
        np.testing.assert_allclose([ground@va,ground@vb],0,atol=2e-12)
        a = states[:,1:].T @ va
        bvec = states[:,1:].T @ vb
        measured = -np.vdot(bvec,a/(gaps+transfer)) - np.vdot(a,bvec/(gaps-transfer))
        errors.append(abs(measured-predicted))
        print(f"Full six-channel spin, dim={len(levels)}: quantum transition {measured:.8f}, "
              f"canonical response {predicted:.8f}")
    assert errors[1] < errors[0]


if __name__ == "__main__":
    mobile_overlap()
    finite_gain_mixed_derivative()
    six_channel_exchange()
