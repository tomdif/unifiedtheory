"""Finite-spin lapse commutator, axial wave transport and a mixed-bracket witness."""

import numpy as np
from microscopic_spin_two_audit import tensor_basis
from tensor_native_crossed_exchange import build_native_levels


def native_clock():
    h, eta, tensor_states = build_native_levels()
    basis = np.stack([np.eye(3)/np.sqrt(3), *[np.asarray(e, float) for e in tensor_basis()]])
    omega = tensor_states[:, 0]
    reference_energy = np.vdot(eta, h @ eta).real
    clock = (h-reference_energy*np.eye(16))/2

    def quadratures(matrix, reference=eta, levels=tensor_states):
        coefficients = np.einsum("kij,ij->k", basis, matrix)
        lowering = np.outer(reference, (levels @ coefficients).conj())
        return (lowering+lowering.conj().T)/np.sqrt(2), (lowering-lowering.conj().T)/(1j*np.sqrt(2))

    rng = np.random.default_rng(1259)
    for _ in range(8):
        m = rng.normal(size=(3,3))
        m = (m+m.T)/2
        q, _ = quadratures(m)
        _, p = quadratures(m-np.eye(3)*np.trace(m)/2)
        np.testing.assert_allclose(q @ clock-clock @ q, 1j*p, atol=2e-14)
    axial = np.diag([-1., -1., 0.])
    q, _ = quadratures(axial)
    _, p = quadratures(np.diag([0.,0.,1.]))
    # Repeat on the actual ground with its own trace excitation.
    swapped = np.column_stack((eta, tensor_states[:,1:]))
    qground, _ = quadratures(axial, omega, swapped)
    _, pground = quadratures(np.diag([0.,0.,1.])-5*np.eye(3)/9, omega, swapped)
    np.testing.assert_allclose((qground@h-h@qground)/3, 1j*pground, atol=2e-14)
    return clock, q, p


def on_bit(h, i, j, sites):
    eye = np.eye(2**sites)
    swap = eye.reshape([2]*(2*sites)).swapaxes(i,j).reshape(eye.shape)
    return (eye-swap)*h/2


def axial_bracket():
    clock, q, p = native_clock()
    sites, spacing, gain = 7, .71, .36
    rng = np.random.default_rng(1227)
    n, m = rng.normal(size=(2,sites))
    lap = lambda x: (np.roll(x,-1)+np.roll(x,1)-2*x)/spacing**2
    w = (n*np.roll(m,-1)-m*np.roll(n,-1))/spacing
    spin_errors = []
    for i in range(sites):
        hn, hm = lap(n)[i]*q+gain*n[i]*clock, lap(m)[i]*q+gain*m[i]*clock
        target = 1j*gain*(w[i-1]-w[i])*p/spacing
        spin_errors.append(np.max(abs(hn@hm-hm@hn-target)))
    densities = np.array([on_bit(1.,i,(i+1)%sites,sites) for i in range(sites)])
    currents = [1j*spacing*(h@k-k@h) for h,k in zip(densities,np.roll(densities,-1,axis=0))]
    hn, hm = n@densities.reshape(sites,-1), m@densities.reshape(sites,-1)
    hn, hm = hn.reshape(densities.shape[1:]), hm.reshape(densities.shape[1:])
    residual = hn@hm-hm@hn+1j*np.einsum("i,ijk->jk",w,currents)
    assert max(spin_errors) < 1e-12 and np.max(abs(residual)) < 1e-12
    full_h = densities.sum(axis=0)
    for i,h in enumerate(densities):
        np.testing.assert_allclose(1j*(full_h@h-h@full_h),
                                   (currents[i-1]-currents[i])/spacing, atol=1e-13)
    print(f"Axial full-operator factors: native error {max(spin_errors):.3g}, "
          f"matter error {np.max(abs(residual)):.3g}")


def cube_stencil():
    # Each row stores the displacement and its contribution to the tensor Hessian.
    eye = np.eye(3, dtype=int)
    links = [(v,np.outer(v,v)) for v in eye]
    for i,j in ((0,1),(1,2),(2,0)):
        f = (np.outer(eye[i],eye[j])+np.outer(eye[j],eye[i]))/4
        links.extend(((eye[i]+eye[j], f), (eye[i]-eye[j], -f)))
    def shifted(a, d):
        return np.roll(a, -d, axis=(0,1,2))
    rng = np.random.default_rng(887)
    n, m = rng.normal(size=(2,6,6,6))
    p = rng.normal(size=(6,6,6,3,3))
    p = (p+p.swapaxes(-1,-2))/2
    lhs, rhs = 0., 0.
    for d, f in links:
        k = np.einsum("...ij,ij->...",p,f)
        w = n*shifted(m,d)-m*shifted(n,d)
        ln = shifted(n,d)+shifted(n,-d)-2*n
        lm = shifted(m,d)+shifted(m,-d)-2*m
        lhs += np.sum((m*ln-n*lm)*k)
        rhs += np.sum(w*(shifted(k,d)-k))
    np.testing.assert_allclose(lhs, rhs, atol=2e-12)
    test = rng.normal(size=(3,3))
    test = (test+test.T)/2
    np.testing.assert_allclose(sum(f*(d@ test @d) for d,f in links),test,atol=1e-14)
    print(f"Nine-direction three-dimensional stencil error {abs(lhs-rhs):.3g}")


def wave_transport():
    # Hamilton matrices act on classical quadratures. The same equations govern
    # commutators of quantum Weyl-ordered quadratics with a linear wave readout.
    sites, spacing = 13, .48
    eye = np.eye(sites)
    symplectic = np.block([[0*eye,eye],[-eye,0*eye]])
    fwd = (np.roll(eye,-1,axis=0)-eye)/spacing
    k = 2*np.pi*np.arange(sites)/sites
    target = (np.roll(eye,-1,axis=0)-np.roll(eye,1,axis=0))/(2*spacing)
    rng = np.random.default_rng(117)
    n, m = rng.normal(size=(2,sites))
    w = (n*np.roll(m,-1)-m*np.roll(n,-1))/spacing
    for c, mass in ((1.,0.),(1.,1.2),(.73,.45)):
        # Face-midpoint spring convention: distribute its energy equally between its ends.
        def centered_gen(n):
            d = np.diag(n)
            bonds = np.diag((n+np.roll(n,-1))/2)
            return symplectic @ np.block([[mass**2*d+c*c*fwd.T@bonds@fwd, 0*eye],
                                          [0*eye,d]])
        # For a symmetric bond energy assignment, the uniform clock loop transports
        # q and p by the same centered difference, including at nonzero mass.
        u, v = np.cos(k), np.sin(k)
        expected_shift = c*c*symplectic @ np.block([[0*eye,target.T],[target,0*eye]])
        comm = centered_gen(u)@centered_gen(v)-centered_gen(v)@centered_gen(u)
        expected_w = np.sin(2*np.pi/sites)/spacing
        np.testing.assert_allclose(comm, expected_w*expected_shift, atol=1e-13)
        avg = (eye+np.roll(eye,-1,axis=0))/2
        transport = avg.T @ np.diag(w) @ fwd
        generator = c*c*symplectic @ np.block([[0*eye,transport.T],[transport,0*eye]])
        np.testing.assert_allclose(centered_gen(n)@centered_gen(m)-centered_gen(m)@centered_gen(n),
                                   generator,atol=2e-13)
        print(f"Uniform wave shift c={c:g}, m={mass:g}: "
              f"centered translation error {np.max(abs(comm-expected_w*expected_shift)):.3g}")
    assert np.linalg.norm(w)>2


def mobile_energy_filter():
    # Mean-subtracted h+i time-derivative at disjoint sites in a mobile spin band.
    size=9
    d=np.eye(size)-np.roll(np.eye(size),-1,axis=0)
    h=np.einsum("xi,xj->xij",d,d)/2
    full=h.sum(axis=0)
    flow=1j*(full@h-h@full)
    for alpha in (0.,.35,1.,2.):
        z=h+1j*alpha*flow-full/size
        defect=z[0]@z[4]-z[4]@z[0]
        assert size*np.linalg.norm(defect,2)+1e-13 >= np.linalg.norm(flow[0],2)
        print(f"Imaginary current gain {alpha:g}: distant commutator {np.linalg.norm(defect,2):.6g}")


if __name__=="__main__":
    axial_bracket()
    cube_stencil()
    wave_transport()
    mobile_energy_filter()
