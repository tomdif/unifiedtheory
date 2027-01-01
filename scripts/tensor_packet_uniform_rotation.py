"""A self-consistent reference state for the uniform outgoing rotation (r_1)_3.

The wave Hessian is retained for both polarizations. Only one uniform fast
coordinate is active. hbar=1, circle length 2 pi.
"""
import numpy as np
from scipy.optimize import brentq
from tensor_packet_radiative_clock import port_coefficients


def solve_uniform(n, coupling=1., gap=1.2):
    a = 2*np.pi/n
    h = np.abs(np.sin(np.pi*np.fft.fftfreq(n)[1:]))
    w = (2*h/a)*np.sqrt(1+port_coefficients(a)[:,None]*(2*h/a)**2)
    stiffness = 2*np.stack([h**2,h**4])/a
    def frequencies(shift):
        return np.sqrt(w*w+coupling*shift*stiffness)
    def mean_force(shift):
        return np.sum(stiffness/frequencies(shift))/(4*n)
    u = brentq(lambda x:gap*gap*x+coupling*mean_force(x),-1.,1.,xtol=3e-15)
    omega = frequencies(u)
    # Rationalized difference of the two zero-point energies.
    energy = n*(gap*u)**2/2+.5*np.sum(coupling*u*stiffness/(omega+w))
    theory_force = 5/(6*np.pi)
    leading_energy = -n*(coupling*theory_force/gap)**2/2
    limiting_constant = -(23/120)*(coupling**2*theory_force/gap**2)**2
    sigma = 1/np.sqrt(2*gap)
    # Use independent *real* Fourier modes; each q_k^2 creates |2_k>.
    pair = (coupling*sigma/np.sqrt(n))*stiffness/(2*np.sqrt(2)*omega)
    dressing = pair/(gap+2*omega)
    noise = np.linalg.norm(pair)
    dressed_norm = np.linalg.norm(dressing)
    # Wave part of squared overlap of the trial reference with the old vacuum.
    squeezing = .5*np.log(omega/w)
    wave_log_fidelity = -np.log1p(2*np.sinh(squeezing/2)**2).sum()
    fast_log_fidelity = -n*u*u/(4*sigma*sigma)
    np.testing.assert_allclose(gap**2*u+coupling*mean_force(u),0.,atol=3e-15)
    return (u,energy-leading_energy,limiting_constant,noise,dressed_norm,
            wave_log_fidelity,fast_log_fidelity)


def explicit_fock_check():
    # Separate small-dimensional oscillator check of the quasimode identity
    # after translating the fast coordinate and diagonalizing two wave modes.
    lower = np.diag(np.sqrt(np.arange(1,6)),1)
    number = lower.T @ lower
    eye = np.eye(6**3)
    def embed(op, site):
        return np.kron(np.eye(6**site),np.kron(op,np.eye(6**(2-site))))
    nu = 1.2
    frequencies = np.array([1.6,2.3])
    couplings = np.array([.32,.43])
    h0 = nu*embed(number,0)+sum(w*embed(number,i+1) for i,w in enumerate(frequencies))
    x = embed((lower+lower.T)/np.sqrt(2*nu),0)
    f = sum(k*(embed((lower+lower.T)@(lower+lower.T),i+1)-eye)/(4*w)
            for i,(k,w) in enumerate(zip(couplings,frequencies)))
    v = x @ f
    vacuum = eye[0]
    force = v @ vacuum
    dressing = np.zeros_like(force)
    nonzero = np.diag(h0)>0
    dressing[nonzero] = force[nonzero]/np.diag(h0)[nonzero]
    predicted = np.linalg.norm(couplings/(4*frequencies*np.sqrt(nu)))
    np.testing.assert_allclose(np.linalg.norm(force),predicted,atol=3e-15)
    np.testing.assert_allclose((h0+v) @ (vacuum-dressing),-v @ dressing,atol=5e-14)


if __name__=='__main__':
    explicit_fock_check()
    for n in (33,129,513,2049,8193,32769):
        shift,offset,pred,raw,dress,lwave,lfast = solve_uniform(n)
        print(f"n={n:5d}, local rotation {shift:.8f}, subextensive energy {offset:.8f}, "
              f"instantaneous residual {raw:.7f}, first dressing {dress:.7g}, "
              f"log squared overlap (wave,rotation) {lwave:.7g}, {lfast:.5f}")
    np.testing.assert_allclose(shift,-5/(6*np.pi*1.2**2),atol=2e-6)
    np.testing.assert_allclose(offset,pred,atol=3e-5)
    assert .40 < n*dress < .44 and abs(lwave)<1e-5
