"""Nonzero physical wave modes of polarized Gowdy T³ in areal time.

theta has period 2π and Fourier basis exp(in theta)/sqrt(2π), with ħ=1.
From S=1/2 ∫t(P_t²−P_theta²) dt dtheta, put chi=sqrt(t)P and discard
the time endpoint −∫chi²/(4t). The momentum is then chi_t, and the
resulting canonical mass squared is V=1/(4t²). This is a test of the
reduced theory. The homogeneous degrees of freedom are omitted.
Primary derivation: https://arxiv.org/abs/gr-qc/0603006 .
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import j0, j1, y0, y1


def fundamental(n, t):
    """Exact real-mode columns (sqrt(n) chi,chi_t/sqrt(n)), det=2/π."""
    x = n*t
    a = np.sqrt(x)*j0(x)
    b = np.sqrt(x)*y0(x)
    return a,b,a/(2*x)-np.sqrt(x)*j1(x),b/(2*x)-np.sqrt(x)*y1(x)


def flow(n, t, s):
    a,b,c,d = fundamental(n,t)
    e,f,g,h = fundamental(n,s)
    det = 2/np.pi
    q,q_p,p_q,p = (a*h-b*g)/det, (b*e-a*f)/det, (c*h-d*g)/det, (d*e-c*f)/det
    alpha = (q+p+1j*(p_q-q_p))/2
    beta = (q-p+1j*(p_q+q_p))/2
    return alpha,beta


def vacuum_amplitude(n, t, s, alpha):
    # Vacuum scalar from the time-ordered, normally ordered Hamiltonian.
    phase = n*(t-s)+(1/s-1/t)/(8*n)
    return np.exp(1j*phase)/np.conj(alpha)


def two_mode_fock(n, imbalance, t, s, cap=17):
    """Direct Fock dynamics with basis |j+imbalance,j>, j=0,...,cap."""
    j = np.arange(cap+1)
    pair = np.sqrt((j[:-1]+1)*(j[:-1]+imbalance+1))
    def ode(time, psi):
        g = 1/(8*n*time**2)
        action = (n+g)*(2*j+imbalance)*psi
        action[1:] += g*pair*psi[:-1]
        action[:-1] += g*pair*psi[1:]
        return -1j*action
    initial = np.zeros(len(j),complex)
    initial[0] = 1
    solution = solve_ivp(ode,(s,t),initial,method='DOP853',atol=1e-13,rtol=1e-12)
    assert solution.success
    return solution.y[:,-1]


def full_pair_probability(n, initial_counts, t, s, cap=9):
    """Evolve independently in the full two-oscillator number grid."""
    counts = np.arange(cap+1)
    total = counts[:,None]+counts[None,:]
    step = np.sqrt(counts[1:,None]*counts[None,1:])
    def ode(time, psi):
        state = psi.reshape(total.shape)
        g = 1/(8*n*time**2)
        action = (n+g)*total*state
        action[1:,1:] += g*step*state[:-1,:-1]
        action[:-1,:-1] += g*step*state[1:,1:]
        return -1j*action.ravel()
    initial = np.zeros(total.shape, complex)
    initial[initial_counts] = 1
    solution = solve_ivp(ode,(s,t),initial.ravel(),method='DOP853',atol=1e-13,rtol=1e-12)
    assert solution.success
    return abs(solution.y[:,-1].reshape(total.shape))**2


def main():
    s,mid,t = .65,1.17,1.85
    n = np.arange(1,32769,dtype=float)
    alpha,beta = flow(n,t,s)
    np.testing.assert_allclose(abs(alpha)**2-abs(beta)**2,1,atol=3e-12,rtol=0)
    a2,b2 = flow(n,t,mid)
    a1,b1 = flow(n,mid,s)
    np.testing.assert_allclose(a2*a1+b2*np.conj(b1),alpha,atol=2e-12)
    np.testing.assert_allclose(a2*b1+b2*np.conj(a1),beta,atol=2e-12)
    vmax = 1/(4*s*s)
    assert np.all(n*n*abs(beta) <= vmax/2)
    c = vacuum_amplitude(n,t,s,alpha)
    print(f"mean total created quanta {2*np.sum(abs(beta)**2):.9f}, "
          f"vacuum survival probability {np.exp(-np.log1p(abs(beta)**2).sum()):.9f}")
    for cutoff in (16,64,256,1024):
        tail = 2*np.sum(abs(beta[cutoff:])**2)
        beyond_grid = vmax**2/(6*n[-1]**3)
        upper = vmax**2/(6*cutoff**3)
        # Use a smaller independent cap for phase products to avoid large-n
        # argument-reduction noise. The remaining phase has a rigorous bound.
        cap = 2048
        phase = np.sum(np.angle(c[cutoff:cap]))
        phase_upper = (t-s)*vmax**2/(8*cutoff**2)
        assert tail+beyond_grid <= upper
        assert abs(phase) <= phase_upper
        print(f"N={cutoff:4d} particle tail {tail:.4g} (+ <{beyond_grid:.2g}), "
              f"bound {upper:.4g}; vacuum phase N..{cap} {phase:.3g}")
    for mode in (1,3):
        amplitudes = two_mode_fock(mode,0,t,s)
        zeta = beta[mode-1]/np.conj(alpha[mode-1])
        predicted = c[mode-1]*zeta**np.arange(len(amplitudes))
        err = np.max(abs(amplitudes-predicted))
        assert err < 3e-11
        print(f"pair {mode}: direct complex Fock amplitudes max error {err:.2g}")
    # A physical state need not have equal populations at each absolute
    # wave number: |two +1, one −2> also has exactly zero total momentum.
    prob_one = full_pair_probability(1,(2,0),t,s)
    prob_two = full_pair_probability(2,(0,1),t,s)
    counts = np.arange(prob_one.shape[0])
    imbalance = counts[:,None]-counts[None,:]
    charge = imbalance[:,:,None,None]+2*imbalance[None,None,:,:]
    joint = prob_one[:,:,None,None]*prob_two[None,None,:,:]
    leakage = np.sum(joint[charge!=0])
    assert leakage == 0 and abs(joint.sum()-1)<2e-11
    assert 0 < joint[2,0,0,1] < .99
    print(f"cross-mode level-matched input norm {joint.sum():.12f}, "
          f"weight at nonzero charge {leakage:g}")


if __name__ == "__main__":
    main()
