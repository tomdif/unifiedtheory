"""Two exact checks on a proposed quantum version of the sign kernel in (A.36).

In x=log v let B=e^{ẑ¹}∂ₓẑ². Its squared norm on ψ is precisely the
second term of the bare focusing form 4Ξ in (4.22). A metric-compatible
ordering of the target-frame connection on H⊕H is [[0,-B†],[B,0]].
For its unitary propagator U(x,y), differentiation in the LOWER endpoint
gives (U(x,y)-I)e₁ψ=∫U(x,t)K(t)e₁ψ dt. Hence

  1−Re⟨e₁ψ,U(x,y)e₁ψ⟩ ≤ (x−y)/2 ∫‖B(t)ψ‖²dt ≤ 2(x−y)Ξ_[y,x][ψ].

Here ‖ψ‖=1. No bound on B†ψ or on the operator norm of the connection is
required. For unbounded B the statement requires a unitary propagator with
the lower-endpoint identity on the state; finite piecewise matrix regulators
satisfy it. If the symmetrized compression of this propagator multiplies
the principal sign kernel of the *quantum* field commutator, focusing on
a finite-form vector forces the principal diagonal factor to tend to one.
Zero-mean, shrinking tests eliminate continuous endpoint terms. The weak
commutator of the resulting bounded-amplitude local shear probes would tend
to a nonzero constant, whereas finite focusing bounds it by O(x−y).

(A.36) is a classical Dirac inverse. The exact polynomial Weyl example
below demonstrates why its quantum identification requires an extra proof.
It is a counterexample about canonical coordinates, not a representation
of the gravitational conformal metric.

Allowing the area to fluctuate preserves the classical principal jump at
any regular smooth interior cut: set f=e δ(V−s) in the paper's fully
coupled system (A.40)–(A.42). Then y is continuous, y′ has a jump,
w jumps by e/(2ρ(s)²), and b,b′ are continuous. U=w+bζ̇/2 therefore
has the same jump. Endpoint data add homogeneous solutions. This uses
classical regularity of ρ and ζ and makes no claim of quantum exactness.
"""

from math import comb, factorial

import numpy as np
from scipy.linalg import expm, norm
import sympy as sp


def weyl_change_of_coordinates():
    q, p, hbar, lam, alpha = sp.symbols('q p hbar lambda alpha', real=True)

    def star(left, right):
        # Both inputs are polynomials, so the Moyal series terminates.
        degree = min(sp.Poly(left, q, p).total_degree(), sp.Poly(right, q, p).total_degree())
        result = left*right
        for order in range(1, degree+1):
            poisson_power = sum((-1)**i*comb(order, i)
                                * sp.diff(left, q, order-i, p, i)
                                * sp.diff(right, p, order-i, q, i)
                                for i in range(order+1))
            result += (sp.I*hbar/2)**order*poisson_power/factorial(order)
        return sp.expand(result)

    u = q + lam*p**3
    v = p + alpha*u**3
    assert sp.simplify(sp.diff(u, q)*sp.diff(v, p)-sp.diff(u, p)*sp.diff(v, q)) == 1
    assert sp.expand(star(star(u, u), u)-u**3) == -3*lam*hbar**2*p/2
    commutator = sp.factor((star(u, v)-star(v, u))/(sp.I*hbar))
    assert sp.expand(commutator) == 1+3*alpha*lam*hbar**2/2
    assert commutator.subs({alpha: -sp.Rational(2, 3), lam: 1, hbar: 1}) == 0
    # At these parameters Op(v)=alpha*Op(u)^3 on Schwartz space.
    # In momentum representation Op(u) is a quartic-phase unitary conjugate
    # of iℏ∂p, with the phase and its inverse preserving Schwartz space.
    # Their self-adjoint closures therefore also commute spectrally.
    print('Weyl commutator divided by iℏ on a classical canonical pair:', commutator)


def ordered_transport():
    rng = np.random.default_rng(422)
    n = 6
    def hermitian():
        matrix = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        return (matrix+matrix.conj().T)/(2*np.sqrt(n))

    shape = expm(hermitian()/3)
    bs = [shape@hermitian() for _ in range(8)]
    assert norm(bs[0]-bs[0].conj().T) > 0.1 and norm(bs[0]@bs[1]-bs[1]@bs[0]) > 0.1
    psi = rng.normal(size=n)+1j*rng.normal(size=n)
    psi /= norm(psi)
    first = np.concatenate((psi, np.zeros(n)))
    intervals = np.array([.003, .02, .008, .007, .015, .011, .025, .032])
    zero = np.zeros((n, n), dtype=complex)
    transport = np.eye(2*n, dtype=complex)
    energy = elapsed = 0.
    for delta, b in zip(intervals, bs):
        connection = np.block([[zero, -b.conj().T], [b, zero]])
        transport = expm(delta*connection) @ transport
        elapsed += delta
        energy += delta*norm(b@psi)**2/4
        loss = 1-np.vdot(first, transport@first).real
        assert loss <= 2*elapsed*energy+1e-14
        assert abs(loss-norm((transport-np.eye(2*n))@first)**2/2) < 1e-14
    print(f'Noncommuting second-shear transport: 1−Re U₁₁ = {loss:.7g}; '
          f'positive-form upper bound = {2*elapsed*energy:.7g}')


def spectral_jump():
    # Ground-state weights 1/n yield sine jump pi/2. Stable evaluation
    # uses pi*coth(pi*p)/2 - 1/(2*p), the elementary resolvent sum.
    for cutoff in (32, 512, 8192):
        n = np.arange(cutoff, 2*cutoff, dtype=float)
        octave = np.sum(1/n)
        variance = (1+1/cutoff)/2
        response = np.pi/(2*np.tanh(np.pi*cutoff)) - 1/(2*cutoff)
        assert abs(octave-np.log(2)) < 1/cutoff
        assert abs(variance-.5) <= 1/cutoff
        assert abs(response-np.pi/2) <= 1/cutoff
    print(f"Spectral jump check, octave mass {octave:.7f}, "
          f"scaled derivative variance {variance:.7f}, Abel response {response:.7f}")


if __name__ == '__main__':
    weyl_change_of_coordinates()
    ordered_transport()
    spectral_jump()
