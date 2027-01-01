# Can causality fix the reference-clock gains?

For the four-parameter exchange in §144, the absence of instantaneous
work between separated compact probes selects
\(\alpha=c=1/4,\ \beta=1,\ \gamma=1/2\) in TT units. The proof only
uses rotations, the TT dispersion and the specified way the reference
clocks couple to the sources. Common propagation speeds of the
microscopic reference clocks impose a different relation. Passivity
alone leaves all four coefficients free. Locality selections for
leading spin-two exchange have precedents; the calculation below
tests the particular clock Hamiltonian and its finite-stiffness limit.
[Reference-clock model](TENSOR_PACKET_SELF_GRAVITY.md#144-completing-the-conserved-source-pole-with-reference-clocks)
· [Hertzberg, Litterer and Sandora, *Symmetries from Locality II*](https://doi.org/10.1103/PhysRevD.102.025023).

## A compact conserved work probe

A compactly supported smooth symmetric tensor \(Q_{ij}(t,x)\) gives
a conserved source by taking two derivatives, with the Fourier convention
\[
 \rho=k^tQ k,\qquad j=\omega Qk,\qquad S=\omega^2Q .
\]
These source components have the same spacetime support as the probe
up to taking its closure. They obey both conservation equations
identically, and the total modulated energy is zero. In particular,
one may take \(Q\) to be a fixed real matrix times an arbitrary scalar
test function. Bilinear responses follow by polarization. With the
metric source convention this work can also be expressed, by integration
by parts, as a coupling to the linearized tidal curvature \(R_{0i0j}\).
The criterion here applies to the *complete work response*, including
its direct contacts when two spacelike-separated probes are switched
on over overlapping time windows.

In the noncompact reference links these charges admit a local
preparation. With \(D=-\operatorname{div}\), put
\(F^0_i=\partial_jQ_{ij}\) and \(F_i^a=-\partial_tQ_{ia}\).
Then \(D F^0=\rho,\ D F^a=j_a,\ \dot F_i^0=j_i,\ \dot F_i^a=S_{ia}\).
The corresponding compatible gradients and divergences give the
finite-difference version on a staggered graph. The local flux
translation \(U_F(t)=\exp(i\sum_{i,\mu}A_i^\mu F_i^\mu(t))\) maps
the source-free Gauss sector to the required source sector, since
\(U_F^\dagger f U_F=f+F\). The transported Schrödinger Hamiltonian
has the term \(-iU_F^\dagger\dot U_F=A\cdot\dot F\), which cancels
the stipulated work \(-A\cdot J\). The remaining flux terms are the
original local Hamiltonian evaluated at \(f+F\); the site clock still
has its prescribed \(-\gamma\phi(\rho+\operatorname{tr}S)\) work.
No inverse Laplacian is used to prepare this charge pattern. This
construction concerns external neutral controls on noncompact links.

Write \(k_0=|k|\), \(n=k/k_0\), \(R=n^tQn,\ V=n^tQ^2n,\ s=\operatorname{tr}Q\),
and \(H=\operatorname{tr}(Q^2)-s^2/2\). The transverse traceless
projection has squared norm
\[
 A=\|\Pi^{TT}_n Q\|^2=H-2V+sR+R^2/2.
\]
The TT wave piece in the work functional is \(\omega^4A/(2(k_0^2-\omega^2))\).
Polynomial division leaves the propagating part
\(k_0^4 A/(2(k_0^2-\omega^2))\) and the contact
\(-(\omega^2+k_0^2)A/2\). The retarded prescription is understood.
Here \(k_0^4 A\) is a spatial polynomial, so the propagating term is a
local derivative of the retarded scalar wave and has support in its cone.

Substitution into (144.1) gives an additional contact
\[
 \omega^2[cR^2-\beta V+\gamma sR]+k_0^2(\gamma-\alpha)R^2 .
\]
The coefficient of \(\omega^2\) in the total work is therefore
\[
 -H/2+(1-\beta)V+(\gamma-1/2)sR+(c-1/4)R^2 .
\]
In time this coefficient multiplies a derivative of the delta
distribution. A finite propagation cone requires its spatial support
to be at coincidence. A distribution supported at a point has a
polynomial Fourier transform. This coefficient is homogeneous of
degree zero in \(k\), so it must be independent of direction.
Take \(Q=\operatorname{diag}(1,-1,0)\) and compare \(n=e_z\) with
\((e_x+e_y)/\sqrt2\), then with \(e_x\). The first comparison fixes
\(\beta=1\); the second fixes \(c=1/4\). With \(Q=\operatorname{diag}(1,0,0)\),
comparison of \(e_x\) and \(e_z\) then fixes \(\gamma=1/2\).

The remaining time-delta term has only one spatially nonpolynomial
part, \((\gamma-\alpha-1/4)(k^tQk)^2/k_0^2\). For example \(k_x^4/k_0^2\)
is not a polynomial. This fixes \(\alpha=1/4\). Conversely these gains
make every contact spatially local, so the compact quadrupole work
indeed has support in the wave cone. The argument neither presupposes
a boost transformation law nor uses an Einstein numerator to fix the
unknowns. Adding local work contacts leaves the selection intact;
additional independent long-range sectors would require a new calculation.

## What the reference vacuum can establish

At finite positive \(b,\lambda\), the scalar and link speeds squared
in (144.1) and its finite-stiffness corrections are
\[
 \frac{\lambda}{2c},\qquad 2b(\alpha+\lambda/2),\qquad 2b\beta .
\]
Setting all three to the unit TT speed gives
\(\lambda=2c,\ \beta=\alpha+c\), and no equation for \(\gamma\).
At the causally selected gains \(\beta-\alpha-c=1/2\). At fixed
positive gains the stiff limit instead sends auxiliary speeds to
infinity. The site clock couples to a transverse pressure perturbation
even at \(\rho=j=0\), so its extra finite-stiffness pole can be probed.

There is a more direct obstruction in the full finite-stiffness
exchange specified by §144. Divide its exact rational response at
fixed \(k\ne0\) in powers of \(\omega^2\). The leading coefficient
from the reference-clock system alone is the sum
\[
 \underbrace{cR^2-\beta V+\gamma sR}_{\rm locked\ expression}
 -\underbrace{(cR^2+\gamma sR+\gamma^2s^2/(4c))}_{\rm scalar\ correction}
 -\underbrace{\beta(\operatorname{tr}(Q^2)-V)}_{\rm spatial\ links}
 =-\beta\operatorname{tr}(Q^2)-\gamma^2s^2/(4c).
\]
The temporal transverse link starts at lower order. All directional
terms have canceled for this subsystem at any finite positive gains.
The separately projected TT wave contributes \(-A/2\) to the same
coefficient. For \(Q=\operatorname{diag}(1,-1,0)\) it differs by
\(-3/4\) between \(n=e_z\) and \(n=e_x\), independently of all finite
positive gains. The proper retarded fractions after division contain
no competing second derivative of a time delta. Thus in its continuum
wave description, the combined finite-stiffness work already has an
instantaneous term between spatially separated compact controls.
Taking the stiff limit first changes this coefficient. The conclusion
is about this specified coupling to the projected wave and reference
registers, including their direct source work.
[Exact symbolic contact and velocity tests](scripts/tensor_origin_clock_causality.py).

The different stiff-limit gains have identical propagating parts in this
experiment. Their differences are instantaneous. Measuring the vacuum
noise spectrum or the work with strictly disjoint time windows therefore
cannot calibrate those coefficients. A uniformly local microscopic
response for the specified source and readout would be sufficient.
For example, a lattice commutator estimate with a bounded physical
propagation velocity, exponentially vanishing tails as the lattice is
refined, polynomially bounded probe normalizations and local direct
contacts would pass causal support to a distributional limit. The
two-helicity wave and the independent reference-clock sector in §144
have yet to realize these hypotheses as a single microscopic vacuum.

## A bounded-speed auxiliary leaves a time-dependent signal

An additional attractive density channel would have to supply the missing static force in the [signed spin-row test](MOBILE_STRESS_IMPROVEMENT.md). One can test an independent passive clock without assigning its coupling strength. On any fixed spatial momentum ray put \(x=k^2\), or \(x=4\sin^2(ak/2)/a^2\) for a centered lattice spring. Consider any finite number of coupled harmonic coordinates with positive inertia \(M\), restoring matrix \(K_0+xB>0\) at \(x>0\), \(K_0,B\ge0\), and an \(x\)-independent position drive \(g\rho\). The matrices need not commute. Let \(B\le v^2 M\) with \(v\) uniform in the cutoff. This is a bound on the principal wave speeds for this position Hamiltonian. At imaginary frequency \(i\sqrt y\) the Laplace-transformed retarded response is
\[
                \chi(x,y)=g^\dagger(K_0+xB+yM)^{-1}g.
\]
For every step \(s>0\),
\[
   \chi(x,0)-\chi(x,v^2s)\ \ge\
   \chi(x,0)-\chi(x+s,0)\ \ge 0 .
\]
Indeed \(K_0+xB+v^2sM\ge K_0+(x+s)B\ge K_0+xB\), and inversion reverses the order of positive matrices. A common frequency- and momentum-independent source contact cancels in both differences, even if its coefficient diverges. The comparison involves two nonzero wave numbers and one Laplace transform, so it can be checked without preparing a strictly constant source.

Suppose the static response after such a contact has the positive pole \(C/x+o(1/x)\). Setting \(s=x\) forces a change of at least \(C/(2x)+o(1/x)\) between zero frequency and \(i v\sqrt{x}\). Thus a clock in this class cannot supply that pole as an instantaneous response with bounded wave speed. For a regulator family this conclusion follows at fixed positive \(x\) wherever the subtracted differences converge, followed by \(x\downarrow0\). The same deduction holds along a simultaneous scaling with the stated static asymptotics at both \(x\) and \(2x\).

There is a quantitative statement about the actual excitations when the *unsubtracted* oscillator response has that pole with only subleading background. Let \(\omega_j^2\) be the eigenvalues of \(M^{-1/2}(K_0+xB)M^{-1/2}\) and normalize the static modal weights \(w_j=|\langle j,M^{-1/2}g\rangle|^2/\omega_j^2\) to sum to one. The fractional time-dependent change is \(\sum_j w_j v^2x/(\omega_j^2+v^2x)\). The preceding test puts it above \(1/2+o(1)\). Modes with \(\omega_j>\sqrt3\,v\sqrt x\) contribute less than \(1/4\) per unit weight. It follows that
\[
       \liminf_{x\downarrow0}\sum_{\omega_j\le\sqrt3\,v\sqrt x} w_j
                                      \ \ge\ \tfrac13 .
\]
This concerns a probe of the scalar position port. Conservative tensor sources can have several correlated couplings and direct work terms. Projected gauge constraints, frequency-dependent vertices, and regulator-dependent derivative contacts call for a separate measurement of their combined response.

For example \(\chi=(Bk^2+\kappa^{-1}+y/\kappa^2)^{-1}\) gives a finite static attraction in the stiff limit and tends to the same value at every fixed imaginary frequency. Its speed \(\sqrt B\,\kappa\) diverges. With inertia fixed at one the same static response survives, but the extra pole has gap \(\kappa^{-1/2}\) and remains dynamically visible. At \(B=1,\ k=\sqrt y=0.31,\ \kappa=512\) the two responses divided by their common static value are about \(1.0000\) and \(0.5050\). The checker also uses three coupled noncommuting matrices and computes the positive spectral weights independently of the two inverse-response measurements. [Executable speed and spectral-weight tests](scripts/tensor_clock_speed_weight.py)
