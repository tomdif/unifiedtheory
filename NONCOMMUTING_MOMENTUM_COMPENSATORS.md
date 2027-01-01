# Spatial momentum sources, compensating frames and dynamical vector exchange

## Why independent site gauge actions still exclude the charged beams

Use the central-difference site momentum \(p_j(x)\) of §205. On a cubic
torus with sides at least five let \(e_{xy}=|x\rangle\langle y|-|y\rangle
\langle x|\). Apart from an overall imaginary factor of magnitude \(1/(4h)\),
\(p_a(x)\) is \(A_a(x)=e_{x,x+a}+e_{x-a,x}\). For distinct positive
coordinate directions \(a,b\) set \(y=x+a+b\). The two stars \(A_a(x)\)
and \(A_b(y)\) meet in precisely the point \(x+a\), and
\[
 [A_a(x),A_b(y)]=e_{x,y},\qquad
 \sum_x e_{x,x+a+b}^\dagger e_{x,x+a+b}=2I.
\]
If the compensators are an independent tensor factor with commuting
actions at distinct vertices, imposing the two Gauss equalities on
a vector forces their matter commutator to annihilate it. The displayed
square eliminates every physical one-particle state, including internal
spin spectators. This applies to a direct product of site gauge groups
even when *each site group is non-Abelian*. In standard link gauge
theory the commuting left and right endpoint actions realize just such
a product. It is the overlap of the proposed matter momentum charges
which violates this requirement. Ordinary on-site internal color charges
obey the different-site commutation rule.

If all side lengths are odd, the momenta generate the whole
\(\mathfrak{so}(V)\), where \(V\) is the number of sites. Indeed the
alternating sum of \(A_a(x-ra)\) over a closed line is \(2e_{x,x+a}\).
Commutators along paths generate all \(e_{xy}\). In Fock space the
Lie-algebra elements whose second quantizations kill a constrained
vector form an ideal: if \(d\Gamma(B)\Psi=0\), then
\(d\Gamma(B)d\Gamma(A_a(x))\Psi\) vanishes by replacing the rightmost
charge by its commuting compensator. The ideal contains \(e_{x,y}\)
above. Simplicity of \(\mathfrak{so}(V)\), \(V\ge5\), forces the entire
algebra into it. Only matter singlets can survive this construction.
[Finite integer-matrix checks](scripts/tensor_site_rotation_frame.py).

## What the single global frame can transmit

Take normalized Haar measure on \(G=SO(V)\), with matter representation
\(U\). The isometry \(J\psi(g)=U(g)\psi\) solves left equivariance
exactly. For the left-invariant vector field \(X_A f(g)=
\partial_t f(g\exp(tA))|_0\), one has \(X_A J=JdU(A)\).
Consequently, a positive quadratic electric energy in these
invariant vector fields induces that *same* quadratic form in the
Hermitian matter generators. There is no additional distance kernel
from averaging the frame.

* The isotropic Casimir on one fundamental particle is \((V-1)I\)
  for generators \(i e_{xy}\). The two-particle cross operator before
  the common factor of two is \(\sum_{x<y} i e_{xy}\otimes i e_{xy}
  =\mathrm{Swap}-|\mathbb I\rangle\langle\mathbb I|\), where
  \(\mathbb I=\sum_x|x,x\rangle\). Its expectation vanishes for
  packets with disjoint spatial supports.
* For the finite-range choice \(\tfrac12\sum_{xj}d\Gamma(p_j(x))^2\),
  distinct-flavor product beams have cross energy exactly
  \(\sum_{xj}\langle p_j(x)\rangle_A\langle p_j(x)\rangle_B\).
  This is a contact between the measured currents. The one-particle
  squares have dispersion
  \(\sum_xp_j(x)^2=(I+2\sin^2(k_jh))/(8h^2)\) in the Fourier basis.
* A positive momentum Coulomb term can be specified by a different
  inertia. On an odd torus restrict body velocities to
  \(g^{-1}\dot g=\sum v_{xj}\,ip_j(x)\), and assign kinetic Lagrangian
  \(\frac12\sum_j(v_j,(-\Delta+m^2)v_j)\). These velocity coordinates
  are independent by the line inversion above. The Legendre dual on
  this distribution has cometric \((-\Delta+m^2)^{-1}\). Its Haar
  divergence-form quantum kinetic energy compresses exactly to
  \(\frac12\sum_{j,xy}G_{xy}d\Gamma(p_j(x))d\Gamma(p_j(y))\).
  The real symmetric \(G\) fixes operator ordering and ensures
  positivity. At \(m=0\) omit the constant velocity directions. This
  selects the mean-zero Green function, equivalently a uniform
  neutralizing background for charged packets. The even-side numerical
  experiment below directly tests this reduced quadratic form; the
  velocity-coordinate derivation uses odd sides and needs no further
  global frame dynamics.

The cross energy is now \(\sum_j(j_{A,j},G j_{B,j})\).
In 3D at distances large compared with fixed packet widths and small
compared with the box, its leading term is
\(\mathbf P_A\cdot\mathbf P_B/(4\pi r)\) in unit-spacing conventions.
This follows from the Fourier symbol \(1/[4\sum\sin^2(k_j/2)]\), with
packet form factors tending to their total momenta at \(k=0\).
Taking the thermodynamic limit first removes the finite-box constant.
For positive-band Weyl beams use a smooth spectral packet supported
away from the Weyl nodes and apply the exact positive-band projector.
Its spatial current decreases faster than any inverse power; the
contact between far packets has the same rapid decay. Time reversal
of one beam reverses its exact local momentum. The cross energy may be
read as the difference between two independent added beams and their
separate energies, which also cancels the backgrounds of independent
filled seas. It is an instantaneous energy expectation of prepared
packets.

On a \(96^3\) periodic grid a positive-band beam has total momentum
\((0.84172,0,0)\), with contact at separation 24 only \(1.03\times10^{-5}\)
of its zero-separation value. The Coulomb difference between separations
12 and 24 is 0.96983 times its infinite-volume inverse-distance leading
term. It comes from the chosen gradient inertia. The Casimir and
finite-range choices do not produce this term.

There is a locality cost even before counting frame coordinates.
In the fundamental sector the Haar-reduced bare matter density of
\(J\psi\) is \(I/V\) for every input beam. A covariant site detector
in the full frame Hilbert space is multiplication by
\(O_x(g)=g|x\rangle\langle x|g^T\). For an arbitrarily distant site
\(a\), choose a rotation sending \(x\) to \((|x\rangle+|a\rangle)/\sqrt2\).
Then \(\|[O_x(g),n_a]\|=1/2\). By continuity and full Haar support
the norm of the multiplication-operator commutator is at least \(1/2\).
Every observable supported near \(x\) in the original spatial tensor
factorization commutes with \(n_a\), so its norm error approximating
this detector is at least \(1/4\), uniformly in distance. This argument
concerns the full reference Hilbert space and the original site
factorization; it leaves encoded or relational notions of locality open.

## Finite-stiffness model at nonzero frequency

There is also a construction without exact frame equivariance. Let \(A,E\)
be canonical link variables, \(D E=\operatorname{div}E\), and start from
\[
 H_L=\tfrac12[g^2\|E\|^2+\Lambda\|DE-\lambda\rho\|^2
                              +\Omega_0^2\|A\|^2].
\]
Put \(m^2=g^2/\Lambda,\ c^2=\Omega_0^2\Lambda\), and
\(\hat q_j=2\sin(q_j h/2)/h\) in the bond-centered convention.
For a prescribed density Fourier component, the contact and the
longitudinal oscillator give the retarded kernel
\[
 K_{\rho\rho}=
 \lambda^2g^2
 \frac{1-(\omega+i0)^2/(c^2m^2)}
      {\hat q^2+m^2-(\omega+i0)^2/c^2}.
\]
Indeed the longitudinal electric oscillator obeys
\(\ddot E_L+c^2(\hat q^2+m^2)E_L=\Omega_0^2\Lambda\lambda D_L^*\rho\).
The density-only kernel has a zero at \(|\omega|=cm\) for every nonzero
\(\hat q\). A massless propagator with constant numerator at fixed
finite speed cannot result from this density coupling on the full wave
regime. The transverse oscillators of this initial Hamiltonian have
frequency \(cm\), independent of momentum.

One local completion at tree level adds
\(c^2\|\operatorname{curl} A\|^2/(2g^2)+\lambda A\cdot j\).
Here \([A,E]=i\), \(D=+\operatorname{div}\), and
\(\dot\rho+\operatorname{div}j=0\). These sign conventions give the
auxiliary-potential Lagrangian
\[
 \frac{|\dot A+\nabla\phi|^2-c^2(|\operatorname{curl}A|^2+m^2|A|^2)
                     +m^2\phi^2}{2g^2}
        +\lambda(\phi\rho-A\cdot j).
\]
The relative sign of the two source terms follows from continuity.
Inverting the quadratic form gives, writing \(D_R=\hat q^2+m^2-
(\omega+i0)^2/c^2\), the exchange between two sources at real transfer
away from the poles
\[
 \frac{\lambda^2g^2}{D_R}\left[
 \rho_A^*\rho_B-\frac{j_A^*\cdot j_B}{c^2}
 -\frac{(\omega\rho_A-\hat q\cdot j_A)^*
          (\omega\rho_B-\hat q\cdot j_B)}{c^2m^2}\right].
\]
For example, the \(\phi,A_L\) block before division by \(g^2\) is
\(\bigl(\begin{smallmatrix}\hat q^2+m^2&-\omega|\hat q|\\
-\omega|\hat q|&\omega^2-c^2m^2\end{smallmatrix}\bigr)\), and each
transverse inverse block is \(-1/(c^2D_R)\). Thus all three massive
polarizations have the same dispersion, and the last term drops between
conserved sources. This is the usual massive-vector exchange, now with
the source supplied by a particular microscopic Weyl lattice.

For \(h(k)=\sum_a \sigma_a d_a(k)\), \(d_a(k)=\sin(k_a h)/h\), the
actual local momentum vertex \(\rho_i=p_i\) and its flow are
\[
 p_i(k',k)=\tfrac12(d_i(k')+d_i(k))\,I,\quad
 j_{ai}(k',k)=\tfrac12(d_i(k')+d_i(k))
             \sigma_a\cos((k'_a+k_a)h/2).
\]
These are finite-range real-space vertices in the site- and
bond-centered conventions respectively. They obey the **operator**
identity \(h(k')p_i-p_i h(k)=\sum_a\hat q_a j_{ai}(k',k)\) for
\(q=k'-k\). Hence for actual on-shell free Weyl band transitions the
dangerous \(1/m^2\) numerator vanishes. The cancellation applies at
second order in the mediator coupling, with no requirement that
different momentum densities commute.

On two distinct positive-band Weyl beam transitions sharing nonzero
energy transfer, the magnitude of the uncompleted interaction grows
from 0.4313 to 400.89 as \(m=.4\) decreases to .012, while the conserved
completion changes from 0.4920 to 1.9156. Direct inversion and the
conserved expression agree within \(2.7\times10^{-15}\).
Independent free-band tests include interband transitions.
[Transfer-frequency checks](scripts/tensor_compensator_dynamic_exchange.py).

For narrow massless carriers, a copy for each spatial momentum index
provides a numerator proportional to \(\mathbf p_A\cdot\mathbf p_B
(1-\mathbf v_A\cdot\mathbf v_B/c^2)\). It vanishes for perpendicular
beams even though the contraction of their full traceless
stress tensors in spin-two exchange is nonzero. There is no derivation
here of an energy-index contribution with the required normalization,
or of nonlinear, interacting conservation including the mediator
stress. The simple static density penalty alone leaves both the curl
term and the required finite-range current coupling unspecified.

## A finite beam test that excludes the healthy scalar and vector ports together

Suppose a putative long-range exchange arises only from positive-norm
scalar and conserved vector wave modes with a common limiting light
speed. Normalize the speed to one, remove the transfer pole and divide
out the two beam energies. Use distinguishable beam labels with the same
universal couplings, so only the direct transfer is tested. At leading
order in small transfer write the scalar and vector charges of a ray
in direction \(n\) as \(s(n)\) and \(q(n)\), respectively. They can
take values in real inner-product spaces of species and polarizations.
The positive kinetic residues give
\[
 F(n,m)=-\langle s(n),s(m)\rangle+
             (1-n\cdot m)\langle q(n),q(m)\rangle.
\]
Healthy scalar exchange is attractive between like static sources;
the vector time-current exchange has the opposite sign. The spatial
current of each ray is \(n\,q(n)\): expand the on-shell continuity
identity at arbitrary small spatial transfer, using the differentiable
dispersion and a vertex continuous at zero transfer. Spin improvements
proportional to the transfer vanish in this limit. The result assumes
finite, continuous charges and omits independently instantaneous poles.

Einstein's attractive traceless-source result would require
\(-\kappa(1-n\cdot m)^2\) with \(\kappa>0\). At \(m=n\) all scalar
charge norms must vanish. Divide the remaining identity by \(1-n\cdot m\)
and take \(m\to n\); continuity then forces every vector norm to vanish.
Thus combining arbitrary numbers of these smooth scalar and vector
ports cannot yield the nonzero double collinear zero of spin-two
exchange. Merely adjusting their gains cannot resolve this discrepancy.

For the actual vector sources that are linear combinations of energy
and spatial momenta one can test the obstruction without taking a
near-collinear limit. Write \(q(n)=q_0+Qn\) and sample the six directions
\(n=\pm e_i\). Let the perpendicular average range over the 24 ordered
orthogonal pairs, and the parallel average over the six identical pairs.
Opposite signs occur equally at fixed perpendicular axes. Therefore
\[
 \overline F_{\perp}-\overline F_{\parallel}
 =\|q_0\|^2+
   \tfrac12\,\operatorname{mean}_{n\perp m}\|s(n)-s(m)\|^2
 \ge0 .
\]
This holds for arbitrary scalar charges, including anisotropic
ones. The Einstein difference is \(-\kappa\), so the supremum error
in the residue on this finite test is at least \(\kappa/2\). This
bound covers conserved-vector completions and healthy propagating
scalars under the stated assumptions. Instantaneous constraint
terms of a tensor theory, separate characteristic speeds, nonlocal
singular vertices or an additional physical helicity-two pole require
a different analysis.
