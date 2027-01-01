# A spatial translation charge tested on the interacting vacuum

A strictly finite-range scalar Hamiltonian can recover the matter charge required by a soft spin-two Ward identity. The estimate below acts on the actual interacting ground state and on every state in a fixed excitation-energy band. Its error per square root of volume vanishes faster than any fixed power of lattice spacing. Coupling strength need not be perturbative. The same construction has a uniform matter gap: its spectrum supplies no massless graviton. This distinguishes obtaining the matter charge from obtaining the field that gauges it.

## Hamiltonian and the choice of regulator

Use a periodic cubic lattice of spacing \(a\), physical volume \(V\), fixed bare mass \(m>0\), real scalar canonical coordinates, and energy units with \(c=\hbar=1\). The free squared frequency is
\[
 E_R(p)^2=m^2+a^{-2}\sum_i s_R(ap_i),\qquad
 s_R(x)=2\int_0^x f_R(u)du,\qquad
 f_R'(x)=1-\frac{4^R}{\binom{2R}{R}}\sin^{2R}(x/2),\quad f_R(0)=0.
\]
Here \(s_R,f_R\) are range-\(R\) trigonometric polynomials and the free group speed is at most one. The spatial charge is \(Q_i=\sum_p d_i(p)n_p\) with \(d_i=f_R(ap_i)/a=E_R\partial_i E_R\). The relation to a candidate gravitational pole and the exactly resonant finite-lattice counterexample for an ordinary onsite interaction are derived in the [elastic collision test](LATTICE_SOFT_GRAVITON_COLLISIONS.md).

Choose a separate, real, finite spatial stencil for the interaction:
\[
 X_L(p)=\prod_j B_L(\sin^2(ap_j/2)),\quad
 B_L(s)=\sum_{b=0}^{\lfloor L/8\rfloor}\binom Lb s^b(1-s)^{L-b},\qquad
 H=H_0+\frac{\lambda a^3}{4!}\sum_x (X_L\phi)_x^4,\quad \lambda\ge0.
\]
The quartic is an ordinary positive multiplication operator. Its stencil samples within \(L\) lattice sites in each direction; each Hamiltonian term's diameter is \(O(L)\). Take \(L=R=\lceil\log^2(1/(am))\rceil\) for small \(am\). Both proper ranges shrink. At fixed low momentum \(X_L\to1\). This is a physical choice of microscopic interaction, changing the short-distance vertex. A mass-subtracted, normal-ordered quartic with a negative quadratic term would require a separate convexity check.

## Why even high-momentum collisions have small charge defect

For an ordered quartet of Fourier coordinates, write \(\theta_j=ap_j\) with \(\sum_j\theta_j=0\pmod{2\pi}\). Signs in a particle process can be absorbed into these signed momenta. The dimensionless coefficient of the quartic commutator contains
\[
 K_i(\theta_1,\ldots,\theta_4)
  =\Big(\sum_j f_R(\theta_{j,i})\Big)\prod_j X_L(\theta_j/a).
\]
If every component on every leg has magnitude \(\le\pi/3\), the momentum sum is zero without folding and \(|x-f_R(x)|\le C\sqrt R\,4^{-R}\) on this interval. Otherwise at least one binomial parameter is \(s\ge1/4\), so its binomial lower-tail probability \(B_L(s)\le\exp(-L/32)\). The other factors are at most one. Since \(|f_R|\le\pi\) on the zone, there are constants \(C,c>0\) independent of volume and spacing for which \(\sup|K_i|\le C e^{-cL}\) when \(L=R\). At any finite range small ordinary collisions can still have a nonzero defect. The uniform estimate also controls modes near the zone edge which would invalidate a low-momentum Taylor bound in a sharp-time vacuum calculation.

## A bound at arbitrary positive quartic coupling

In orthonormal real oscillator coordinates \(q_x=a^{3/2}\phi_x\), let \(\Omega\) be the positive matrix of free frequencies, so \(\Omega\ge mI\). The potential is \(q^t\Omega^2 q/2+U(q)\) with \(U\) convex and even. At finite volume and cutoff, the confining oscillator has a unique positive ground wavefunction \(\psi\). The density \(\mu=|\psi|^2dq\) satisfies
\[
 -\nabla^2\log|\psi|^2\ \ge\ 2\Omega .
\]
For a derivation, remove the harmonic ground Gaussian from imaginary-time evolution starting on that Gaussian. The remaining function at time \(t\) is an Ornstein–Uhlenbeck path expectation of \(\exp(-\int_0^t U(X_s)ds)\). At discrete times each \(X_s\) is affine in its initial point and the Gaussian increments. The integrand times the Gaussian increment density is jointly log-concave. Marginalization preserves log-concavity. Passing to continuous time and then the ground-state limit shows that \(\psi(q)e^{q^t\Omega q/2}\) is log-concave. The Gaussian comparison gives the displayed inequality. In particular, with \(C_0=(2\Omega)^{-1}\),
\[
 \operatorname{Var}_\mu(F)\le \int |C_0^{1/2}\nabla F|^2 d\mu.
\]
The ground-transformed Hamiltonian has Dirichlet form \(\tfrac12\int|\nabla F|^2d\mu\). Its excitation gap is consequently at least \(m\), uniformly in the number of sites and \(\lambda\). [Brascamp and Lieb on log-concave marginals and diffusion](https://doi.org/10.1016/0022-1236(76)90004-5)

The real multiplication operator \(D=i[H,Q_i]\) is quartic. In unitarily normalized Fourier coordinates its symmetric fourth derivative has modulus \(\lambda |K_i|/(aV)\) on momentum-conserving quartets and zero elsewhere. The mean of \(D\) vanishes by spatial inversion, and its first and third derivatives have zero mean by field sign symmetry. Its **mean Hessian** also vanishes exactly. Translation invariance pairs the two undifferentiated momenta as \(p,-p\). The other two momenta then pair as \(k,-k\), and \(K_i(k,-k,p,-p)=0\) by oddness, including at self-inverse zone momenta. This step does not use Gaussian factorization of the interacting vacuum.

Apply the variance comparison successively to the polynomial and its centered first three derivative tensors. This gives
\[
 \|D\psi\|^2\le
 \big\|(C_0^{1/2})^{\otimes4}\nabla^4D\big\|_F^2
 \le C\lambda^2 V m^{-4}a^{-11} e^{-2cL}.
\]
The last bound uses \(C_0\le(2m)^{-1}I\) and exactly \((V/a^3)^3\) ordered quartets. A direct expansion of fourth moments would lose this volume scaling. Since \(\langle Q_i\rangle=0\) by inversion, the uniform gap yields \(\|Q_i\psi\|\le\|D\psi\|/m\). The zero-frequency susceptibility of this uniform source per volume is bounded by \(2\|D\psi\|^2/(Vm^3)\); its symmetric frequency-subtracted inertia is bounded by \(2\|D\psi\|^2/(Vm^5)\), by inserting the exact excited spectrum.

There is an extension to the actual interacting spectral projection \(P_E=\mathbf1_{[0,E]}(H-E_0)\). In coordinates whitened by \(C_0\), for any centered tensor-valued polynomial \(G\), apply the variance bound to \(|G|^2\) and componentwise to \(G\). For \(x=\|G\|_4^2\), \(y=\|\nabla G\|_4^2\) this gives \(x^2\le4xy+y^2\). Four iterations bound \(\|D\|_{L^4(\mu)}\) by \((2+\sqrt5)^2\|(C_0^{1/2})^{\otimes4}\nabla^4D\|_F\). The ground-transformed heat semigroup maps \(L^2(\mu)\) contractively into \(L^4(\mu)\) at \(t=\log(3)/(2m)\) by the log-Sobolev inequality for a diffusion of curvature at least \(m\). [Bakry and Émery](https://www.numdam.org/item/SPS_1985__19__177_0/) Thus any unit vector \(\chi\) in the band satisfies \(\|\chi/\psi\|_{L^4(\mu)}\le3^{E/(2m)}\), obtained by applying that semigroup to backwards evolution within the bounded band. Hölder yields
\[
 \boxed{\displaystyle
 \frac{\|[H,Q_i]P_E\|}{\sqrt V}
 \le C\,3^{E/(2m)}\lambda m^{-2}a^{-11/2} e^{-cL}.}
\]
The norm includes transitions out of the band. The same bound times \(|t|\) controls the drift of \(Q_i\) under the true interacting dynamics on the band. For \(L\) as chosen above, these per-\(\sqrt V\) bounds vanish faster than every fixed power, even over time intervals growing as a fixed power of \(1/a\). A finite-volume norm tending to zero and a bound per square root of volume are distinct statements.

The calculation identifies an approximately conserved **global** matter charge with the soft-leg value on the free dispersion and the usual action on low-momentum field modes. It does not compute the interacting quasiparticle pole, a local symmetric spacetime stress tensor, or the algebra of normal deformations. In particular, fixed positive bare mass and convexity control the spectrum from below; they do not prove a finite physical mass and nontrivial scattering in a continuum limit. The regulator windows and the bare Hamiltonian were specified as inputs. [Kernel scan and interacting oscillator check](scripts/tensor_filtered_interacting_momentum.py) · [Why a uniformly convex vacuum cannot have a massless tensor excitation](CONVEX_MATTER_POLE_BOUND.md)

A filter built from the scalar dispersion supports a local symmetric momentum flux. For both regulator choices the canonical scalar has a calculable free-field mass at a specified scaling of the coupling. [Spatial momentum transport](LOCAL_VACUUM_SPATIAL_STRESS.md) · [Physical mass and scattering](FILTERED_SCALAR_PHYSICAL_MASS.md) · [Unfiltered virtual-state test](SOFT_CHARGE_VACUUM_SPECTRUM.md)
