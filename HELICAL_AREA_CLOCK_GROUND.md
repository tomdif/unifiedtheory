# A stationary ground that carries the compact helical wave

A positive hopping Hamiltonian can select a whole Hilbert space of helical wave histories in its exact ground space. Its sites record transverse area, radial shear, and, optionally, longitudinal log length. The conditional shear propagates, and a phase derivative of that same ground measures the changing proper volume. The hopping prescription is new physical input for the clock. This construction has one independent normal constraint after spatial symmetry reduction.

## Obtaining the local rows from a signed generator

Start with the commuting classical, two-derivative, infinite-gap generator obtained after the momentum detector has relaxed. In the compact single-wave family let \(u=\log A\), \(\rho=\log B\), \(\ell=u+\rho\), and \(x=u-2\ell/3\). Multiply the normal generator by the positive factor \(2a e^\ell\). The momentum part \(p_x^2/3-3p_\ell^2/4\) becomes \(-p_u p_\rho+p_\rho^2/4\) by the canonical coordinate change. Write \(k=-p_\rho>0\) and let \(k_z\) be the fixed twist of the spatial wave. The measured mass shell in this sector is
\[
 k p_u+k^2/4+B(u)=0,\qquad
 B(u)=p_r^2+4a^2 k_z^2e^{2u}\sinh^2 r .
\]
Here \(r\) is the signed classical radial shape (or radius with the corresponding polar angle). The spatial translation constraint removes the angular momentum. For the radial quantum register choose the positive hyperbolic radial Laplacian in measure \(\sinh r\,dr\) with a regular origin; on a finite interval this is a positive nearest-neighbor matrix. This is an ordering and regulator choice in the reduced theory. Quantizing after reduction need not commute with reducing the full microscopic theory. [Detector and compact wave](LOCAL_VOLUME_MOMENTUM_CONSTRAINT.md) · [Continuum area-clock fiber](INTRINSIC_TORUS_WAVE_CLOCK.md)

Take a finite open interval of equally spaced log areas \(u_j\), \(0\le j\le J\), with step \(d\). For every edge and every radial output site make a physical transition whose incoming amplitude is the corresponding component of
\[
 T_j\Psi=k(\Psi_{j+1}-\Psi_j)
  +\frac{i d}{2\hbar}\big[k^2/4+B(u_{j+1/2})\big](\Psi_{j+1}+\Psi_j).
\]
The first term is an antisymmetric hop along the clock and the second adds the midpoint energy on both ends. They give the centered, time-symmetric difference of the measured wave equation. The physical Hamiltonian is \(H_{\rm prep}=\sum_j T_j^\dagger n_j T_j\), with arbitrary strictly positive edge weights \(n_j\). It is a finite-range positive hopping matrix on the combined registers. There is no inverse, exponential, or spectral square root in its microscopic entries. If longitudinal log length is retained, \(k\) and \(k^2\) may themselves be local first and second derivative operators, consistently using the square of the chosen first derivative. We use a conserved positive momentum interval separated from zero. At \(k=0\) these rows admit a spurious alternating history, so no claim at zero momentum follows.

## Ground space, gap, and relational motion

At any fixed \(k>0\) put \(H_j=k/4+B(u_{j+1/2})/k\) and \(Z_j=dH_j/(2\hbar)\). Every edge equation is equivalent to the unitary update \(\Psi_{j+1}=U_j\Psi_j\), where \(U_j=(1+iZ_j)^{-1}(1-iZ_j)\). All choices of initial state extend uniquely, including coherent superpositions. A normalized ground for initial unit vector \(\psi\) has slices \((J+1)^{-1/2}U_{j-1}\cdots U_0\psi\). A radial register of dimension \(D\) therefore has exactly \(D\) ground states per nonzero momentum fiber independent of the positive weights. The conditional radial state on an area reading evolves and the probability of each clock reading is \(1/(J+1)\).

Since \((1+iZ_j)^\dagger(1+iZ_j)\ge I\), the parent is bounded below by a weighted path difference operator transported by the \(U_j\)'s. That operator has the same kernel. On the orthogonal complement the gap is at least \(4k^2(\min n_j)\sin^2[\pi/(2(J+1))]\) for scalar weights (or use their smallest eigenvalue). This is an actual finite-regulator stationary ground. The unscaled gap vanishes as the clock interval is extended to infinitely many readings. No normalizable uniform distribution on the full real time axis is claimed.

The longitudinal log length acts as \(-i\hbar\partial_k\) on smooth momentum packets in the interior of the selected interval. Its difference can also be read from neighboring fibers with fixed initial phases. Because \(\partial_kH_j=1/4-B(u_{j+1/2})/k^2\) commutes with \(H_j\),
\[
 i\hbar U_j^\dagger\partial_k U_j
       =d(1+Z_j^2)^{-1}\partial_kH_j .
\]
Consequently the conditional expected log-volume increment \(\Delta\langle\ell\rangle\) equals \(d[1-\langle(1+Z_j^2)^{-1}\partial_k H_j\rangle_j]\) with identical initial shape and phase convention. It is at least \(3d/4\). The right-hand side depends on the actual shear state. This backreaction and the shape probability are readings of the same joint stationary state. They do not require a difference of forces between two Ramsey arms.

An independently assembled example with 12 radial sites and ten area readings had exactly 12 zero modes. With rows normalized by \(k\), a nonuniform-weight gap of 0.05267 was measured and the selected history residual was \(2\times10^{-16}\). In the clock-refinement check the conditional \(\langle\sinh^2 r\rangle\) changed from 0.5080 to 0.4429. The log-volume change 1.07726071 obtained by phase differentiation matched the sum of the step responses. Halving the clock step twice reduced the error against a separately integrated Schrödinger equation by factors close to four. The radial cutoff and radial mesh were held fixed for this comparison. [Reproduce the ground spectrum, phase and wave motion](scripts/tensor_area_clock_ground.py)

The mass shell is supplied by an independently calibrated effective generator. Choosing the oriented clock transition and squaring its amplitude supplies the zero condition in this model. The open history construction does not establish that the unmodified spatial spin vacuum makes this choice. Its weights can be changed independently at different **area readings**. The helical sector has no independent normal advances at different spatial sites after symmetry reduction. Their compatibility and the emergence of spatial diffeomorphisms remain required for a 3+1-dimensional derivation.

## A square of two readings tests the missing spatial degrees of freedom

There is an exact way to test the simplest proposed extension. Give two sites independent clocks \(u,v\), let both act on the same measured radial state, and assign generators \(H(u)/2,H(v)/2\) so that synchronous infinitesimal advance has the single-clock rate. Advance each clock once around a square of readings. The two paths must give the same state for all four positive propagation penalties to have a common zero. In the reduced helical sector the surviving rigid spatial translation acts on the shape angle and leaves every radial state unchanged.

Let \(K=-\hbar^2(\partial_r^2+\coth r\,\partial_r)\), \(S=\sinh^2r\), and \(H(u)=k/4+[K+c e^{2u}S]/k\). The continuous two-time compatibility condition at unequal readings is proportional to
\[
 [H(u),H(v)]=\frac{c(e^{2v}-e^{2u})}{k^2}[K,S],
 \qquad [K,S]=-\hbar^2\big[2S'\partial_r+S''+\coth r\,S'\big].
\]
The only distributional solutions of the latter first-order equation on the open radial half-line are multiples of \((\sinh r\,S')^{-1/2}\). Their squared radial norm is proportional to \(\int dr/S'\), which diverges at the origin. No nonzero normalizable shape solves this two-time condition on an open set of unequal readings. The loop also changes a shape observable: \([S,[K,S]]=2\hbar^2(S')^2\). It cannot be identified with the angular translation already removed in the symmetry reduction.

The finite positive clock parent detects this failure exactly. On an even nearest-neighbor radial register the commutator of its irreducible tridiagonal \(K\) with the strictly increasing diagonal \(S\) is real skew tridiagonal. Its determinant is the square of the product of its odd upper off-diagonal entries and is nonzero. A Cayley update is \(2(1+iZ)^{-1}-I\). The commutator of two inverses is the original commutator multiplied by invertible matrices on both sides. Hence the finite-step commutator also has trivial kernel for unequal readings. A single such square already rules out a zero-energy state of the proposed two-clock parent. This is a failure of duplicating one reduced wave register, not an obstruction to local clocks acting on a full spatial field.

For a unitary-link square with equal edge weights, diagonalizing its loop gives a lowest energy \(4\sin^2(\min|\varphi|/8)\), where \(e^{i\varphi}\) ranges over the holonomy eigenvalues and phases are principal. This follows by gauging the three tree edges to identity and distributing the remaining twist equally around the four-cycle. At fixed unequal base readings the gap is of order \(d^4\) as the clock step tends to zero. Direct singular values on six radial sites reproduce the formula, with gaps down to \(4.29\times10^{-11}\). A small residual at fine resolution can therefore coexist with an empty exact zero space. Feeding both clocks only their average yields a path-independent update whose relative advance acts trivially. The physical spatial-shift law must be tested on registers which can carry it. [Two-clock square test](scripts/tensor_area_clock_ground.py)

Retaining the spatial field in a different, polarized vacuum sector permits independent nonuniform area readings with unitary transport. [Spatially resolved area clocks](GOWDY_LOCAL_CLOCK_WAVE.md)
