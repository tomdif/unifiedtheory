# Fisher zeros per time step and the transfer gap

24 December 2026 AST · Proof for review · [Earlier two-clock argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/fisher.md) · [Finite-time version](WILSON_FISHER_PENCILS.md) · [Disk obstruction](WILSON_FISHER_DISK.md)

## 1. A spectral bound without a thermal prefactor

Take the ordinary $SU(2)$ Wilson model at complex coupling $z$ with a fixed rectangular spatial lattice of sides at least five. Use the gauge-invariant transfer $T(z)$ or additionally restrict to the trivial electric center character. Write
$$
 Z_n(z)=\operatorname{Tr} T(z)^n,\quad
 D_n(z)=(Z_n(z)^2-Z_{2n}(z))/2,
 \quad
 u=\log\rho(T),\quad v=\log\rho(\wedge^2 T).
$$
Here $\rho$ is spectral radius and $\wedge^2$ the exterior square. Set $\mu=(2\pi)^{-1}\Delta u$, $\sigma=(2\pi)^{-1}\Delta v$. At positive real $B$ the ordinary transfer gap in lattice units in the chosen space is $\gamma(B)=2u(B)-v(B)$, with multiplicities counted. In particular no division by a spatial volume enters the measures.

For the strip $\Omega=\{|\Im z|<h\}$ write
$$
 G(B,z)=-\log\left|\tanh\frac{\pi(B-z)}{4h}\right| .
$$
With $\zeta=(2\mu-\sigma)_+$ the positive part of a signed measure, one has
$$
 \boxed{\displaystyle
 \gamma(B)\ \ge\ 4G(B,0)-\int_\Omega G(B,z)\,d\zeta(z)
       \ \ge\ 4G(B,0)-2\int_\Omega G(B,z)\,d\mu(z) .}               \tag{1}
$$
The measure $\mu$ is the local weak limit of the zero counting measures of $Z_n$ divided by $n$. The analogous statement for $\sigma$ uses $D_n$. Both convergences hold along the full sequence at fixed spatial volume. We give details since control of a subsequence of traces need not by itself control the spectral radius for general nonselfadjoint families.

The same result holds for a plane Green domain with logarithmic pole normalized as $-\log|z-B|$, or after a conformal reparametrization fixing zero. In particular if
$$
             \int G(B,z)\,d\zeta(z)\le(4-\epsilon)G(B,0)            \tag{2}
$$
uniformly along a sequence, then $\gamma(B)\ge2\epsilon\exp[-\pi B/(2h)]$. The critical half-width $h=11/(6\pi)$ gives $3\pi^2/11$ in the exponent. For a mapped strip use the real coordinate $X$ with $\psi(X)=B$ in place of $B$ and the pulled-back measures. An actual gap in physical units by this route requires the exponential bound to dominate the lattice spacing, including any running power, uniformly at the required spatial sizes. Neither (2) along such a sequence nor continuum reconstruction is proved here.

The critical width, the order $4n$ at zero and Schwarz transport occur in the [earlier project calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/fisher.md) and its cited predecessors. The argument here works with the two spectral radii and the signed excess of the limiting zero measures. It takes infinite time first, independently at each fixed spatial size.

## 2. Analytic ingredients for the Wilson operator

Up to an entire nonvanishing scalar, the transfer has the form $M_z K_z M_z$ with $M_z$ multiplication by the half spatial Boltzmann weight and $K_z$ the projected product of one-link convolutions by $e^{z\Re U}$. The uniform expansion on every bounded complex set is trace-norm analytic. For example the one-link coefficients in the dimension-$d$ spaces are $2 I_d(z)/z$, with removable values at zero and multiplicity $d^2$. The factorial series gives locally summable trace norms. Multiplications, a finite tensor product, the fixed projections and the exterior square preserve analyticity. At $B>0$ the convolution multipliers are positive. Positivity of the integral kernel gives a simple top value, and the top state is in the neutral sector by symmetry. There are at least two positive eigenvalues.

At zero the electric vacuum has eigenvalue one. Divide out the trivial-link multiplier near zero. The other link multipliers are $I_d(z)/I_1(z)=O(z^{d-1})$, with $I_2/I_1=z/4+O(z^3)$. A nonempty gauge invariant electric support has no degree-one vertex, so it contains a cycle. The minimal degree is four, exactly a fundamental square. Its bivalent contractions give one invariant per square, all neutral. Hence $K_z$ in this normalization is $\Pi+(z/4)^4 Q+O_{\rm tr}(z^5)$ with $\Pi$ the constant projection and $Q$ the nonempty orthogonal projection onto the elementary square states. In particular
$$
     \wedge^2 T(z)=(z/4)^4\,\Pi\wedge Q+O_{\rm tr}(z^5),            \tag{3}
$$
where $\Pi\wedge Q$ denotes the projection onto a vacuum wedged with a square. Indeed exterior squaring kills the first rank-one term and the two multiplications are identity at zero. A scalar normalizer equal to one there has no effect on (3). Thus $u$ is harmonic near zero and $v=4\log|z|+O(1)$, with $\sigma(\{0\})=4$.

For a holomorphic bounded-operator family $A$, $\log\rho(A)$ is subharmonic or identically $-\infty$. This is [Vesentini's theorem](https://www.math.uni-sb.de/ag/speicher/lehre/PotentialTheorysose20/PotentialTheory_SoSe20_Lecture_add.pdf). Indeed $2^{-j}\log\|A^{2^j}\|$ is a decreasing sequence of subharmonic functions converging to it by the spectral radius formula. For compact operators the nonzero spectral values of the exterior square are the pairwise products from distinct indices, including multiplicities. This follows by finite-dimensional spectral splitting outside an arbitrarily small circle, then taking the small spectral remainder to zero. Another direct upper bound uses the growth rates of singular values of powers. Consequently $v\le2u$ everywhere.

## 3. Proof of (1)

Use a regular bounded interior subdomain containing $B$ and zero, initially taking smooth boundaries on which both subharmonic functions have integrable traces. Green's formula at $B$ yields
$$
  2u(B)-v(B)=
   \int_{\partial\Omega'}(2u-v)\,d\omega_B
       +\int_{\Omega'}G_{\Omega'}(B,z)\,d(\sigma-2\mu)(z).
$$
One can use nested disks in a uniformizing coordinate for the strip. For more general domains take a smooth exhaustion with regular levels and the subharmonic Riesz decomposition. The boundary term is nonnegative. Keep the positive atom four at zero and all the negative part. Increasing to the full domain proves (1), allowing infinite cost. In the strip the elementary identity $-\log\tanh(t/2)=2\operatorname{arctanh}(e^{-t})$ gives the exponential form. All scalar normalizations cancel in $2u-v$, even an analytic common factor with zeros if the removable common contribution is cancelled first.

In particular $\zeta$ is zero on any open set of simple strict dominance of a nonzero eigenvalue, since $u$ is then harmonic. More generally in a connected open set containing zero on which $\mu=0$, $u$ is finite harmonic and $2u-v$ is nonnegative superharmonic with a positive singularity at zero. It is strictly positive everywhere there. Thus there is strict spectral dominance throughout that set. Common zeros of transfer normalizations must be removed before using this last statement.

## 4. Why the zero measures converge

The following argument applies to either trace-class family $A=T$ or $A=\wedge^2 T$. They are holomorphic on the plane, not identically quasinilpotent, and on the positive real axis all their nonzero eigenvalues are positive. We use this last condition to rule out persistent competing phases.

Suppose a fixed ratio $\xi$ of modulus one, $\xi\ne1$, occurs between two nonzero analytic eigenvalue branches on an open set. Consider the two holomorphic zero sets in $(z,w)$ of
$$
               \det(I-w A(z)),\qquad \det(I-\xi w A(z)).
$$
Retain their common one-dimensional components, omitting isolated intersections. This is a closed analytic curve, possibly with several components. Locally at a common zero, Weierstrass preparation in $w$ reduces the assertion to keeping the common irreducible factors of two monic polynomials with holomorphic coefficients. There are finitely many local factors and no vertical component since the determinants are one at $w=0$. This local rule agrees on overlaps. The assumed branches ensure a nonempty curve.

On that curve take $u_*(z)$ to be the maximum of $-\log|w|$ in the fiber, assigning $-\infty$ to an empty fiber. It is locally bounded above by $\log\|A(z)\|$ and upper semicontinuous by closedness on bounded $w$ sets. At a finite value an attaining root belongs locally to a finite multiset, holomorphic off discrete branch points. The maximum over this local multiset is subharmonic by removability, equals $u_*$ at the base point and lies below $u_*$ nearby. This gives the local sub-mean inequality, automatic at empty fibers. But $u_*=-\infty$ throughout the positive real axis, which is nonpolar. A nontrivial subharmonic function cannot do this. Thus persistent distinct phases are excluded.

Off a polar set the spectral radius is positive. Locally around such a point take the finite spectral part above a separating radius strictly below the maximum. Use countably many such patches. Apart from discrete branching, each finite part consists locally of analytic functions with fixed multiplicities, by the characteristic polynomial with repeated factors removed. Equal modulus of two different branches holds on a set of area zero unless their ratio is a constant phase, which has just been excluded. Hence almost everywhere there is a single leading **value**, possibly with fixed multiplicity $m$. If its value is $\lambda$, the trace of $A^n$ there is $m\lambda^n+o(|\lambda|^n)$, by summability of the remaining eigenvalue moduli and the strict separation. This is the same dominant-root mechanism that appears in [transfer-matrix zero studies](https://arxiv.org/abs/cond-mat/0004330).

The subharmonic functions $n^{-1}\log|\operatorname{Tr} A^n|$ are locally bounded above by the trace norm estimate. They cannot converge locally uniformly to $-\infty$ along any subsequence by positivity at a fixed positive real point. Subharmonic compactness in $L^1_{\rm loc}$ and the almost-everywhere limit give
$$
      \frac1n\log|\operatorname{Tr} A^n|\ \longrightarrow\
                   \log\rho(A)\qquad\text{in }L^1_{\rm loc}.
$$
Take distributional Laplacians and use $\operatorname{Tr}(\wedge^2 T)^n=D_n$. This proves the claimed local weak convergences, including possible multiplicity and without interchanging time with the spatial or cutoff limit.

