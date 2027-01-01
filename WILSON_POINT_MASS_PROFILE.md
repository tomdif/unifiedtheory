# A scalar mass measure at the cube-root Wilson scale

29 December 2026 · Proof for review · [Infinite-volume estimates](WILSON_BULK_NEUTRAL_DECAY.md) · [Scalar rigidity](WILSON_SCALAR_CLOCK_RIGIDITY.md) · [Inversion](WILSON_SCALAR_MASS_INVERSION.md)

## 1. A nontrivial point limit

Take the isotropic four-dimensional $SU(2)$ Wilson specification in any periodic Gibbs state on the infinite lattice. Let $b\to\infty$, $S=\lfloor b^{1/3}\rfloor$ and $D\to\infty$ with $D\le C_* S$ for any fixed $C_*$. Use $X_{ij}=b(1-\operatorname{Re} U_{ij})$ with the half trace convention. To have exact signed-permutation symmetry about a vertex define
$$
     A_b=\frac14\sum_{0\le i<j\le 3}\sum_{\eta,\delta=0,1}
        \left(X_{ij}(-\eta e_i-\delta e_j)-\mathbb E X_{ij}\right).
$$
This gives the same leading scalar as the one in [the smaller-scale spectrum](WILSON_NEUTRAL_SPECTRAL_WINDOW.md). It is the sum of all six orientations each averaged over the four faces of that orientation incident to the vertex. Use the mark $D^4 A_b$. Remove the invariant component in discussing the positive spectrum.

Every sequence has a subsequence with a limiting positive-energy two-point measure. **Every** such limit is nonzero and has
$$
        d\nu=\frac{d^3p}{E}\,d\zeta(m),\qquad E=\sqrt{m^2+|p|^2},
        \qquad \zeta([0,M])\sim\frac{M^6}{1024\pi^5}
                                                   \quad(M\to\infty). \tag{1}
$$
The mass measure $\zeta$ need not have been shown unique at $D$ comparable to $S$. With $d=\lim D/S$ after further extraction, the radial two-point function after removing the invariant weight satisfies
$$
 \begin{aligned}
       0<C_+(r)&\le C\big(r^{-8}+d^6 r^{-2}\big),\\
       C_+(r)&=\frac{9}{\pi^4 r^8}
                           +O(d^{3/2}r^{-13/2})\quad(r\downarrow0),\\
        \zeta([0,M])&\le C'(M^6+d^6).                              \tag{2}
 \end{aligned}
$$
When $d=0$ the leading equality for $C_+$ holds at every $r>0$, and the mass measure is exactly $3m^5dm/(512\pi^5)$. For $d>0$ the high-mass asymptotic in (1) alone gives no information about strict positivity of the lower edge.

## 2. The scalar hypotheses at this scale

The [infinite-volume decay estimate (1)](WILSON_BULK_NEUTRAL_DECAY.md#1-result) gives a common invariant covariance $a_b$ for the individual prices, $0\le a_b\le C S^{-8}$. Thus the invariant atom for the scaled sum has mass $36D^8 a_b=O(1)$. The remaining axial correlation at every fixed $r>0$, with $k/D\to r$, is bounded in the limit by the first line of (2), since bounded face offsets do not affect this bound. For large $k$ it is a positive integral of transfer powers. The full mark satisfies [the conditions in the plane proof](WILSON_SCALAR_CLOCK_SLICES.md#1-a-point-limit-with-lattice-symmetries). Extract a common subsequence with convergence of the invariant weight. There is no additional zero-energy atom after subtracting this weight, since the bound on the residual tends to zero at $r\to\infty$ and the limiting measure tilted at any fixed positive time is finite.

For $rd$ sufficiently small, the [pair comparison](WILSON_NEUTRAL_PAIR_WINDOW.md) at separation $k$, summed over the orientations, gives the second line of (2). In detail the limiting infinite-lattice projector between the two translated face lists is the continuum projector by [the separated energy formula](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points). Its squared entries sum to $6/(\pi^4 r^8)$ by orthogonality on two-forms. The factor $3/2$ gives the displayed coefficient. Each scaled error is at most $C D^8 b^{-1/2} k^{-13/2}$ with limiting bound $C d^{3/2} r^{-13/2}$. The subtraction of $O(d^8)$ from the invariant atom is absorbed since $(rd)^{13/2}$ is bounded. These estimates include arbitrary further extractions and finite offsets in each orientation.

In particular the limit is nonconstant and satisfies $r^{10} C(r)\to0$ at zero. Apply [the scalar theorem](WILSON_SCALAR_CLOCK_RIGIDITY.md) to get the representation and strict positivity of $C_+$ at all positive distances. The last estimate in (2) follows from [the position kernel (2)](WILSON_SCALAR_MASS_INVERSION.md#2-extracting-a-zero-mass-pole-and-the-lower-edge-from-position-space) at $r=1/M$, including the bound on any zero-mass pole by a limit.

## 3. The high-mass law

For $L\to\infty$ take $d\zeta_L(u)$ to be the pushforward of $L^{-6}d\zeta(m)$ by $u=m/L$. Its masses on $[0,R]$ are at most $C(R^6+d^6/L^6)$. With $k$ from [the inversion formula](WILSON_SCALAR_MASS_INVERSION.md#2-extracting-a-zero-mass-pole-and-the-lower-edge-from-position-space), for every $t>0$
$$
        \frac{4\pi}{t^2}\int k(tu)\,d\zeta_L(u)
                    =L^{-8} C_+(t/L)\ \longrightarrow\
                                  \frac9{\pi^4 t^8}.               \tag{3}
$$
The integral commutes with subsequential vague limits since $k(s)\le 2e^{-s/\sqrt2}$ by $v+s^2/(4v)\ge v/2+s/\sqrt2$. The transform on the left uniquely determines the limiting measure. First recover the energy measure by positive-time Laplace uniqueness, tilting to give finite mass. Then recover the mass measure by [the one-sided derivative formula (1)](WILSON_SCALAR_MASS_INVERSION.md#1-inversion-at-a-finite-energy). Direct substitution shows the unique answer is $3u^5du/(512\pi^5)$. Indeed $\int_0^1 v^5\sqrt{1-v^2}\,dv=8/105$ gives energy density $9E^7/(7!\pi^4)$, with precisely the transform in (3). Its mass on $[0,1]$ is $1/(1024\pi^5)$ and the boundary at one carries no atom. This proves (1). For $d=0$ apply the same uniqueness directly at all $t$ to the unscaled $\zeta$.

## 4. What the unknown low masses can still do

For fixed $d>0$ the estimates above are consistent with a measure supported on $[1,\infty)$, one supported down to zero and one carrying a pole at zero. For example in units $d=1$ start with $3m^5dm/(512\pi^5)$ and either leave it alone, delete its restriction below one, or add a unit atom at zero. Each change is finite on compact mass sets and changes the two-point function by $O(r^{-2})$ by the bound $k\le1$. All three satisfy (1)–(2) with suitable constants. This tests the information in the estimates. Realization of any of the examples at $d=1$ by Wilson laws is a separate question.

The distance scale $D\asymp b^{1/3}$ is still ultraviolet relative to an exponential number of lattice steps per unit. A full continuum proof needs appropriately normalized physical correlations, a nontrivial limiting theory with the required axioms, and a common strictly positive lower edge for a generating set of states.

