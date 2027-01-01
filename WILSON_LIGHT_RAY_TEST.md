# The sharp moving momentum test for the infinite-lattice spectrum

29 December 2026 · Proof for review · [Band implication](WILSON_SPEED_BAND.md) · [Lower shell for surviving measures](WILSON_SOFT_CONTINUUM_CONE.md)

## 1. Moving the units of the spectrum

Use any sequence of infinite-lattice laws under the [reflection hypotheses](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces). Take $D\to\infty$ lattice steps per unit. Let $\gamma_D$ be the bottom of the positive finite-energy spectrum in the ordinary time clock. The full invariant sector is removed at each spacing. No lower bound on the norm of a spectral projection on particular marks is imposed.

Suppose $D\gamma_D\to m\in[0,\infty)$. In variables $(DE,Dp)$ on the axial support these statements hold.

* Every finite limit point obeys $\mathcal E^2\ge m^2+|P|^2$.
* The distance from every point $(\sqrt{m^2+|P|^2},P)$ to the rescaled support tends to zero. The assertion is uniform for $P$ in compact sets.

Thus it is possible to read off a nonzero lower bound on the scaled minimum from a strictly higher threshold than the massless value at **any one momentum**. A particularly useful form is proved in §3. Actual limits of measures could have a different mass if spectral weights vanish. This statement uses full supports.

## 2. A compactness argument

The first assertion follows from [the iterated lattice bound (4)](WILSON_SPECTATOR_MASS.md#2-iteration-in-four-dimensions), with $m_0=\sinh^2(\gamma_D/2)$ and $O(D^{-4})$ loss on sets of bounded scaled energy. Extract a subsequence on which all the axial and diagonal rescaled closed supports under discussion converge as closed sets locally, using principal angles and including the closure at energy zero if reached. For example take Hausdorff subsequences in the one-point compactification of energy and momentum, adjoining infinity to each set. Every finite point of the limit then has approximants along this subsequence and every finite cluster point belongs to the limit. Possible edge conventions for the principal angles are immaterial on bounded scaled energy sets by the one-component bounds. The same bounds also control the diagonal spectator momenta as in [the limits of measures](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions).

Here is a verification that the proof for the limiting edge applies to these sets. For the two clock rows, let $V,X,Y$ have the scaled limiting meanings of [the representation lemma](WILSON_TWISTED_PLANE_MASS.md#1-a-positive-representation-on-a-fixed-spectator-slice). At any positive finite output point and its spectator value take approximating points at finite spacing. At each spacing apply [the support inequality (2)](WILSON_NARROW_CONE.md#1-an-inequality-for-analytic-tests) on the invariant complements with common spectators in shrinking open balls around that value containing the approximants. The analytic test is $G(D(1-\zeta))$, with $G$ bounded and continuous including infinity on the closed right half-plane and analytic inside. The inequality is valid on the chosen points by the local spectral support and openness of the spectator restriction. Pass to a subsequence realizing the upper limit of the suprema and tending to a limit for each argument of $G$ in the compactified half-plane.

If $D(1-q_d^h)$ has a finite limit, then $D E_d$ is bounded, and the input limit is an actual point with the exact spectators, possibly the origin. Otherwise the first argument is infinity and the second has limit in $i\mathbb R\cup\{\infty\}$, since for $v=D(1-e^{-ip'(w)})$ we have $\Re v=|v|^2/(2D)$. Thus in the limiting comparison one can use the compact closure of the finite input pairs with the exact spectators, with $(0,0)$ and $\{\infty\}\times\widehat{\mathbb R}$ added in $(X,Y)$ coordinates. These extra points receive no mass in [the Poisson representation (1)](WILSON_TWISTED_PLANE_MASS.md#1-a-positive-representation-on-a-fixed-spectator-slice), exactly as in its proof. In particular a nonempty positive output slice gives a nonempty positive input slice.

The second ingredient in [the shell proof](WILSON_SOFT_CONTINUUM_CONE.md#2-keeping-two-spectator-momenta-fixed) is the modulus-product estimate for the inverse-cosine test. Apply the same limiting argument with powers of
$$
     P(v)=\frac{v}{1+v}\frac{M}{M+v}\cosh(s\arccos(v/A))
$$
in the prelimit moment identity. The test is bounded by $e^{s\pi/2}$ and vanishes at zero and infinity. If the finite positive input slice has $X\ge A>0$, we obtain $|P(V)|^2\le e^{s\pi/2}$. Let $M\to\infty$ for each fixed $s$ and use the proof of the earlier result. This gives the same two ingredients on every exact positive slice, including at a spectator where the infimum could jump.

If $m>0$, approximating the bottom at each spacing gives the rest point of energy $m$ by the first assertion. Thus the limiting positive spectrum is nonempty and its bottom is $m$. If $m=0$, use [the band consequence](WILSON_SPEED_BAND.md#4-consequence-for-moving-support) with $\epsilon=1/D$. All axial light rays are present in the limiting support, hence its positive bottom is zero. This use of the finite-spacing argument is important. The bottom points alone could converge to the origin, which would not by itself give any positive finite point.

Apply [the line and shell conclusions](WILSON_SOFT_CONTINUUM_CONE.md#3-equality-fills-a-whole-line-of-momenta) to the limiting supports. They give the entire indicated shell on every extracted subsequence. This proves convergence of distance to zero on the original sequence. Uniformity on compact momentum sets follows by a finite net and the Lipschitz bounds on distance to a set and on the square-root energy. At $m=0,P=0$ convergence also follows directly by approaching the bottom.

## 3. The optimal limiting constant in a band test

For fixed $0<A<B$ and $0<\lambda<1$, suppose that for each sufficiently large $D$,
$$
  \mathbf1_{\{A/D<2|\sin p_1|<B/D,\
                  2|\sin p_1|>\lambda(1-e^{-2E})\}}=0.              \tag{1}
$$
Then
$$
         \boxed{\displaystyle
        \liminf_{D\to\infty}D\gamma_D\ge
                          \frac{B}{2}\sqrt{\lambda^{-2}-1}.}        \tag{2}
$$
Otherwise take a subsequence with finite limit $m$ below the bound. Choose $A/2<s<B/2$ sufficiently close to $B/2$ that $s>\lambda\sqrt{m^2+s^2}$. The shell at $(\sqrt{m^2+s^2},s,0,0)$ has approximants by §1 and the strict inequalities in (1) hold at these points eventually. This contradicts the zero projection on the open violation set. In particular, for every loss $\eta>0$ there is a common $D_0$ such that a single law satisfying (1) at a single $D\ge D_0$ has $D\gamma_D\ge (B/2)\sqrt{\lambda^{-2}-1}-\eta$. Failure of uniformity would produce a violating sequence. This argument does not compute $D_0$.

Conversely a lower limit strictly greater than the bound in (2) implies (1) eventually. Otherwise a violating sequence would have bounded $DE$ and bounded $Dp$ by the cones. At its limit $A/2\le |P_1|\le B/2$ and $|P_1|\ge\lambda\mathcal E$, contradicting the first assertion for the convergent subsequence of scaled minima. This explains optimality of the constant at the level of the limiting test. Values right at equality are left open. Free lattices with dispersion $\sinh^2(E/2)=\sinh^2(\mu/(2D))+\sum_i\sin^2(p_i/2)$ realize scaled one-particle thresholds arbitrarily close on either side.

More generally, if all positive scaled energies below $s>|P|$ are excluded in a fixed open momentum window about $P$, then $\liminf D\gamma_D\ge\sqrt{s^2-|P|^2}$. For example it suffices to exclude $0<DE<s$, $|Dp-P|<\rho$ with $\rho>0$ fixed. A sequence violating the claimed bound would have approximants in this set by §1, using a nearby nonzero momentum if the shell point were the origin. For Wilson theory these are still conditions to establish dynamically.

