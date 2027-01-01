# One positive mixture of two Wilson clocks

24 December 2026 AST · Proof for review · [Thermal amplification](WILSON_FINITE_ENTROPY.md) · [Earlier Fisher pencils](WILSON_FISHER_PENCILS.md) · [Spatial doubling](WILSON_SINGLE_DOUBLING.md) · [Operator at zero](WILSON_FISHER_SPECTRUM.md)

## 1. A sufficient condition on the zeros of one entire function

Use the periodic isotropic four-dimensional $SU(2)$ Wilson transfer at coupling $z$, with probability Haar, spatial cube of side $4n$, and integer $n\ge2$. Let $Z_s$ be the partition at clock $s$ for the ordinary transfer. Alternatively apply the electric-neutral projection throughout. Set
$$
 U=Z_{2n},\qquad V=Z_{3n},\qquad
                  \mathcal D_n=U^3+V^2.                           \tag{1}
$$
Both terms are partitions of total four-volume $6n(4n)^3$. The sum is positive at real $B\ge0$. In particular the hypothesis below concerns a **single positive mixture**. It allows zeros of either $U$ or $V$. A common analytic normalization per time step drops out under the removal convention of §2.

Let $\Omega$ be a hyperbolic plane domain containing $[0,B]$. Remove the zeros of (1) in $\Omega$ to get $\Omega_*$, allowing the cancellations in §2. Use the Poincaré density $\rho$ of curvature $-1$, equal to $2/(1-|z|^2)$ on the unit disk. Write
$$
   D=\int_0^B \rho_{\Omega_*}(s)\,ds,\qquad
       \delta=\tanh(D/2)^{8n},\qquad
       \mathcal P_{2n}=\frac{Z_{4n}(B)}{Z_{2n}(B)^2}.
$$

**Theorem.** With the same projection at both clocks,
$$
 \boxed{\qquad
  0\le1-\mathcal P_{2n}\le 1-\frac{V(B)^2}{U(B)^3}
                                  \le \frac{30\delta}{1-\delta}.
          \qquad}                                                \tag{2}
$$
For the ordinary model, if $n\ge500$ and $16n e^{-D}\ge 6.4$, then $\mathcal P_{2n}\ge0.95$. By the [explicit finite theorem](WILSON_FINITE_ENTROPY.md#1-statement) all spatial cube sides $L\ge4n$ satisfy
$$
   \gamma(L)\ge \frac{0.175}{2n},\qquad
      \operatorname{Tr}(T_L/\Lambda_L)^t-1
                       \le \exp[-0.175\,t/(2n)]\qquad(t\ge L/2).   \tag{3}
$$
For the neutral projection, (2) tending to zero with $n\to\infty$ suffices for the [one neutral test N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md), with its own constants. The proof uses no complex bound on an extensive free energy or uniform bound on the modulus of any of the partitions.

For example, for the strip $|\Im z|<h$ with $\kappa=\pi/(2h)$, absence of the specified zeros gives $D=\kappa B$. A side $4n\ge1.6 e^{\kappa B}$ suffices when $n\ge500$. A deformed strip $z=\psi(w)$ with $\psi(0)=0$, $\psi(X)=B$ and increasing real map replaces $B$ by $X$. Section 4 gives a version with zeros inside. In all applications the domain can depend on $n,B$.

The [prior three-value argument for calibrated sources](external/yang_mills/ComplexCouplingForCalibratedLocalWilsonHeat.txt) uses the disk cover of the thrice-punctured sphere. The [companion two-clock analysis](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/fisher.md) treats the order of contact and the cost of poles of a logarithmic derivative. Here the exponents **two and three** make a single omission sufficient via the roots of a cubic. The hyperbolic distance calculation applies directly to a dimensionless thermal ratio with no clock or volume prefactor.

## 2. The ramification and the real range

At a common zero of $U,V$ of orders $a,b$, write $d=\min(\lfloor a/2\rfloor,\lfloor b/3\rfloor)$. Cancel a local factor of order $2d$ from $U$ and order $3d$ from $V$ using the same local coordinate. Only zeros of (1) of order strictly greater than $6d$ need to be removed. This convention is optional. On any simply connected covering disk the cancellation can be made with a single holomorphic function having the prescribed discrete zero divisor, by Weierstrass factorization on the disk. Equivalently work locally, since changing $U,V$ by units $f^2,f^3$ scales the three roots below by $f$ and leaves their difference ratios unchanged.

On the universal disk cover of $\Omega_*$, pull back the coefficients, making any cancellations as just described. The cubic
$$
                            x^3+3 U x+2V=0                         \tag{4}
$$
has discriminant $-108(U^3+V^2)$, now everywhere nonzero. Its three roots can be ordered holomorphically by continuation from the base point over zero. No root can escape to infinity over a compact subset. Thus
$$
                    \lambda=\frac{x_2-x_1}{x_3-x_1}
$$
is holomorphic and omits $0,1$. On the lifted real path order the roots using the original positive coefficients, so that
$$
   x_1=-2a,\qquad x_2=a+i b,\qquad x_3=a-i b,\qquad a,b>0 .
$$
These agree up to the irrelevant common scaling with the continued roots. In fact $U=(b^2-3a^2)/3>0,\ V=a(a^2+b^2)>0$ by Viète's formulas. Hence $|\lambda|=1$, $\Im\lambda>0$, and with $c=\Re\lambda=(9a^2-b^2)/(9a^2+b^2)$ we have
$$
 \frac{V^2}{U^3}=R(c)=\frac{27(1-c)}{2(1-2c)^3}-1,\qquad
               R'(c)=\frac{27(5-4c)}{2(1-2c)^4}.                  \tag{5}
$$
In particular $-1<c<1/2$. At any real coupling the probabilities $p_i$ proportional to the $2n$th powers of the nonnegative transfer eigenvalues satisfy
$$
       R(c)=\left(\sum_i p_i^{3/2}\right)^2
                  \le\sum_i p_i^2=\mathcal P_{2n}\le1              \tag{6}
$$
by Cauchy–Schwarz. Thus $c\le-3/5$ since $R(-3/5)>1$. On $[-1,-3/5]$ the derivative increases and is at most $124875/29282$. Writing $\theta=\arg\lambda\in(0,\pi)$, we have $|dc/d\theta|\le4/5$ throughout this arc.

By [the rank-one expansion at zero](WILSON_SINGLE_DOUBLING.md#2-strong-coupling-order-for-one-finite-difference), for either space
$$
      U(z)=\Lambda(z)^{2n}+O(z^{8n}),\qquad
      V(z)=\Lambda(z)^{3n}+O(z^{12n}),\qquad \Lambda(0)=1 .
$$
Locally divide $U,V$ by $\Lambda^{2n},\Lambda^{3n}$, respectively. This scales all the roots alike. The normalized cubic has simple roots at $z=0$, so $\lambda(z)-\lambda(0)=O(z^{8n})$. This step needs no estimate uniform in $n$.


## 3. Two disk covers and an explicit constant

Choose the source disk cover taking $0$ to the coupling zero. The end $\xi$ of the lifted real segment has $|\xi|\le\tanh(D/2)$, since the lift has hyperbolic length $D$. Lift $\lambda$ from this disk into the universal disk cover of $\mathbb C\setminus\{0,1\}$, with the new lift $g$ starting at zero. Since both covering maps are locally invertible, $g$ vanishes to order at least $8n$. The Schwarz lemma with multiplicity gives $|g(\xi)|\le\delta$.

Project a hyperbolic segment from $0$ to $g(\xi)$ back to $\mathbb C\setminus\{0,1\}$. Its length $\ell$ there is at most $2\operatorname{artanh}\delta$. For this metric use [Hempel's bound, as stated after Corollary 2.5 in Kraus, Roth and Sugawa](https://arxiv.org/pdf/0911.0758#page=5),
$$
   \rho_{\mathbb C\setminus\{0,1\}}(w)
       \ge\frac1{|w|(K+|\log |w||)},\qquad
          K=\frac{\Gamma(1/4)^4}{4\pi^2}<4.38 .
$$
Parametrize the projected segment by hyperbolic arc length $s$ and choose a continuous logarithm $l(s)$ of its value. The initial modulus is one. Thus $|l'|\le K+|\Re l|$, whence $|l(s)-l(0)|\le K(e^s-1)$ by integration. The angular distance of the endpoints on the upper unit semicircle is at most this bound even if the logarithm winds. By (5)–(6),
$$
 \begin{aligned}
  1-R(c(B))
       &\le \frac{124875}{29282}\frac45 K(e^\ell-1)\\
       &\le \frac{124875}{29282}\frac45\, 4.38\,
                     \frac{2\delta}{1-\delta}
          < \frac{30\delta}{1-\delta}\qquad(\delta>0).
 \end{aligned}
$$
This proves (2), including the immediate case $B=0$. Also
$$
           \delta\le\exp(-16n e^{-D}).
$$
Indeed $-\log\tanh(D/2)=2\operatorname{artanh}(e^{-D})\ge2e^{-D}$. Since $e^{6.4}>601$, the numerical hypothesis gives the stated purity. For the neutral version the Perron-normalized $2n$ trace is at most $1/\mathcal P_{2n}$ by $\sum p_i^2\le\max p_i$. This suffices for N10 when the error is sufficiently small.

## 4. A bound using only zero locations

Take the strip $\Omega=\{|\Im z|<h\}$, or use its coordinate $z$ before a conformal deformation as in §1, with target $X>0$ on the strip axis. Count distinct removed points $p=x+iy$ once each. Put
$$
 \begin{split}
    c_p&=\cos(\kappa y),\qquad
    m_p=\operatorname{sech}(\kappa\,\operatorname{dist}(x,[0,X])),\\
    a_p&=\frac{c_p^2m_p^2}{1-c_p^2m_p^2},\qquad
      A=\sum_p a_p .
 \end{split}
$$
Then
$$
       \boxed{\qquad D\le\kappa X+2(e^{A/6}-1).\qquad}             \tag{7}
$$
One may replace $A$ in the exponential loss by a localized quantity as described below. The sum charges points quadratically in their distance to the horizontal boundary near that boundary. Far to either side of the tested real interval the charge decays exponentially.

To verify (7), write $\rho_0$ for the unrestricted strip metric and $\rho_p$ for the metric after removing only $p$. By [strong submultiplicativity of the Poincaré metric](https://arxiv.org/abs/1603.06818),
$$
                   \log(\rho_{\Omega_*}/\rho_0)
                                \le\sum_p\log(\rho_p/\rho_0).     \tag{8}
$$
For finitely many points apply the theorem to the strip missing the preceding points and the strip missing the new point. Their union is the full strip. For countably many points the metrics increase to the indicated metric. Indeed at a fixed base point normalize the covering disks there with positive derivative, and take a normal family limit after mapping the strip to the disk. The derivatives are bounded below by that of the cover of the final domain. Hurwitz's theorem excludes every removed point from the image of the nonconstant limit, and Schwarz–Pick gives the reverse derivative bound.

At a real $s$ the Green function with pole $p$ is
$$
        G_p(s)=\operatorname{artanh}
                      [c_p\,\operatorname{sech}(\kappa(s-x))] .
$$
Map the strip to the disk taking $p$ to zero, so the image has modulus $e^{-G_p(s)}$. The punctured disk density $1/(|w|\log(1/|w|))$, obtained from its exponential cover, gives
$$
             \rho_p(s)/\rho_0(s)=\sinh G_p(s)/G_p(s).
$$
For $v\ge0$, $\sinh v/v\le e^{v^2/6}$ by $(2j+1)!\ge6^j j!$. Also $v\le\sinh v$. As $\rho_0(s)=\kappa$, this bounds the right side of (8) above by $F(s)/6$, with
$$
    F(s)=\sum_p a_p\,\operatorname{sech}^2(\kappa(s-x))/m_p^2 .
$$
On $[0,X]$, $F\le A$ and $\int_0^X\kappa F(s)\,ds\le2A$. For $x$ inside the interval integrate the whole squared secant on the line. For $x$ outside, integration on the corresponding half-line gives $1-\tanh d\le\operatorname{sech}^2 d$ at $d=\kappa\operatorname{dist}(x,[0,X])$. Thus if $M=\sup_{[0,X]}F$, convexity gives
$$
          D-\kappa X\le\int_0^X \kappa(e^{F(s)/6}-1)\,ds
                    \le 2A\,\frac{e^{M/6}-1}{M},
$$
with the limiting convention at zero. This proves (7) by $M\le A$.

For a sequence with $A\le A_0<\infty$ one may therefore use (3) at
$$
                   4n\ge1.6\exp(\kappa X+2(e^{A_0/6}-1)),
                   \qquad n\ge500.
$$
The bound needs to hold **at the chosen size**. This qualification matters since the zeros themselves depend on the size. A failure of the purity test when there is positive slack in this size inequality forces $A>A_0$.


## 5. What remains

Equations (2)–(3) are conditional on one complex-analytic estimate. No bound on $D$ or on the weighted sum in §4 at the necessary physical scale is known here for weak bare coupling. For $h=11/(6\pi)$ the undeformed factor $e^{\kappa B}$ has exponent $3\pi^2/11$. In the [deformed coordinate](WILSON_FISHER_SOURCE.md#1-what-changes-in-the-spectral-test) an appropriate logarithmic shift can include a running power. In a field application the side $4n$ needs to remain bounded in physical units and one needs the continuum extraction and local hypotheses. None follows just from the criterion.

The test does not assert strict dominance in a complex domain for the transfer at arbitrarily long time. It uses the two **finite** clocks at the indicated aspect. Even this condition may be difficult for ordinary traces containing electric flux, as suggested by [Gemini Route D Wave 38](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md). The neutral version uses the same proof with both clocks projected.

[Arithmetic and interval checks](scripts/wilson_cubic_fisher.py) · [record](data/wilson_cubic_fisher.json) · [Lean algebra](UnifiedTheory/Audit/WilsonCubicFisher.lean) · [axioms](scripts/CheckWilsonCubicFisher.lean). The checks cover the real parametrization, the scalar constants and sample puncture weights. They do not locate zeros of the Wilson integrals.

