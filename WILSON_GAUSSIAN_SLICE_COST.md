# A one-sided action estimate for a growing Coulomb slice

28 December 2026 · Analytic argument for review · [Open cube chart](WILSON_OPEN_CUBE_GAUGE.md) · [Repeated block estimate](WILSON_RECURSIVE_BLOCK_PRICE.md)

## 1. Domain of the estimate

Use the open four-dimensional cube, also allowing sides $t,t+1$, and the co-closed slice $H=\ker D^*$ in [the gauge chart](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms), with $d$ denoting link curl. Let $A$ have Gaussian density proportional to $\exp(-\|dA\|_2^2/2)$ in the three-color slice and $a=A/\sqrt\beta$. Define the signed difference
$$
                  W(A)=\tfrac12\|dA\|_2^2-\beta S(e^a).
$$
For any fixed $0<z<1/3$ and $t\asymp\beta^z$, for sufficiently small absolute $\delta>0$,
$$
        \boxed{\displaystyle
        \mathbb E\left[1_{\|a\|_4\le\delta}\,e^{2|W(A)|}\right]
                                               \le e^{C t^3}.}      \tag{1}
$$
Thus a small $\ell^4$ connection suffices for the upper integral, without a small total curvature assumption. The surface order in (1) is sufficient here. This is a bound on a finite-dimensional Gaussian expectation.

## 2. Distance to a typical set

Use the Euclidean input norm $\|dA\|_2$ on the Gaussian space. Write $L=\log(2\beta)$ and let $\mathcal T$ be the convex closed set $\|A\|_\infty\le L$ using the maximum link length. It has probability at least $1/2$ for large $\beta$ by the bounded individual covariance from [the slice Sobolev estimate](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms) and the Gaussian tail. For each $A$ take a closest $A_0\in\mathcal T$ in the input norm, $B=A-A_0$, $r=\|dB\|_2$. The distance $r$ is 1-Lipschitz in the Gaussian input, so
$$
                          \mathbb E e^{c r^2}\le C                  \tag{2}
$$
with absolute $c>0$. Indeed [the rotation proof of concentration](WILSON_BOUNDARY_COOLING.md#2-comparison-with-a-gaussian-on-the-slice) gives two Gaussian tails around the mean, which is uniformly bounded because $r=0$ with probability at least $1/2$.

We have
$$
 \|B\|_4\le Cr,\quad \|B\|_2\le Ctr,\quad
 \left(\sum_{\text{parallel neighbors}}|B_e-B_{e'}|^2\right)^{1/2}
                   \le C r .
$$
In the last sum take pairs of links in the same orientation separated by one unit in **any** axis, with both links present. This follows by the even and odd extension in the open cube proof and the equality between the torus sum of squared first differences and the sum of squared curl and divergence. On $\|a\|_4\le\delta$ we also have
$$
              \|B\|_4/\sqrt\beta\le\delta+C tL/\sqrt\beta\le2\delta . \tag{3}
$$

## 3. The cubic term with two deviations

For small link logs, Taylor expansion of the quaternion face product gives
$$
 |W(A)|\le\beta^{-1/2}|\mathcal C(A)|+C\beta^{-1}\|A\|_4^4,\qquad
    \mathcal C(A)=\sum_{p}\langle (dA)_p,Q_p(A,A)\rangle .           \tag{4}
$$
Here $Q_p$ is a fixed sum of bilinear terms on the oriented edges of that face, with the same formula at every translate of an orientation. Indeed the chord has linear part $d a$ and quadratic part a sum of ordered products and squares, with a cubic remainder in the local maximum. Squaring the chord gives (4), with a harmless choice of sign for $\mathcal C$. Terms of order at least four cost the stated remainder by bounded incidence. The quartic term is at most $C\delta^2(t^2 L^2+r^2)$ by (3) and $\|B\|_4\le Cr$.

Expand $\mathcal C(A_0+B)$. The pure $A_0$ terms cost $Ct^4 L^3$. A single $B$ costs $Ct^3 L^2 r$ by the $\ell^2$ bound or the derivative bound. Two $B$ factors with the curl on one of them cost $C t L r^2$ by Cauchy–Schwarz. Three $B$ factors cost $C r\|B\|_4^2\le C\delta\sqrt\beta\,r^2$ by (3).

For the remaining term $\sum_p\langle(dA_0)_p,Q_p(B,B)\rangle$ one must keep the sign of the difference. In each orientation and curl difference sum by parts along its axis on the interval of face bases. At interior sites the difference of $Q$ is a bounded sum of products of one first difference of $B$ and one shifted $B$. This costs $C L r\|B\|_2\le C t L r^2$. At the two ends the absolute contribution is bounded by
$$
        C L\sum_{e\ \text{in a fixed boundary layer}}|B_e|^2
                                      \le C L t^{3/2} r^2
$$
by Hölder, using $O(t^3)$ entries. No periodic cancellation of these ends is assumed.

For every fixed $\epsilon>0$, the single-$B$ cost divided by $\sqrt\beta$ is at most $\epsilon r^2+C_\epsilon t^6 L^4/\beta$. Since $z<1/3$, $t^6 L^4/\beta=o(t^3)$, $t^4 L^3/\sqrt\beta=o(t^3)$, and $t^{3/2}L/\sqrt\beta=o(1)$. Thus on the chart in (1),
$$
                  |W(A)|\le C_\epsilon t^3+
                     (\epsilon+C\delta+C\delta^2+o(1))r^2 .
$$
Choose $\epsilon,\delta$ so twice the coefficient of $r^2$ is below $c$ in (2) for all large $\beta$. This proves (1).

## 4. Lower comparison for the normalizing integral

The same open-cube $Z_{\rm lin}$ as in [the first block calculation](WILSON_BOUNDARY_COOLING.md#2-comparison-with-a-gaussian-on-the-slice) satisfies
$$
                           Z_{\rm open}\ge e^{-Ct^3} Z_{\rm lin}.   \tag{5}
$$
Indeed on $\mathcal T$ one has $\|a\|_4\le Ct L/\sqrt\beta=o(1)$ and $r=0$. Integrate only this region, using the upper bound on $|W|$ and the injective chart with its Jacobian estimate. Uniformity applies to rectangles with side lengths in $\{t,t+1\}$ by the same reflection estimates.
