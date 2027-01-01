# A Wilson gauge with uniform tensor estimates on every small subcube

27 December 2026 (New York) · Proof for review · [Local comparison](WILSON_POLYNOMIAL_TILE_LAW.md) · [Integrated application](WILSON_POLYNOMIAL_BOCHNER_ESTIMATE.md)

## 1. Statement

Set $B=\sqrt b$, $h=B^{-1}$, $A=B^{10^{-9}}$, $s=\lfloor B^{1/100}\rfloor$ and $K=\lfloor s^{1/100}\rfloor$. Take the homogeneous four-dimensional $SU(2)$ Wilson measure and an embedded cube of side $m$ under the [uniform path hypotheses](WILSON_UNIFORM_PATH_GAUGE.md#1-a-polynomial-range-of-lengths). In particular $B^{1/2}\le m\le B^{6/5}$ and every period is larger than $100m$.

In the gauge of [the local transverse construction](WILSON_LOCAL_TRANSVERSE_GAUGE.md) use the scaled imaginary links $X$ and faces $Z$. Keep sites at distance at least $10s$ from the boundary. With overwhelming probability the links there have positive real part and the following estimates hold **simultaneously**,
$$
 \boxed{\begin{aligned}
       \sup_x (|X(x)|+|Z(x)|)&\le C A ,\\
     \left|s^{-4}\sum_{x\in C} P_x(X,Z)
                      -\mathbb E P_0(\mathcal X,\mathcal Z)\right|
                                                  &\le C s^{-1/1000}.
 \end{aligned}}                                                       \tag{1}
$$
Here $C$ in the sum is any cube of $s$ sites per side in the retained region and $P$ is any component monomial of degree at most 64 at offsets of maximum norm at most $K$. The Gaussian is the full four-dimensional transverse potential of [the earlier approximation](WILSON_TRANSVERSE_APPROXIMATION.md#1-the-limiting-field-and-the-local-approximation), together with its ordinary curl. Each assertion holds also for polynomially many specified regions after taking a union bound. The probability convention means that failure costs at most $C_D B^{-D}$ for each fixed $D>0$, with no useful claim on the numerical threshold.

## 2. Passing between the gauges

Surround each $C$ by a tile of side $8s+1$ as in [the polynomial estimates](WILSON_POLYNOMIAL_TILE_LAW.md#1-tests-in-the-conditional-section), with its center chosen by rounding at the center of $C$. Include a tile for each retained site as well if needed. Their number is polynomial. Use the simultaneous estimates there for the scaled faces $\zeta$ and filtered values $\xi=d_1^* L_K\zeta$ in each tile's separate gauge. Also use the original section link bound $C h s^2 A$ of [the sorting argument](WILSON_INTERIOR_DENSITY_COMPARISON.md#2-the-actual-sample-usually-meets-the-coordinate-conditions), valid for the **actual sample**, and the crude common-gauge link bound $C h K A$ from the transverse construction. All needed links have a sufficient stencil buffer.

Write $r_x$ for the rotation between the section and the common frame. For adjacent sites the distance between these rotations is at most $C h(s^2+K) A$ by the transformation of the common link and the two link bounds. Thus on the central tile and its needed offsets we have $\|r_x-r_0\|\le C h s^3 A$, with $r_0$ the rotation at the center of that tile. The comparison
$$
                 Z(x)=r_0\zeta(x)+O(h s^3 A^2)
$$
uses the uniform face bound. Applying the filter, then using [the deterministic error (1)](WILSON_LOCAL_TRANSVERSE_GAUGE.md#1-statement), gives
$$
       X(x)=r_0\xi(x)+O(s^{-1/600}+K h s^3 A^2)
$$
uniformly on the test entries. This proves the first line of (1). The product errors from the change of frame and the approximation are bounded by $C(1+A)^{63}(s^{-1/600}+K h s^3 A^2)\le C s^{-1/1000}$. The one remaining common rotation on the whole tensor is harmless by [the last step of the polynomial argument](WILSON_POLYNOMIAL_TILE_LAW.md#4-returning-to-the-wilson-law). This does not require that the rotation be independent of the tile data.

## 3. Removing the finite filter from the Gaussian target

In the Fourier representation the Gaussian link filter multiplies by $p_K(w)=1-(1-w/16)^K$. Any covariance entry of the joint Gaussian array of filtered links and unfiltered faces differs from its full value by at most
$$
             C\int\frac{(1-w/16)^K}{w}\,dp\le C'/K ,
$$
uniformly in both offsets. Indeed a face uses the bounded curl symbol and all translations have modulus one. Use spherical comparison near zero in four dimensions. All moments in (1) differ by at most $C/K$ by the finite Gaussian pairing formula, as the covariance entries are uniformly bounded. This finishes (1).

## 4. Consequence on deterministic samples

Take $mh\to L\in(0,\infty)$, or a fixed multiple of this size for a surrounding cube, and restrict to an inner cube with sufficient buffer. Along **every** sequence satisfying (1) the fields have bounded discrete $L^{32}$ norms, their linear entries converge weakly in $L^{32}$ to zero and their quadratic entries weakly in $L^{16}$ to the limiting constants, also for fixed translates and finite linear combinations. Indeed use (1) on disjoint $s$-cubes, approximate continuous tests by constants there and discard terminal strips of relative volume $O(s/m)$ at cost $O((s/m)A^{64})=o(1)$ on the moments. Use the uniform bounds and density for the weak convergence. Equivalently cover the strips by full small cubes when there is a buffer.

The gauge is chosen independently of any tested functions. In particular all these deterministic conclusions remain true if the law is reweighted by a nonnegative density with $L^p$ norm polynomial in $B$ for any fixed $p>1$, except on a set of probability smaller than any fixed inverse power. Use Hölder with the arbitrarily large failure exponent. This gives a version of the empirical estimates stable under polynomial concentration. There is no rate here comparable to the inverse of the full number of sites in a torus with periods exponential in $b$.
