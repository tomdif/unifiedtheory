# Opposite collars in the unpinned periodic law

26 December 2026 (New York) · Proof for review · [Route B MH2K](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2K_EUCLIDEAN_MI_Q4_BIANCHI_AND_EXACT_GHOST.md) · [Information comparison](WILSON_ANTIPODAL_INFORMATION.md) · [Local diffusion](WILSON_LOCAL_FLOW_GAP.md) · [Pressure test](WILSON_PROJECTED_PRESSURE_DENSITY.md)

## 1. A comparison without reflection positivity

Use a common positive cylinder kernel $K(x,y)$ on the two collars, with reference probability $dx$. No symmetry of $K$ or positivity in operator order is required. Assume that the two- and four-cylinder gluings have integrals
$$
 Z_2=\iint K(x,y)K(y,x)\,dx\,dy,\qquad
 Z_4=\int K(x,y)K(y,z)K(z,u)K(u,x)\,dx\,dy\,dz\,du
$$
strictly between zero and infinity. These are temporal lengths $2n,4n$ when one cylinder has length $n$. Put
$$
 w(x,y)=K(x,y)K(y,x)/Z_2,\qquad M(x,y)=\sqrt{w(x,y)}.
$$
For any two probability densities $a,b$ on the collar, including different choices, one has
$$
 \boxed{\displaystyle
 \log\frac{Z_2^2}{Z_4}\ \le\ -4\log\|M\|_{2\to2}
   =2\inf_{a,b}D_{1/2}(a\otimes b\Vert w)
   \le 2D(a\otimes b\Vert w).}                                      \tag{1}
$$
Here $D$ is ordinary relative entropy and $D_{1/2}(p\Vert w)=-2\log\int\sqrt{pw}$. In particular one only needs a product whose relative entropy **to the actual periodic two-collar marginal** is small. The prescribed marginals of that law need not appear in the product. Neither arbitrary deterministic collar values nor a swap interpolation are tested.

Indeed multiply the four factors along a cycle and the four along its reverse. Integrating the geometric mean gives
$$
              Z_2^2 \operatorname{Tr}M^4\le Z_4
$$
by Cauchy–Schwarz and relabeling the reversed cycle. The operator $M$ is real symmetric Hilbert–Schmidt with norm at most one. Its eigenvalues can have either sign. Their fourth powers sum to at least $\|M\|^4$. Since $M$ is entrywise nonnegative, its norm is the supremum of $\langle\sqrt a,M\sqrt b\rangle$ over the probability densities above. Jensen under $a\otimes b$ proves the last inequality. For zero affinity use the infinite convention. The left side can be negative.

For the original reflection-positive time transfer one can write $K=Q^n$ in Perron units. Then $M=Q^n/\sqrt{z(2n)}$, so $-\!2\log\|M\|=Y(2n)$. In this case (1) also proves
$$
            Y(2n)\le D(a\otimes b\Vert w),\qquad
            B(2n)=2Y(2n)-Y(4n).
$$
The operator-norm step in (1) cannot generally improve the coefficient four. For instance use a symmetric rank-two kernel on two points with distinct positive eigenvalues $1,\epsilon$ and constant leading eigenvector. Then $Z_2=1+\epsilon^2$, $Z_4=1+\epsilon^4$ and the ratio of the two sides tends to one as $\epsilon\downarrow0$.

## 2. Starting from the full unpinned law

Suppose $\mu$ is the full law on the $2n$ torus with marginal $w$. If a trial law $\nu$ makes the opposite collars independent, (1) and conditional Jensen imply
$$
              \log(Z_2^2/Z_4)\le 2D(\nu\Vert\mu).                   \tag{2}
$$
A useful weakening allows a shared random variable $J$ in the sampling procedure. It suffices that the two collars be conditionally independent under that procedure given $J$. With $X$ the full output, the chain rule gives
$$
 \log(Z_2^2/Z_4)
      \le 2\mathbb E_J D(\nu_{X|J}\Vert\mu)
       = 2[D(\nu_X\Vert\mu)+I(X;J)].                                \tag{3}
$$
One may instead take $I((X_{\rm left},X_{\rm right});J)$ on the right by applying the chain rule after projecting to the collar variables. For a discrete label this is at most its entropy. A number of shared bits sublinear in the spatial volume is consequently free in the fixed-clock thermodynamic density. A common sector label need not relax between the two collars.

These are upper bounds from variational **trial laws**. They apply to any actual common kernel with the displayed gluings. An effective action chosen separately on two periodic sizes is not by itself such a kernel.

## 3. Action errors in the comparison

Let the actual periodic Hamiltonians be $H_{2n},H_{4n}$. Suppose after a common bulk subtraction they differ from a pair with the above gluings by potentials of uniform absolute values at most $\epsilon_2,\epsilon_4$ respectively. Write $\mu$ for the actual $2n$ law. If $\nu$ has independent opposite collars, then
$$
         B_{\rm actual}(2n)\le 2D(\nu\Vert\mu)+2\epsilon_2+\epsilon_4. \tag{4}
$$
For this constant one should combine the two comparisons before bounding the errors. In fact writing primes for the model with exact gluings,
$$
 D(\nu\Vert\mu')=D(\nu\Vert\mu)+\mathbb E_\nu(H'_{2n}-H_{2n})
                           +\log Z'_{2n}-\log Z_{2n}.
$$
The two length-$2n$ log partition differences cancel when (2) is applied. At $4n$ use $\log Z'_{4n}-\log Z_{4n}\le\epsilon_4$. Only an upper bound on the displayed trial expectation is needed in place of $\epsilon_2$. Equation (3) passes through the same cancellation. If the map from fine to coarse laws has an additional error in the **period ratio**, add that error separately. Extensive normalization constants cancel only when consistent across the periods.

For example take a translation-invariant sum of interactions on integer-time slices with uniformly summable exponential tails in temporal diameter. Require compatible periodization on the two tori, with any winding errors estimated separately. Delete all terms of temporal diameter at least $h=\lfloor n/4\rfloor$. Use collars of width $h$ a half-period apart. Every retained term can be assigned to one arc with its end collars, splitting a term internal to a collar equally between the two incident arcs. The two interiors are conditionally independent. Identical translation of the arc gives the same kernel in the forward time orientation, even if there is no time reflection symmetry. If the discarded norm per site is at most $C e^{-\eta h}$ on both tori, the extra charge in (4) is at most $C' nL^3 e^{-\eta h}$ for spatial side $L$. The trial law and its entropy may use the full untruncated system throughout.

## 4. The pinned argument in MH2K

The cross-ratio expectation in §1.1 of [MH2K](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2K_EUCLIDEAN_MI_Q4_BIANCHI_AND_EXACT_GHOST.md) is exact. There are two formula corrections in the subsequent argument, and a point about the operator norm that is worth making explicit. They do not require reflection positivity.

1. With both geodesics running from $x$ to $y$, the correct sign is
   $$
       f(0,0)+f(1,1)-f(0,1)-f(1,0)
                         =\int_0^1\!\int_0^1 \partial_1\partial_2 f .
   $$
   Already $f(s,t)=st$ distinguishes the signs. Thus for separate boundary interactions and $f=\log K$, the integral of the force covariance has a **plus** sign. The absolute estimate survives.
2. With $d_\mu^*$ the adjoint for $\mu\propto e^{-H}$, the operator on one-forms is
   $$
     d d_\mu^*+d_\mu^* d=\nabla_\mu^*\nabla+\operatorname{Ric}
                                                      +\operatorname{Hess}H .
   $$
   Use either side, counting the curvature and Hessian once. The equality follows by expanding the weighted adjoints as the unweighted adjoints plus contraction against $\nabla H$, commuting covariant derivatives and using $d\,\iota_{\nabla H}+\iota_{\nabla H}d$ on one-forms. This distinction matters in the conjugation estimate.

Here is an elementary justification of the claimed norm bound for integer layers. Let $A$ be the self-adjoint off-diagonal operator connecting times at distances at most $r$, $\|A\|\le M$, and $T$ multiply by the integer layer label. For a unit vector $v$ the real number
$$
     \left\langle v,\tfrac12(e^{ixT}A e^{-ixT}
                                 +e^{-ixT}A e^{ixT})v\right\rangle
$$
is a polynomial $p(\cos x)$ of degree at most $r$ bounded by $M$ for $-1\le\cos x\le1$. For $X>1$, interpolate at $x_j=\cos(j\pi/r)$ with cardinal polynomials $l_j$. The signs of $l_j(X)$ are $(-1)^j$ and $l_0(X)\ge1$ by the product formula. Hence
$$
 |p(X)-p(1)|\le M\left(l_0(X)-1+\sum_{j=1}^r|l_j(X)|\right)
              =M[T_r(X)-1].
$$
The last equality follows by interpolating the Chebyshev polynomial, whose values are $(-1)^j$. Put $X=\cosh\gamma$ and take the supremum over $v$. This proves the symmetrized loss $M(\cosh(r\gamma)-1)$ **in operator norm**, avoiding any assumption that entrywise domination preserves that norm.

Use the actual separation $d$ of the supports of the two force differentials. The weighted covariance bound is $e^{-\gamma d}\|dg_1\|_2\|dg_2\|_2/\rho_\gamma$, using the decaying weight on the right and its inverse on the left. For a literal block collar occupying times $0,\ldots,r-1$ and the next at $n,\ldots,n+r-1$, the first force can extend to $2r-1$ and the second can begin at $n-r$. So $d\ge\max(0,n-3r+1)$ follows from range alone. The exponent $n-2r$ needs the corresponding force-support convention or an adjustment in the prefactor. For fixed $r$ this leaves the large-$n$ rate unchanged.

Finally, a small entrywise bound on individual Hessian blocks at long time separation does not by itself bound their sum over the transverse area. For the nonlocal application one needs a norm or summability estimate, a compatible gluing or truncation across the two periods, and uniform constants in physical units. The [unpinned diffusion criterion](WILSON_LOCAL_FLOW_GAP.md) spells out one alternative.
