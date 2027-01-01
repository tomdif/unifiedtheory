# Exterior prediction and an all-orders expansion for one face

29 December 2026 · Proposed proof for review · [Chart theorem](WILSON_POLYNOMIAL_WILSON_CHARTS.md) · [Separated products](WILSON_SEPARATED_PRICE_EXPANSION.md) · [Spectrum](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md)

## 1. Statements

Use a periodic Gibbs state on $\mathbb Z^4$ for isotropic $SU(2)$ Wilson. Set $B=\sqrt b$, $g=1/B$, $X_f=b(1-\operatorname{Re}U_f)$. Fix arbitrary $K\ge1$, $0<\delta<1/2$, and take $1\le R=2^T\le C B^K$. On a cube centered near $f$ of side a sufficiently large fixed multiple of $R$ let $\mathcal E$ be any information exterior to the cube. Use its own rooted Coulomb chart and
$$
              L_{f,R}=\tfrac12|(d M_T a)_f|^2,\qquad
              d_0(R)=\tfrac32(d M_T^2 C d^*)_{ff}.
$$
Here $C=P/\lambda$ inside the kernel is the one-color free transverse covariance. Write $\circ$ for centering by the ordinary expectation.

There are numerical constants $c_{2j}$ independent of the state, face, $K,\delta$ and prediction radius, with $c_0=3/4$. For any fixed $J\ge0$ we obtain
$$
 \boxed{\begin{aligned}
 \|L_{f,R}\|_p&\le C_p R^{-4},\\
 \|\mathbb E[X_f^\circ-L_{f,R}^\circ\mid\mathcal E]\|_p
                                 &\le C_p B^{-1+\delta} R^{-4},\\
 \left\|\mathbb E[X_f-L_{f,R}\mid\mathcal E]+d_0(R)
                  -\sum_{j=0}^J c_{2j} b^{-j}\right\|_p
                 &\le C_p(B^{-1+\delta}R^{-4}+b^{-J-1}).
 \end{aligned}}                                                       \tag{1}
$$
The fixed margins and constants may depend on all the fixed parameters including $J$. In particular by taking $K$ sufficiently large,
$$
                \mathbb E X_f=\sum_{j=0}^J c_{2j} b^{-j}
                                             + O_J(b^{-J-1}).        \tag{2}
$$
All claims here are at fixed order. Convergence of the infinite series is not asserted.

## 2. Proof

Use $\omega=\delta/8$ and $D_0=6(K+J+2)$ in [the weak comparison](WILSON_JOINT_WEAK_ESTIMATE.md#1-parameters-and-claim). Its hypotheses on the chart hold by [the polynomial chart theorem](WILSON_POLYNOMIAL_WILSON_CHARTS.md#1-claim), which gives the first line of (1) as well. In particular the smooth cutoff and the rooted chart can be taken from the individual cube before conditioning. Let $N=\lceil4D_0+12\rceil$ and $h_s=[X_f]_s$ be the joint insertion through order $N$. The identity gives
$$
 \partial_s \mathbb J_\mathcal E[h_s(Z_s)]
    =\mathbb J_\mathcal E[R_s^h(Z_s)
                        +\mathcal D_{\dot A_s}(h_s,E_s)(Z_s)]
                                     +O_p(B^{-\infty}) .
$$
Its integral is $O_p((1+\log B) B^{-D_0})$ by (2) and (3) of the weak comparison. The time-zero Taylor error of the price is bounded in every fixed moment by $C_N B^{-N-1+(N+3)\omega}$ up to negligible errors. At the terminal time the nonconstant terms at positive orders cost $O_p(B^{-1+\delta/2}R^{-4})$. This uses the second line of (2) there **after** the normalized odd integration. Only the order-zero polynomial and the ordinary constants at positive orders remain.

Integrating the real noise $\eta_T$ in the order-zero term yields $L_{f,R}$ plus
$$
         \tfrac32(d(C_T+C_T M_T)d^*)_{ff}
                  =\tfrac34-d_0(R),\qquad 0\le d_0(R)\le C R^{-4}
$$
by the free projection, the filter bound and $C_T=(1-M_T)C$. By [the mark constant estimate](WILSON_JOINT_POWER_COUNTING.md#4-a-single-plaquette) the coefficient of $g^{2j}$ in $h_T(0)$ for $j\ge1$ differs from its limit $c_{2j}$ by $O_j((1+\log R)^{C_j} R^{-4})$. At odd orders it vanishes. Multiplication by at least $B^{-2}$ makes the sum of these errors $O(B^{-1+\delta}R^{-4})$. Coefficients are consistent as $N$ increases by the formal construction. Translation and coordinate symmetries give the same limits for all faces.

Consequently
$$
 \mathbb E[X_f-L_{f,R}\mid\mathcal E]
       =\sum_{j=0}^{\lfloor N/2\rfloor} c_{2j} b^{-j}
                -d_0(R)+O_p(B^{-1+\delta}R^{-4}).
$$
The powers in the integrated and initial errors are sufficient since $R\le C B^K$. Centering **before** discarding any of these constants gives the second line of (1). Truncation at $J$ gives the last. Take $R=B^K$ with $4K\ge 2J+2$ to deduce (2). By uniqueness the first coefficients agree with those from [the shorter interval](WILSON_LONGER_ENERGY_PREDICTION.md#3-comparing-choices-of-scale) whenever both conclusions apply. No derivative with respect to a parameter of a selected infinite-volume state was needed.

## 3. Pressure

Let $f$ be the infinite-volume pressure per site in the negative-price convention. Then for every fixed $J\ge0$,
$$
 \begin{aligned}
 -f'_\pm(b)&=6\sum_{j=0}^J c_{2j} b^{-j-1}+O_J(b^{-J-2}),\\
 f(b)&=-\tfrac92\log b+C_*+
                 6\sum_{j=1}^J\frac{c_{2j}}j b^{-j}+O_J(b^{-J-1}).
 \end{aligned}                                                       \tag{3}
$$
Indeed at a point of differentiability of the convex pressure, secants squeeze the finite periodic derivatives to that derivative. A subsequential local limit of the periodic laws is a periodic Gibbs state at this fixed $b$. The six terms in the negative derivative are its means of $X_f/b$ in the six orientations. Apply (2), then take one-sided limits through differentiability points using uniform bounds. Integration to infinity after removing the leading logarithm gives the second formula with the same constant at every order. This does not authorize pointwise higher differentiation of the asymptotic remainder.

