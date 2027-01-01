# Conditional Wilson energy prediction beyond the square-root scale

29 December 2026 · Proposed proof for review · [Overview](WILSON_COMPACT_GAUSSIAN_FLOW.md) · [Flow error](WILSON_FUTURE_ERROR_ESTIMATE.md) · [Products](WILSON_BEYOND_ROOT_PRODUCTS.md)

## 1. Conditional replacement

Use $b=B^2$, $g=1/B$ in the ordinary isotropic four-dimensional $SU(2)$ Wilson law, with $X_f=b(1-\operatorname{Re}U_f)$. Let
$$
       13\lfloor B^{99/100}\rfloor\le R=2^T\le C B^{51/50}.
$$
Use a whole-lattice periodic Gibbs state, or even periods at least $C_* R\log(2b)$. Around the face take an open cube of side a sufficiently large fixed multiple of $R$, with room for all the insertions of [the finite iteration](WILSON_FUTURE_ERROR_ESTIMATE.md#2-iteration-in-the-weak-equation). The chart and moment inputs are the [inverse-distance bound](WILSON_SUPERLINEAR_LOG_ROWS.md) and the primitive and cutoff consequences there. Use external information $\mathcal E$ beyond this cube, enlarging by a layer if necessary. For the [filter $M_T$](WILSON_SMOOTH_LINK_SHELLS.md#1-filters) in this chart define
$$
       L_{f,R}=\tfrac12|(d M_T a)_f|^2,\qquad
                Y^\circ=Y-\mathbb E Y .
$$
The square is independent of choice of root, with the cutoff as usual. In every fixed probability moment we claim
$$
 \begin{aligned}
   \|L_{f,R}\|_p &\le C_p R^{-4},\\
   \left\|\mathbb E[X_f^\circ-L_{f,R}^\circ\mid\mathcal E]\right\|_p
       &\le C_p B^{1/10}\left(B^{-5}+B^{-2}R^{-3}+B^{-1}R^{-4}\right)
                \le C'_p B^{-4/5} R^{-4}.                          \tag{1}
 \end{aligned}
$$
The energy is measured at **one** face. Only the replacement uses a test row. This control of the exterior prediction concerns the Wilson law, with an error in probability norm over the original law.

## 2. Proof

Apply (1) of [the interpolation identity](WILSON_FUTURE_TEST_IDENTITY.md#1-identity) with no later test, using the polynomial $f_s$ of the [finite expansion](WILSON_RUNNING_POLYNOMIALS.md). Its derivative in expectation is the expectation of
$$
                       R_s^f(Y_s)+ k_s E_s
$$
up to negligible errors in the notation of [the iteration proof](WILSON_FUTURE_ERROR_ESTIMATE.md#1-sizes-and-residuals). The integrated conditional error is bounded by $C_p B^{1/20}(B^{-5}+B^{-2}R^{-3})$, by (1) and (3) there and the logarithmic time interval. At time zero the local face polynomial differs from $X_f$ by $O_p(g^5)$, by Taylor expansion and bounded moments of individual logs, with the chart complement negligible.

At time $T$ use (1) of [the marked estimate](WILSON_RUNNING_PRICE_BOUNDS.md#1-statement-and-first-order) on the nonconstant parts of the four positive orders. Their combined moment norm is bounded by
$$
       C_p B^{1/20}\big(g R^{-4}+g^2 R^{-3}
                              +g^3 R^{-3}+g^4 R^{-2}\big),
$$
by the higher moment allowance of the norm calculation. The last term is dominated by the second since $g^2R\le C$. The order-zero nonconstant part gives $L_{f,R}$ plus an independent Gaussian variance after integrating out $\eta_T$. Its norm bound follows by the first-difference estimate for $M_T a$ in [the shell proof (6)](WILSON_SMOOTH_LINK_SHELLS.md#3-an-auxiliary-gaussian-family). Subtract the ordinary expectation to eliminate all constants. This proves (1), since $R^4 B^{-5}\le C B^{-23/25}$ and $R B^{-2}\le C B^{-49/50}$.

## 3. An additional coefficient of the ordinary mean

There exist real numbers $c_2,c_4$ independent of the exterior law and the marked orientation such that
$$
  \boxed{\displaystyle
   \left\|\mathbb E[X_f\mid\mathcal E]-
                 \left(\tfrac34+c_2/b+c_4/b^2\right)\right\|_p
                                                    \le C_p R^{-4}.} \tag{2}
$$
In particular at $R=B^{51/50}$ the error is $O_p(b^{-51/25})$. The coefficient $c_2$ agrees with the earlier [ordinary mean calculation](WILSON_SUBLINEAR_ACTION.md#4-the-deterministic-coefficient).

Indeed, before centering in §2, the order-zero constant including the last Gaussian variance is
$$
       \tfrac32\left[d(1-M_T^2) C d^*\right]_{ff}
                                 =\tfrac34+O(R^{-4}),
$$
since $(d C d^*)_{ff}=1/2$ by symmetry and rank three at nonzero momentum among six orientations, and the $M_T^2$ integral costs $O(R^{-4})$. The positive-order constants vanish at odd orders by parity of field degree. Write $k_2(R),k_4(R)$ for the even constants at the terminal time, with the inverse gradient cutoff length also $R$. These coefficients are deterministic, independent of the chosen surrounding volume and $B$ at fixed $R$, and invariant under permutation of the axes. This gives (2) with $k_2(R),k_4(R)$ in place of $c_2,c_4$.

For large $R$ and $R'\in[R,2R]$, use the two stencils at both $B_0=R^{50/51}$ and $2B_0$ on large auxiliary periodic cubes. Both stencil sizes are admissible for each parameter by the fixed multiplicative slack. Comparing the ordinary means yields for $\Delta k_j=k_j(R)-k_j(R')$
$$
             |B^{-2}\Delta k_2+B^{-4}\Delta k_4|\le C R^{-4}
                 \qquad(B=B_0,\,2B_0).
$$
Inverting the two by two system gives $|\Delta k_j|\le C B_0^j R^{-4}$ for $j=2,4$. Both powers of $R$ are strictly negative, including $4(50/51)-4=-4/51$. Therefore both coefficients have limits $c_j$, with errors bounded by $C R^{50j/51-4}$ by dyadic summation and intermediate comparison. Since $B\ge c R^{50/51}$ for every allowed stencil, this proves (2). The identification of $c_2$ follows also by uniqueness of the coefficient of $b^{-1}$ on auxiliary periodic cubes supporting both estimates.

No evaluation of $c_4$ or assumption of a convergent weak-coupling series is needed. These conclusions concern the stated finite orders and period margins. The continuum gap question requires control on much larger scales.

