# A leading covariant energy bound on large boxes of the actual fields

27 December 2026 · Proof for review · [Independent rotations](WILSON_ISOTROPIC_ROTATION_NOISE.md) · [Interior Wilson modes](WILSON_INTERIOR_GAUSSIAN_MODES.md) · [Gradient application](WILSON_GRADIENT_FLOOR.md)

## 1. Two laws

Work on a rectangular four-torus, either with the full adjoint difference energy in dimension $d=4$ or with the spatial one in dimension $d=3$ on one or several time slices. Use these two choices of law and parameters,
$$
 \begin{array}{c|cc}
     & B & a\\ \hline
   \text{conditionally independent isotropic observations}
           &\text{upper bound on the concentrations}& 8(d-1)\\
   \text{ordinary Wilson}&b&8(d-1)G_4 .
 \end{array}                                                         \tag{1}
$$
The first law allows the arbitrary predictors of [the independent-rotation estimate](WILSON_ISOTROPIC_ROTATION_NOISE.md#1-a-bound-uniform-in-all-predictors). All probabilities in this case can be taken **conditional** on the predictors. The second uses the original homogeneous [Wilson law and $G_4$](WILSON_INTERIOR_GAUSSIAN_MODES.md#1-an-internal-test-in-three-or-four-dimensions).

For each $0<\epsilon<a$ there are constants $\rho,c>0$ and $B_0$ such that for $B\ge B_0$ the following holds. Set $L=\lfloor\rho\sqrt B\rfloor$. Take all periods at least $L$ and any deterministic disjoint family of boxes $\Lambda$ with $d$ sides in $[L,2L]$, each lying on one slice if $d=3$. For the least Neumann eigenvalues in these boxes,
$$
    \boxed{\displaystyle
       \Pr\{B\lambda_\Lambda<a-\epsilon
                          \text{ for every }\Lambda\in S\}
                       \le \exp(-c B^{d/2}|S|)}                     \tag{2}
$$
for every subset $S$. Constants can depend on $\epsilon,d$ and the choice of law. In the case $d=3$ with one slice and independent rotations the time length need not meet the length bound. In particular for a partition into boxes, with $J_\Lambda$ the failure indicator in (2), simultaneously for all vector fields $f$,
$$
  \mathcal D_U(f)\ \ge\
       \frac{a-\epsilon}{B}
                   \left(\|f\|^2-\sum_\Lambda J_\Lambda
                                             \|f\|_\Lambda^2\right). \tag{3}
$$
For $d=3$ sum over the slices under consideration. Summing (3) for several copies of the color vector uses the same indicators.

## 2. Probability on the fixed inner cubes

Fix a small $\delta_1>0$ and divide each box into disjoint $l^d$ cubes using a fixed integer $l$, leaving the last strips of width less than $l$ uncovered. On a small cube $Q$ mark $B\lambda_Q<a-\delta_1$. For any prescribed $p_*>0$ one can take $l$ sufficiently large, then $B$ sufficiently large, so any specified collection of $m$ small cubes is entirely marked with probability at most $p_*^m$ when $d=4$ or in one spatial slice. For independent observations this follows immediately by conditional independence and [the uniform bound (1)](WILSON_ISOTROPIC_ROTATION_NOISE.md#1-a-bound-uniform-in-all-predictors).

For Wilson, first restrict to collections for which the surrounding cubes $\Omega$ of [the interior proof](WILSON_INTERIOR_GAUSSIAN_MODES.md#1-an-internal-test-in-three-or-four-dimensions) are disjoint with a gap of at least two. Condition on all links except their free lists. The interiors are conditionally independent by the plaquette geometry. For each boundary satisfying (1) of that proof the failure probability is at most $\eta$, for any fixed $\eta$ taken before choosing $l$, then choosing the boundary tolerance $\delta$ and lower threshold on $B$. For a subset of $j$ boundaries failing this tolerance, the probability of those failures is at most $e^{-c_\delta b j}$ for sufficiently large $b$. Indeed at least one face per such boundary has $1-\operatorname{Re}U_p>\delta^2/2$, and using all their disjoint boundary squares in [the joint face price estimate (1)](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) costs at most $e^{C_l j}$ in the moment. Splitting by the failed boundaries gives the total upper bound $(\eta+e^{-c_\delta b})^m$.

The constant number of colors needed to recover a general list in four dimensions, or in one spatial slice, is independent of $l$. Indeed the lower corners of disjoint small cubes have periodic maximum distance at least $l$, so at most $C_d$ of them are within $5l$ of one corner by packing. Color their proximity graph greedily and retain a largest color. In the preceding calculation choose $\eta$ so $(2\eta)^{1/(C_d+1)}\le p_*$, and then $b$ large. This proves the claimed estimate without an assumption on the distribution of the exterior. It also works simultaneously on different slices separated from one another by more than $5l$ in time. The common size condition ensures embedding of the surrounding cubes when $B$ is sufficiently large.

## 3. A scalar comparison on a box

A box is called regular if the total fraction of uncovered or marked vertices in it is at most $\beta$, a fixed small positive number. The strips have volume fraction at most $d l/L$, less than $\beta/2$ for large $B$. If every box in a list $S$ fails regularity there must therefore be at least a fraction $\beta/2$ marked among the full small cubes in their union. The total number $m$ of these cubes is at least $c_l L^d |S|$. Summing the estimate of §2 over subsets gives at most
$$
                    2^m p_*^{\beta m/2}\le e^{-m}
$$
by the choice of $p_*$ after fixing $\beta$. For $d=3$ if the time slices are unrestricted, first color the time circle for distance $5l$ in at most $10l+1$ colors. Retain a color carrying a largest number of boxes from $S$. Only a constant depending on $l$ is lost in the final rate.

On a regular box with exceptional sites $A$, take the scalar amplitude $u=|f|$ and its box mean $\bar u$. The free-end scalar Poincaré estimate gives
$$
       \sum_A |f|^2\le 2|A|\bar u^2+2\sum_\Lambda (u-\bar u)^2
             \le 2\beta\|f\|_\Lambda^2+C L^2\mathcal D_{U,\Lambda}(f).
$$
Indeed the first nonzero eigenvalue of the scalar path Laplacian on $n$ vertices is $4\sin^2(\pi/(2n))$ by the cosine basis, and the product uses the least of the path gaps. Differences of amplitudes are bounded by the corresponding transported differences. Retain just the internal bonds in the unmarked small cubes. It follows that
$$
         B\lambda_\Lambda\ge
              \frac{(a-\delta_1)(1-2\beta)}
                        {1+C(a-\delta_1)L^2/B}.
$$
Choose $\delta_1,\beta,\rho$ small enough in terms of $\epsilon$ for this to be at least $a-\epsilon$, and choose all thresholds in the order specified above. This proves (2). Dropping bonds crossing the partition proves (3).

## 4. Implication and restriction

A union bound gives the same lower bound on the whole torus without the subtraction in (3), except with probability at most the number of boxes times $e^{-c B^{d/2}}$. In particular it holds with probability tending to one if the log volume is $o(B^{d/2})$, including periods exponential in $B$ with a bounded exponent coefficient. There is no uniform positive lower bound on the least eigenvalue at arbitrary volume and fixed $B$, as shown by [nearly flat patches](WILSON_COVARIANT.md#5-why-a-uniform-spectral-floor-would-be-too-much-to-ask). The result for the Wilson law is a one-sided bound at the stated growing lengths. Sharpness of the coefficient in the ordered local limit with identity boundary is proved [separately](WILSON_CYCLE_COVARIANCE_TRACE.md#5-sharpness-for-an-identity-boundary).

These estimates do not replace the Yang–Mills transfer by a random adjoint scalar. In particular the order $1/b$ cost in (3) is in a different quadratic form from a physical transfer gap.
