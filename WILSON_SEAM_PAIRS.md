# Two successive ball averages improve the seam gap without frustration

25 December 2026 AST · Proof for review · [Single-color calculation](WILSON_SEAM_BIPARTITE.md) · [Averaged field criterion](WILSON_SEAM_AVERAGE.md) · [Rational verification](scripts/wilson_seam_pairs.py) · [Record](data/wilson_seam_pairs.json)

## 1. The result

Use the unit three-sphere spins, orthogonal edge transports and linear fields of [the averaged seam problem](WILSON_SEAM_AVERAGE.md#1-scope-and-numerical-statements), with $|h_i|\le(6-d_i)g$ at degree $d_i$. Assume a finite simple bipartite graph of maximum degree six on which two distinct vertices of one color share at most two neighbors. This includes an even cubic torus of side at least four, with any subset of spins removed and frozen at arbitrary values. Straight two-step paths can have a partner on a side-four circle. Turning paths have two intermediate sites on the full lattice. Deletion cannot increase these counts.

**Theorem for review.** The following lower bounds hold uniformly over the graphs above, their sizes, all admissible fields and all orthogonal transports. No condition on plaquette frustration or on the connection Laplacian is needed.

| Range | Single-spin heat bath, rate one per site | Gradient diffusion |
|---|---:|---:|
| $0\le g\le0.740$ | 0.000992588 | 0.002977764 |
| $0\le g\le0.744$ | 0.000295365 | 0.000886097 |
| **$0\le g\le0.7453$** | **0.000018522** | **0.000055567** |

These are conditional seam estimates, with $g=bs$ in the Wilson seam experiment. The [previous estimate](WILSON_SEAM_BIPARTITE.md) through $0.7305$ on the full cubic torus allowed arbitrary external fields. Its bound through $0.720$ for arbitrary degree-six bipartite graphs covers the start of this table. The present gain uses two changes.

* Use both conditional singular functions in the pair argument. Instead of taking the largest derivative at a single value of the opposite spin, average its square over a second solid ball.
* Before completing the row estimate, use all the deletions of one of the five other neighbors at once. Their squared remaining fields cannot all vanish.

Neither step establishes a gap of the four-dimensional transfer operator. The exterior conditional mean and the rest of the interpolation in [the Wilson test](WILSON_SEAM_POISSON.md) still need control.

## 2. A radial improvement on the solid ball

Use a linear tilt of magnitude $t$ on $S^3$ with mean map $m(v)=p(|v|)v$ and $p=I_2/(t I_1)$. Write $P=4p(t)$, $Q=4(p(t)+t p'(t))$. The normalized derivative $4Dm(v)$ has eigenvalue $Q$ along $v$ and $P$ in the three transverse directions, with $0\le Q\le P\le1$. We will use
$$
  1-P^2\ge\frac{t^2}{12+9t^2/8},\qquad
  \frac{P^2-Q^2}{t^2}\ge
               \frac1{6(1+t^2/16)^2(1+t^2/24)^2}.                  \tag{1}
$$
Use continuous values at zero. The first inequality is [equation (2) there](WILSON_SEAM_BIPARTITE.md#2-two-one-spin-estimates).

Here is a derivation of the second one. With $p_d(t)=I_{d/2}(t)/(t I_{d/2-1}(t))$ use $p_d=(d+t^2 p_{d+2})^{-1}$ and $p_d'\le0$, $p_d(0)=1/d$. The monotonicity follows from the ball-to-surface integral ratio as in [the one-spin proof](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt), with radial power $d-1$. Differentiation gives $-p_d'/t\le2p_d^2p_{d+2}$, and
$$
    -p'/t=2p^2(p_6+t p_6'/2)\ge12p^2p_6^2
                                      \ge12/(24+3t^2/2)^2.
$$
Indeed $p_6+t p_6'/2\ge p_6-t^2p_6^2p_8=6p_6^2$ and $(p p_6)^{-1}=24+t^2(1+4p_8)$. Hence $(P-Q)/t^2\ge48/(24+3t^2/2)^2$.

We also have $(P+Q)/2\ge P^2$. By the radial equation $tp'=1-4p-t^2p^2$ this is equivalent to $p\le U=1/(1+\sqrt{9+t^2})$. For $R=\sqrt{9+t^2}$,
$$
       tU'-1+4U+t^2U^2=U^2(R-3)^2/R\ge0 .
$$
The derivative of $t^4(U-p)$ plus $t(U+p)$ times that expression $t^4(U-p)$ is nonnegative. Its starting value is zero, proving the comparison. Finally $P\ge1/(1+t^2/24)$ by recurrence. Multiplication proves (1).

Let $\mu_H$ denote a linear tilt of magnitude $H$ on $S^3$, $\beta_H$ the corresponding tilt on the unit solid four-ball. Directions are left implicit. We use the trace inequality
$$
      \operatorname{Var}_{\mu_H} f\le
                        p(H)\int|\nabla\widetilde f|^2\,d\beta_H      \tag{2}
$$
for any smooth extension, with ordinary Euclidean gradient. The law $\beta_H$ is the four-coordinate projection of a tilted uniform unit sphere in six dimensions. For $X$ of this law,
$$
       |\mathbb E X|\le H/6,\qquad \mathbb E|X|^2\ge2/3,\qquad
       \operatorname{Cov}X\succeq (1/6-H^2/96)I.                    \tag{3}
$$
The smallest covariance eigenvalue is $p_6+H p_6'$. Use $p_6\ge1/(6+H^2/8)\ge1/6-H^2/288$ and $-p_6'/H\le1/144$. The second moment follows by subtracting the two omitted transverse moments from one.

Throughout a verification interval $g_0\le g\le G$ put
$$
 \begin{split}
 s(H)&=4p(H),\qquad q(H)=1-\frac{H^2}{24+3H^2/2}\ \ge s(H),\\
 z(r,H)&=\frac{r^2+2g_0^2/3-rGH/3}{12+9(r+G)^2/8}\\
       &\hspace{13mm}+\frac{g_0^2(1-H^2/16)}
                    {36(1+(r+G)^2/16)^2(1+(r+G)^2/24)^2}.
 \end{split}                                                       \tag{4}
$$
For any $|v|=r$, unit direction $a$ and orthogonal $O$,
$$
             \mathbb E_{\beta_H}|4Dm(v+gOX)a|^2\le 1-z(r,H).       \tag{5}
$$
With $W=v+gOX$, $t=|W|$, the loss is $1-P^2+(P^2-Q^2)(a\cdot W)^2/t^2$. Bound both denominators in (1) at $r+G$. Use (3) for $\mathbb E|W|^2$ and $\mathbb E(a\cdot W)^2\ge\operatorname{Var}(a\cdot W)$. Each loss is itself nonnegative, so negative lower bounds in (4) cause no difficulty.

## 3. Differentiating the marginal of one color

Let the colors be $A,B$, and integrate out the conditionally independent spins of $B$. For $i\in A$ and fixed other spins of $A$ put
$$
 v_j=h_j+g\sum_{l\sim j,\ l\ne i} O_{jl} X_l,\qquad
       r_j=|v_j|\le5G,\qquad j\sim i .
$$
The conditional density of $x=X_i$ includes the linear field $h_i$ and the factors $Z(v_j+g O_{ji}x)$, with $Z$ the spherical normalizer. All these definitions still make sense if one other spin $y=X_k$ is anywhere on its closed ball. Subtract the tangent in the scalar $v_j\cdot O_{ji}x/r_j$ at zero of each log factor on the sphere, as in [the earlier marginal calculation](WILSON_SEAM_BIPARTITE.md#3-the-marginal-on-one-color). The new linear tilt has length $H_i\le6G$, since the tangent contributes at most $g r_j p(\sqrt{r_j^2+g^2})\le g$ per neighbor. The negative remainders are bounded in magnitude by $d(r_j)(v_j\cdot O_{ji}x/r_j)^2$ with the zero term omitted at $r_j=0$, where
$$
 d(r)=\frac{G^2r^2}{36}\left(\frac2{8+r^2+G^2}
                               +\frac1{8+(r-G)^2}\right),\qquad
 D_i=\sum_{j\sim i}d(r_j)\le M=\tfrac12G^2(1+G^2/8).
$$
Here we used the increase in coupling of the remainder bound, and $d$ increases up to $5G$ as $5G<G+8/G$. The conditional variance of a test is bounded by its variance under $\mu_{H_i}$ times
$$
                     [1-(1-3s(H_i)/4)D_i]^{-1}.                    \tag{6}
$$
Indeed the remaining unnormalized weight is at most one and its normalization is at least the bracket by $e^{-u}\ge1-u$ and the upper bound $1-3p(H_i)$ on a directional second moment. Taking the variance about the old mean gives (6).

Fix a pair $i,k$ in $A$ and hold the other $A$ spins fixed. Write $J$ for their common neighbors, $\ell=|J|$. The pair is conditionally independent when $\ell=0$. Otherwise $\ell=1$ or $2$. For $j\in J$ write
$$
      v_j=w_j^{\rm vec}+g O_{jk} y,\qquad w_j=|w_j^{\rm vec}|\le4G.
$$
Let $K_i f(y)$ denote the conditional mean of $f(x)$ given $y$, extended by the same formula to the entire $y$ ball. Let $L_i(y)$ be the solid-ball probability for the tangent tilt just obtained at site $i$. Use $K_k,L_k$ in the opposite direction. We write $H_i=H_i(y)$ and $s_i=s(H_i)$.

For any smooth ball extension of $f$ the derivative satisfies
$$
 |\nabla K_i f(y)|^2\le
 \left(\frac{g^2\ell}{16}\right)^2
 \frac{s_i^2}{[1-(1-3s_i/4)D_i]^2}
       \left(1-\frac1\ell\sum_{j\in J}z(r_j,H_i)\right)
                                  L_i(y)|\nabla f|^2.              \tag{7}
$$
In fact differentiate in a unit direction $\xi$. The derivative is the conditional covariance of $f$ with the sum of the scores $g(O_{jk}\xi)\cdot m(v_j+gO_{ji}x)$ for $j\in J$. Apply (6) and (2) to both variances in the covariance bound. The Euclidean gradients of those scores have mean squares bounded by $g^4(1-z)/16$ under $L_i$ by (5), and the squared norm of their sum is at most $\ell$ times the sum of the squares. This gives (7), uniformly in $\xi$.

## 4. Use both conditional singular functions

Write $\rho$ for the maximal correlation of the conditional pair. If it is positive, take centered singular functions satisfying
$$
               \rho f_k=K_i f_i,\qquad \rho f_i=K_k f_k .
$$
Such functions exist and are smooth by the compact integral kernels with strictly positive smooth densities on the spheres. Extend each function to its ball by the indicated right side divided by $\rho$, using the other function's boundary values. Then the identities hold on the balls and (2) applies to precisely those extensions. Define two finite positive numbers by
$$
       N_i=\sup_{|y|\le1}\sqrt{s_i(y)}\, L_i(y)|\nabla f_i|^2,
          \qquad N_k=\sup_{|x|\le1}\sqrt{s_k(x)}\, L_k(x)|\nabla f_k|^2 .
$$
Positivity follows from nonconstant boundary values and the strictly positive interior measures.

Use $A_*=563/1000$. For $D\in[0,M]$ and $0<s\le1$,
$$
 \frac{s^{3/2}}{[1-(1-3s/4)D]^2}
                  \le\frac{s}{(1-D/4)^2}\le s(1+A_*D).             \tag{8}
$$
In these intervals $M\le4/13$, so $3D/(4-D)\le1/4$. The first denominator before squaring is $(1-D/4)[1-\frac{3D}{4-D}(1-s)]$, whose bracket is at least $s^{1/4}$ by concavity at one. The second comparison follows from convexity of $(1-D/4)^{-2}$ and the verified upper bound at $M$.

The following scalar tests are checked in §6. Write
$$
        F(r)=a+\frac{b r^2}{1+c r^2},\qquad
        J_0(w)=f+\frac{t w^2}{1+u w^2},
$$
where the coefficient $f$ is unrelated to a singular function. Both functions have values in $[0,1)$ on their required intervals. For $0\le H\le6G$, $0\le r\le5G$, $0\le w\le4G$,
$$
 \begin{split}
   q(H)(1-z(r,H)+2 A_*d(r))&\le 1-F(r),\\
   \sqrt{q(H)}\left(1-a-
         b\frac{w^2+2g_0^2/3-GwH/3}{1+c(w+G)^2}\right)&\le1-J_0(w).
 \end{split}                                                        \tag{9}
$$

Use (7) on $K_i f_i$ and bound $L_i(y)|\nabla f_i|^2$ by $N_i/\sqrt{s_i}$. Now (8) leaves the factor $s_i(1+A_*D_i)$. In making the following expansion use the **actual nonnegative losses** in (5) before replacing them by (4). In particular the actual averaged normalized score bound
$$
       R_i(y)=\frac1\ell\sum_{j\in J}
                L_i(y)|4Dm(v_j+gO_{ji}X)O_{jk}\xi|^2
$$
is at most one and at most $1-\ell^{-1}\sum z$. Hence
$$
 \begin{split}
  s_i(1+A_*D_i) R_i(y)
   &\le \frac{s_i}{\ell}\sum_{j\in J}
                 (1-z(r_j,H_i)+\ell A_*d(r_j))
                      +A_*\sum_{j\sim i,\ j\notin J}d(r_j)\\
   &\le 1-\frac1\ell\sum_{j\in J}F(r_j)
                      +A_*\sum_{j\sim i,\ j\notin J}d(r_j).          \tag{10}
 \end{split}
$$
All the last summands, outside $J$, are independent of $x,y$.

Take the $L_k(x)$ average in $y$ of this derivative estimate, multiply by $\sqrt{s_k(x)}$ and use (3). Under this second ball average
$$
   r_j\le w_j+G,\qquad L_k(x) r_j^2\ge w_j^2+2g_0^2/3-Gw_j H_k(x)/3 .
$$
This is where averaging before taking the supremum matters. The second test of (9) now yields $\rho^2 N_k\le b_{ik}^2 N_i$ with
$$
 b_{ik}=\frac{g^2\ell}{16}
   \left(1-\frac1\ell\sum_{j\in J}J_0(w_j)
                          +A_*\sum_{j\sim i,\ j\notin J}d(r_j)\right)^{1/2}.
                                                                        \tag{11}
$$
To justify increasing $\sqrt{s_k}$ to $\sqrt{q(H_k)}$, first note that the averaged $1-F$ is nonnegative. Its upper bound from the denominator estimate is therefore nonnegative too. Set $b_{ik}=0$ for $\ell=0$.

The analogous inequality with $i,k$ reversed gives $\rho\le\sqrt{b_{ik}b_{ki}}$. Importantly each coefficient in (11) is independent of **both spins of the pair**. Thus it can be used before integrating the conditional two-projection inequalities.

## 5. Sum all deletions before taking the row bound

Fix a vertex $i$ and an arbitrary actual configuration of its color. For each $j\sim i$ write $n_j=d_j^{\rm graph}-1\le5$, counting other neighbors of $j$ in $A$. Write $v_j,r_j$ for the actual values as in §3. For a two-step path $i,j,k$ the corresponding $w_j$ of (11) is
$$
                        w_{jk}=|v_j-gO_{jk}X_k|.
$$
If $n_j=5$, there is no external field at $j$ and every $X_k$ has norm one. Therefore
$$
       \frac15\sum_{k\sim j,\ k\ne i} w_{jk}^2
                            = g^2+\tfrac35 r_j^2.                    \tag{12}
$$
This identity would be lost by allowing a new configuration of the other four spins for each path separately.

There are $P=\sum n_j\le30$ paths. Use Cauchy–Schwarz on (11), counting a square root once for each of the $\ell$ paths to that endpoint:
$$
     \left(\sum_{k\ne i} b_{ik}\right)^2
        \le (g^2/16)^2\,30
       \sum_{j\sim i}\left[
                n_j-\sum_{k\sim j,\ k\ne i}J_0(w_{jk})
                                  +(30-n_j) A_* d(r_j)\right].       \tag{13}
$$
For a fixed $j$ the term $A_*d(r_j)$ occurs only for endpoints for which $j$ is not shared. At least the $n_j$ paths through $j$ are excluded, hence the coefficient $30-n_j$. The remaining sums in (13) count each $J_0(w_{jk})$ exactly once.

In the verification below the number $R$ satisfies $4+30 A_* d(5G)\le5R$, covering $n_j\le4$. For $n_j=5$ use (12) and $w_{jk}\le\min(r_j+G,4G)$. Our last scalar test is
$$
       1-f-\frac{t(g_0^2+3r^2/5)}{1+u\min((r+G)^2,16G^2)}
                          +5 A_* d(r)\le R,\qquad 0\le r\le5G.        \tag{14}
$$
It gives the same $5R$ bound on the bracket. Thus at every configuration
$$
             \sum_{k\ne i}b_{ik}\le\frac{30 G^2}{16}\sqrt R<1 .       \tag{15}
$$

For completeness, on the $A$ marginal let $Q_i$ subtract the conditional mean at site $i$. In the pair conditional space the two-projection estimate gives
$$
  2\Re\langle Q_i f,Q_k f\rangle\ge
                     -b_{ik}\|Q_i f\|^2-b_{ki}\|Q_k f\|^2.
$$
Indeed the common orthogonal complement of the two single-spin subspaces gives a nonnegative contribution, and on the rest the off-diagonal angle bound is the maximal correlation, as in [the projection proof](WILSON_STAR_RETURN_GAP.md#3-a-weighted-estimate-on-the-invariant-functions). Use (11) and weighted arithmetic-geometric mean. Integrate the inequalities and sum, applying (15) pointwise. The generator $\sum Q_i$ on this marginal then has gap at least $\epsilon=1-(30 G^2/16)\sqrt R$. Its only zero vectors are constants by equivalence to finite product measure. The [star comparison](WILSON_SEAM_BIPARTITE.md#5-from-rows-to-gaps) returns to the full graph and gives
$$
     \mathrm{gap}_{\rm HB}\ge \frac{\epsilon\tau}{6+\epsilon\tau},
                       \qquad\tau=1-2.45G/4.
$$
It uses only degree at most six, conditional independence on the other color and the two-spin correlation bound $G/4$ with arbitrary linear tilts. Product variance in the other color costs one, and a star variance costs at most $1/\tau$ times its internal one-site Dirichlet sum. Each spin belongs to at most six stars. The one-site diffusion gap at least three gives the diffusion assertion.

## 6. Polynomial certificates

| $g_0$ | $G$ | $(a,b,c)$ | $(f,t,u)$ | $R$ | Decimated gap at least |
|---:|---:|---|---|---:|---:|
| .720 | .740 | .038, .049, .080 | .0535, .039, .100 | .928 | .010903421 |
| .740 | .744 | .041, .050, .080 | .0575, .040, .100 | .9223 | .003256878 |
| .744 | .7453 | .041, .050, .080 | .058, .040, .100 | .9215 | .000204484 |

For (9) use the full rectangles with $H\in[0,6G]$, squaring the second comparison with positive right side. For (14) split at $3G$. The [verifier](scripts/wilson_seam_pairs.py) clears denominators and proves **both** the numerators and denominators strictly positive. It converts each polynomial to Bernstein coefficients on its rational rectangle. In one normalized variable the coefficient at index $k$ for a power $x^j$ in degree $n$ is $\binom{k}{j}/\binom{n}{j}$. Use products for the second variable. A common positive multiplier clears all coefficient denominators. Dyadic de Casteljau subdivision of these integer arrays preserves coefficient signs after a new common scaling by a power of two. Each terminal cell has exclusively positive coefficients. The three rows require 38, 57 and 61 terminal cells including the denominators. The final square-root and rate rounding checks are rational.

    python3 -B scripts/wilson_seam_pairs.py

This argument uses the two singular functions of the whole conditional pair and their extensions inside both solid balls. A lower bound on the worst single derivative of the one-color kernel does not apply to this integrated quantity. All claimed rates are for the indicated spin generator. In particular the value $0.7453$ is **not** a new value for the four-dimensional Wilson transfer threshold.

### The flat configuration in Gemini's Wave 58

The [Wave 58 verifier](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave58_multiscale_collar_factorization_and_b1_b2_closure.py) exhibits a zero-field configuration on the flat torus. At the 18 sites at two-step distance from the origin put $-e_1$ at the six straight endpoints and $(e_1\pm\sqrt{15}e_2)/4$ at the twelve turning endpoints, with the sign the product of the two signed axis steps. The five spins contributing to each $v_j$ then sum to zero by pairs. Each can vary in its tangent direction $e_3$. The first derivative at that configuration of the conditional mean of the central $e_3$ coordinate has contributions $g^2 p(g)/4$ per path, since the central spin is uniform, with directional variance $1/4$. The sum $30g^2 p(g)/4$ exceeds one already at $g=0.74$, using $p(g)\ge1/(4+g^2/6)$. This really is an obstruction for the pointwise derivative sum. In the same configuration (12) gives $w_{jk}=g$ along every path. The derivative at the displayed endpoint cannot be substituted for the derivative **averaged over the moving spin in the reverse equation**. This is why (11) can give a contraction above the old ceiling.

### Finite formal checks

The [Lean module](UnifiedTheory/Audit/WilsonSeamPairs.lean) and [axiom list](scripts/CheckWilsonSeamPairs.lean) check sixteen finite deductions, including parts of (1), (3), (8), (10), (12)–(15), the pair comparison, the largest endpoint and the opposing pointwise derivative test. Lean 4.28.0 reports only the usual three axioms for these statements. The Bernstein verification uses separate integer arithmetic. The analytic argument involving conditional kernels and measures remains a mathematical proof for review.
