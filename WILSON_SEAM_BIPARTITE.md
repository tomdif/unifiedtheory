# A conditional seam gap by integrating alternate spins

24 December 2026 AST · Proof for review · [Rational verification](scripts/wilson_seam_bipartite.py) · [Enclosures](data/wilson_seam_bipartite.json) · [Finite deductions](UnifiedTheory/Audit/WilsonSeamBipartite.lean) · [Gemini Route D Wave 54](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE54_FULL4D_LEAKAGE_AND_BLOCK_TILINGS.md)

## 1. Statement

On any finite simple bipartite graph of maximum degree six use unit spins $x_i\in S^3$ with probability proportional to
$$
 \exp\left(\sum_i h_i\cdot x_i+g\sum_{i\sim j} x_i^\top O_{ij} x_j\right)
                       \prod_i d\sigma(x_i).
$$
Each edge occurs once, $O_{ij}$ is orthogonal, $O_{ji}=O_{ij}^\top$, and all fields $h_i\in\mathbb R^4$ are allowed. Use rate one at each site in the single-spin heat bath, and the unit sphere metric in the gradient diffusion. These lower bounds apply to **all** centered functions.

| Graph | Entire interval | Heat-bath gap | Diffusion gap |
|---|---:|---:|---:|
| Any as above | $0\le g\le0.700$ | 0.00760910 | 0.02282731 |
| Any as above | $0\le g\le0.720$ | 0.00253160 | 0.00759481 |
| Any as above | $0\le g\le0.729$ | 0.00025554 | 0.00076663 |
| Any as above | $0\le g\le0.730$ | 0.00000305 | 0.00000915 |
| Even cubic torus, side $\ge4$ | $0\le g\le0.730$ | 0.00022618 | 0.00067854 |
| Even cubic torus, side $\ge4$ | **$0\le g\le0.7305$** | **0.00010020** | **0.00030062** |

In the [Wilson seam experiment](WILSON_SEAM_POISSON.md#1-single-box), conditioning on the spatial links gives precisely two independent such cubic models with $g=bs$. Multiplication on either side by a unit quaternion acts orthogonally on $\mathbb R^4$. Thus the result is uniform even on a rough exterior. It advances the gap target of Wave 54 §2.3 without needing its conjectured sharp dimer constant. A bound for this conditional operator alone does not control the exterior conditional mean of the reading or the physical transfer. In particular the number $0.7305$ here has a different meaning from the endpoint $0.835$ in [the transfer calculation](WILSON_SHARED_TRANSFER.md).

## 2. Two one-spin estimates

For a tilt of magnitude $H$ put $p(H)=I_2(H)/(H I_1(H))$, $p(0)=1/4$. If $\mu_H$ is the tilted probability on the sphere and $\beta_H$ is the probability with the same linear tilt on the solid four-ball, then
$$
 \operatorname{Var}_{\mu_H} f\le p(H)\,\mathbb E_{\beta_H}|\nabla \widetilde f|^2        \tag{1}
$$
for every smooth extension $\widetilde f$. This is [the ball trace proof](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt) before inserting the maximum of the gradient. It gives the same bound with the squared chord Lipschitz constant in place of the expectation by extension and smoothing. Both this variance bound and the one-site diffusion gap [at least 3](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion) hold for arbitrary fields. In particular the conditional expectation of a chord-one-Lipschitz test changes by at most $g/4$ times the chord change of one neighboring spin. Differentiate along the straight chord, using (1) and Cauchy for the covariance against a linear function.

We will use
$$
 0\le -p'(t)/t\le(48+6t^2)^{-1},\quad
 1-4p(t)\ge\frac{t^2}{24+3t^2/2},\qquad
 1-16p(t)^2\ge\frac{t^2}{12+9t^2/8}.                                 \tag{2}
$$
The first bound is [the Riccati comparison](WILSON_STAR_GAP.md#the-curvature-estimate). The Bessel recurrence gives $p(t)\le(6+t^2/8)/(24+3t^2/2)$ by terminating the continued fraction after the 8. Subtraction gives the second estimate, and squaring and clearing denominators gives the third. The vector mean $m(v)=p(|v|)v$ has derivative of norm at most $p(|v|)$, since this derivative is a covariance, with radial eigenvalue at most the transverse one.

For $r=|v|$, an orthogonal $O$ and a unit vector $a$, use (1) on the extension $a\cdot m(v+g O x)$ on the ball. Then
$$
 \operatorname{Var}_{\mu_H}(a\cdot m(v+g O x))
 \le \frac{g^2 p(H)}{16}(1-z_g(r,H)),\qquad
 z_g(r,H)=\frac{(r^2+2g^2/3-rgH/3)_+}{12+9(r+g)^2/8}.                  \tag{3}
$$
Indeed the mean of $x$ under $\beta_H$ has length at most $H/6$. Uniform solid-ball measure in four dimensions is the projection of uniform probability on $S^5$ onto the first four coordinates, by the polar area formula. Thus the tilted length is $I_3(H)/I_2(H)\le H/6$ by recurrence. Also $\mathbb E_{\beta_H}|x|^2\ge2/3$, since the radial factor from tilting increases with radius and the untilted second moment is $2/3$. Apply (2) to the squared norm of the derivative, upper bounding the denominator with $r+g$ and lower bounding the averaged squared argument. Using the ball average in this step retains a gain even at $r=0$.

## 3. The marginal on one color

Write $A,B$ for the colors and integrate the independent $B$ spins. Fix $i\in A$ and all other $A$ spins. Its conditional law is tilted by $h_i$ and by factors
$$
             Z(v_j+gO_{ji}x),\quad
 v_j=h_j+g\sum_{k\sim j,\ k\ne i}O_{jk}x_k,\quad r_j=|v_j|,\quad j\sim i,
$$
where $Z$ is the spherical normalizer of a linear tilt. At each $j$ subtract the tangent at $t=0$ from $\log Z(v_j+gO_{ji}x)$ as a function of $t=v_j\cdot O_{ji}x/r_j$. Use zero remainder when $r_j=0$. The negative of the remainder is between zero and $d_g(r_j)t^2$, where
$$
 d_g(r)=\frac{g^2r^2}{36}
 \left[\frac{2}{8+r^2+g^2}+\frac{1}{8+(r-g)^2}\right].                    \tag{4}
$$
In fact the negative second derivative is at most $g^2r^2/[6(8+r^2+g^2+2grt)]$ by (2). Bound the reciprocal on the line from $0$ to $t$ by interpolation at $0,-1$, then integrate with weight $1-u$ for the segment parameter $u$. This gives (4).

Collect the tangents into a tilt of magnitude $H$ and let $D=\sum_{j\sim i}d_g(r_j)$. All directional second moments of $\mu_H$ are at most $1-3p(H)$, by rotation and differentiation in transverse directions. Thus the remaining density relative to this tilt has unnormalized maximum at most one and normalization at least $1-(1-3p(H))D$ by $e^{-u}\ge1-u$. Each variance under the conditional marginal is bounded by the variance under $\mu_H$ divided by this lower bound, by testing with the old mean.

For $k\in A$ distinct from $i$, let $J_{ik}$ be their set of common neighbors, of size $\ell$. Interpolate $x_k$ along any chord with speed at most one. The derivative of a conditional expectation of a fixed function of $x_i$ is a sum of covariances, one per $j\in J_{ik}$, against $g a_j\cdot m(v_j+g O_{ji}x_i)$ with $|a_j|\le1$. Equations (1) and (3) and the variance comparison show that for a chord-one-Lipschitz function the absolute derivative is at most
$$
 \frac{g^2}{16}
 \sum_{j\in J_{ik}}
     \frac{4p(H)\sqrt{1-z_g(r_j,H)}}{1-(1-3p(H))D}.                    \tag{5}
$$
The other fields are arbitrary, including fields arising in the interior of this chord.

## 4. Control of the entire row

Fix a positive upper endpoint $G$ in the table. Put
$$
 M=0.286,\quad \alpha=0.2693,\quad A_1=1.00078,\quad A_2=0.99775,\qquad
 a(H)=1-\frac{(1-M)H^2}{24+3H^2/2}.
$$
For all $0\le g\le G$ one has $d_g(r)\le d_G(r)\le d_*=G^2(1+G^2/8)/12$. The first comparison follows by differentiating in $g$ and using $8+r^2-gr>0$. The second uses the maximum of $r^2/(8+(r-G)^2)$ at $r=G+8/G$. Thus $D\le6d_*<M$ and $\alpha>1/(4-M)$. For $p=p(H)$ one has
$$
 \frac{4p}{1-(1-3p)D}
 =\frac{1}{1-D/4}\left(1-\frac{(1-4p)(1-D)}{1-D+3pD}\right)
 \le a(H)+\alpha D .
$$
Here the parentheses are at most $a(H)$ by (2), and the extra term from $1/(1-D/4)$ is at most $\alpha D$. Also $g^2\sqrt{1-z_g}$ is nondecreasing in $g$. Indeed $z_g\le8/9$ and $g\partial_g z_g\le 4G^2/36<4/9$ on the positive piece. Continuity suffices at its ends.

The [rational calculation](scripts/wilson_seam_bipartite.py) verifies for $l=1,2$ and every $r,H\ge0$,
$$
 a(H)\sqrt{1-z_G(r,H)}
 + \alpha\left[l d_G(r)+(6-l)\max_{0\le u\le r+2G}d_G(u)\right]\le A_l.       \tag{6}
$$
For $H\ge5/2$ use $a(5/2)+\alpha M$. For $r\ge4$, $H\le5/2$ use
$$
 z_G\ge\frac{1-5G/24}{12/16+9(1+G/4)^2/8}
$$
by dividing by $r^2$. On the remaining rectangle $d_G$ increases up to $4+2G<G+8/G$. For each rational cell upper bound $a$ at the left $H$ endpoint, upper bound both $d_G$ at the right $r$ endpoint with the indicated shifts, and use the lower $r^2$ and upper $rH,(r+G)^2$ in $z_G$. The positive square-root comparison is checked by squaring. The replay subdivides until every cell passes. It checks both inequalities independently at each of seven endpoints, using 2446 terminal rectangles in total. Since the maximum in (6) dominates $d_G(r)$, the same bound with right side $A_1$ works for every $1\le l\le6$.

### Keeping the other leaves fixed

Let $b_{ik}$ be the supremum of (5) over $|x_k|\le1$, with all $A$ spins except $i,k$ fixed. It is zero when $\ell=0$. It depends only on that exterior. We must sum these separate suprema. A bound on the supremum of their sum at a common configuration would not suffice.

Fix **any** actual configuration and let $d_j=d_G(r_j)$ and $S_i=\sum_{j\sim i}d_j$ there. At a trial $x'_k$ inside the ball only the shared fields change. Their lengths satisfy $r_j\le r'_j+2G$. In units $G^2/16$ the derivative bound is at most
$$
 \sum_{j\in J_{ik}}\left[a(H')\sqrt{1-z_G(r'_j,H')}+
                           \ell\alpha d_G(r'_j)\right]
                 +\ell\alpha\left(S_i-\sum_{j\in J_{ik}}d_j\right).
$$
Using (6) at each changed field proves, even after taking the supremum,
$$
   b_{ik}\le\frac{G^2}{16}
       \sum_{j\in J_{ik}}\left[A+\alpha S_i-6\alpha d_j\right],         \tag{7}
$$
where $A=A_1$ always works, and $A=A_2$ works for $\ell=2$. This is the reason for taking $l=\ell$ in the scalar calculation. Each summand is nonnegative since $6\alpha d_*<A_2$. Each $j$ appears at most five times. With $A=A_1$ sum first over $k$ and fill missing appearances to five. Since $\deg i\le6$, the positive and negative corrections together are nonpositive. This gives $\sum_k b_{ik}\le30 A_1 G^2/16$.

On the even cubic torus there are 30 directed length-two paths from $i$ ending away from $i$. The 24 turning paths have two common neighbors per endpoint. The six straight paths have a unique intermediate vertex per endpoint for side at least six, and two for side four. This gives the stronger row bound $(6A_1+24A_2)G^2/16$ on this graph.


## 5. From rows to gaps

Let $R<1$ be the corresponding row bound in §4. On the $A$ marginal let $Q_i$ denote subtraction of the conditional mean at $i$, $H_A=\sum_i Q_i$. With the exterior of $i,k$ fixed their maximal correlation is at most $\sqrt{b_{ik}b_{ki}}$. Indeed each kernel mapping a function of one spin to its expectation given the other contracts chord constants by its bound from (5). The two-step kernel on one spin is compact, positive semidefinite and smooth by strict positivity and smoothness of the finite-volume density. On centered functions any eigenfunction of nonzero eigenvalue is smooth and has positive chord seminorm. The two-step contraction bounds the eigenvalue by the product, and the norm on this subspace is the square of the maximal correlation.

By the [two-projection inequality](WILSON_STAR_RETURN_GAP.md#3-a-weighted-estimate-on-the-invariant-functions), on the same conditional pair,
$$
  2\operatorname{Re}\langle Q_i f,Q_k f\rangle\ge
                       -b_{ik}\|Q_i f\|^2-b_{ki}\|Q_k f\|^2 .
$$
This uses the nonnegative common projection term and $2\sqrt{ab}\,xy\le a x^2+b y^2$. The two coefficients are constant on the pair. Integrate in the exterior, use the pointwise row bound (7) and sum over unordered pairs. Thus $H_A^2\succeq(1-R)H_A$. Its kernel is the constants by equivalence to product measure, so the decimated gap is at least $\epsilon=1-R$.

For clarity, return to the original law. Write $D_i(f)$ for the expected conditional variance at one spin given all others. Given $A$, the spins in $B$ are independent. For each $i\in A$ the star consisting of $i$ and its neighbors has, conditionally on its complement, single-spin heat-bath gap at least
$$
 \tau=1-2.45G/4>0.
$$
Indeed each central pair has conditional correlation at most $G/4$ by the same chord argument using §2, the leaves are conditionally independent and the adjacency norm of this star is at most $\sqrt6<2.45$. Expand the squared generator as above, now bounding the sum of cross terms by the adjacency form on the vector of residual norms.

Put $\bar f=\mathbb E[f\mid A]$. Given $A\setminus\{i\}$ the star and all remote $B$ spins are independent, since no remote spin uses $i$. The conditional variance of $\bar f$ in $i$ is at most the variance after also exposing the neighbors of $i$, by total variance. That last variance of the remote average is at most the remote average of the star variance, by Jensen. Therefore the expected conditional variance of $\bar f$ at $i$ in the $A$ marginal is at most $\tau^{-1}\sum_{j\in\{i\}\cup N(i)}D_j(f)$. Each spin is in at most six such stars. By conditional product variance and the decimated gap,
$$
 \operatorname{Var}(f)\le \sum_{j\in B}D_j(f)+\operatorname{Var}(\bar f)
      \le\left(1+\frac6{\epsilon\tau}\right)\sum_jD_j(f).
$$
The heat-bath gap is at least $\epsilon\tau/(6+\epsilon\tau)$. The single-spin tilted diffusion inequality of §2 gives three times that lower bound for diffusion. This proves the table.

## 6. Scope and replay

At $g=0.7305$ the improved cubic row gives $\epsilon\ge0.00108819$ and $\tau\ge0.55256875$. On a cubic seam with holes the arbitrary-graph version through $0.730$ is available, even when all neighboring spins outside the region are fixed. External orthogonal transport and linear fields are unrestricted. Sharpness of the zero-field dimer constant is a separate question.

    python3 -B scripts/wilson_seam_bipartite.py > /tmp/seam-bipartite.json
    cmp data/wilson_seam_bipartite.json /tmp/seam-bipartite.json
    lake build UnifiedTheory.Audit.WilsonSeamBipartite
    lake env lean scripts/CheckWilsonSeamBipartite.lean

The Python replay checks the compact-domain covers, scalar tails, finite cubic incidences and rational constants. The Lean file checks implications in the estimates and summation. The conditional spin analysis and the projection arguments require mathematical review.

