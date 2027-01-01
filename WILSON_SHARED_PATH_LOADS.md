# Two shared path loads and one more short insertion

29 December 2026 · Proof for review · [Setting and notation](WILSON_INNER_FORCE_IN_LARGE_CHART.md) · [Partner calculation](WILSON_LONG_PARTNER_DERIVATIVE.md)

## 1. The geometry

Use [the scales (1)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#1-scales). All derivative inputs in this note are restricted to $Q$ of side $O(s)$. The index set of one type of face lies in a box of this size. Take deterministic weights $|w_i|\le C s^{-4}$. Let $b_i(e)$ on $Q$ be the sum of the following two types of nonnegative terms, with bounded coefficients.

* Counts of occurrences on a fixed number of straight segments, with bounded multiplicity in fixed-width tubes. These include ordinary time links in a prefix and occurrences in both alternatives of a normalized arithmetic midpoint.
* A fixed number of kernels $K_3(z,e)$ with any centers, which can depend on $i$ or be common. In particular we may include the face base and root terms.

Then
$$
 \sum_{e\in Q}b_i(e)\le C s,\qquad
            \sup_z\sum_{e\in Q} b_i(e)K_2(z,e)\le C ,
$$
by line summation and $K_2*K_3\le C K_1$. Write
$$
             A_{ij}=\sum_{e\in Q} b_i(e)K_3(e,j).
$$
These entries are bounded. More importantly
$$
 \boxed{\displaystyle
   \sum_j A_{ij}^2\le C s,\qquad
            \sum_{i,j}|w_i w_j| A_{ij} A_{ji}\le C s^{-3}.}          \tag{1}
$$
Indeed the first sum is at most $C\sum_{e,k} b_i(e)b_i(k)K_2(e,k)\le C' s$ by $K_3*K_3$. The second follows from $2ab\le a^2+b^2$, the maximal weight and the first estimate. No bound on the number of paths through a common link is used. For later use define
$$
  R_e(k)=\frac{g s^3}{\theta}
                \sum_i |w_i| K_3(i,e)b_i(k)\qquad(e,k\in Q).
$$
Then
$$
 \begin{aligned}
       \sup_e \sum_k R_e(k)&\le C g s/\theta,\\
       \sum_j |w_j|\sum_{k} K_3(j,k)
                 \frac1s\sum_e b_j(e) R_e(k)&\le C g/(\theta s).
 \end{aligned}                                                       \tag{2}
$$
Use $\sup_e\sum_i|w_i|K_3(i,e)\le C s^{-3}$ for the first line. For the second, interchange the sums to get $g s^2/\theta$ times the product sum of (1). This is the useful gain when the differentiated velocities themselves depend on the paths.

## 2. A coefficient test with an averaged derivative bound

Call a deterministic nonnegative envelope $B_j(k)$ regular here if
$$
       \sum_{k\in Q} B_j(k)+s\sup_z\sum_{k\in Q}K_3(z,k) B_j(k)
                                                            \lesssim_\ell1
                                                                    \tag{3}
$$
uniformly in the row index $j$. Such bounds pass through sums with nonnegative coefficients of bounded total up to logarithms. Suppose $C_j$ are fixed-size matrix coefficients on the charts with
$$
   \|C_j\|_p\lesssim_\ell 1,\qquad
   \|D_k C_j\|_p\lesssim_\ell B_j(k)
                        +\frac1s\sum_{e\in Q} b_j(e)R_e(k).         \tag{4}
$$
Here and below the regular envelope can depend on $p$ and be enlarged by fixed multiplicative constants. We claim
$$
                    \sum_j w_j C_j F_j=O_{p,\ell}(s^{-1}).         \tag{5}
$$
Take a scalar component $Y$. In the moment $\mathbb E Y^{2n}$ insert the first line of [the localized formula (3)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#2-local-versions-of-the-adjoints) for $F_j$, using $Q$ large enough for those short inputs. The residual costs $O_{2n,\ell}(g)$. For the derivative on $C_j$ the cost in the first factor is at most
$$
 C_n\sum_j |w_j|\sum_k K_3(j,k)\|D_k C_j\|_{2n}
                \lesssim_\ell s^{-1}+g/(\theta s)\lesssim s^{-1}
$$
by (2) and $g\le\theta$. For the derivative on a partner the combined coefficient at $k$ has norm bounded up to logarithms by $C_n s^{-3}$. The sum of the norms of $D_k Y$ over $Q$ is at most $C_n\ell^C(1+gs/\theta)$ by (4), (2), and the restricted derivative of $F_j$ using $gs\le1$. The partner coefficient is therefore bounded up to logarithms by
$$
                   s^{-3}(1+gs/\theta)\le C s^{-2}.
$$
Use Hölder for the products, so that the first coefficient has the requisite $2n$-norm and the partner product the $n$-norm. The moment inequality proves (5). This argument uses averaged self derivatives in (2), without imposing a uniform bound (3) on the second term of (4).

