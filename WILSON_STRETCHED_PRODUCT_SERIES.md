# Separated products at stretched exponential distances

29 December 2026 · Proposed proof for review · [Fixed-order construction](WILSON_SEPARATED_PRICE_EXPANSION.md) · [Single-face estimate](WILSON_STRETCHED_PRICE_PREDICTION.md) · [Spectrum](WILSON_STRETCHED_SCALAR_SPECTRUM.md)

## 1. Result

Use the [stretched chart setting](WILSON_STRETCHED_WILSON_CHARTS.md#1-statement-and-schedule), with $B=\sqrt b$, $t_B=B^{1/100000}$, $S=e^{t_B}$ and $N=\lceil B^{4/100000}\rceil$. Fix $k\ge2$ and let $\mathbf f$ be a list of $k$ faces of diameter at most $S$ with $m$ one plus the smallest separation of two bases, including all repetitions in the list. Write $a_j(\mathbf f)$ for the coefficients of [the separated expansion](WILSON_SEPARATED_PRICE_EXPANSION.md#1-statement). Then
$$
 \boxed{\begin{aligned}
 |a_j(\mathbf f)|&\le
      C_k^{\,2j+1}\big(2+2j+\log(2m)\big)^{2048j}m^{-4k},\\
 \left\|\mathbb E\!\left[\prod_i X_{f_i}^\circ\mid\mathcal E\right]
               -\sum_{2j\le N} b^{-j}a_j(\mathbf f)\right\|_p
           &\le C_{k,p} m^{-4k} S^{-1/3}.
 \end{aligned}}                                                       \tag{1}
$$
The first bound applies to all finite lists at all separations, and $j=0$ is included. The second uses arbitrary exterior information beyond a cube enclosing the list with margin at least $C_k(N+1)^2 S^{5/4}$. We may always use a cube of side at most $S^{3/2}$ for the calculation. The $X$ are $b$ times the unscaled plaquette prices and the circles denote subtraction of ordinary means in the given periodic Gibbs state. In particular for two faces,
$$
     \operatorname{Cov}(X_f,X_h)
          =\tfrac32\Pi_{fh}^2 + O\!\left(B^{-9/5}m^{-8}\right)
                  \qquad(m\le S).                                   \tag{2}
$$
This follows since $C_k(2+N+\log(2m))\le B^{5/100000}$ for sufficiently large $B$, so the series of positive orders is bounded termwise by $C_k m^{-4k} B^{-9(2j)/10}$. The accuracy in (2) is additive at separations and orientations for which the free covariance vanishes.

## 2. A sharper local contraction estimate

We need a bound uniform in the location of the faces, including when $k$ is a large fixed integer. For a covariance increment at radius $u=2^v$, the ordinary auxiliary Gaussian used for contracting a pair in [the polarized norm](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim) has expected squared smooth input norm on a union of $k$ cubes of side $C_k(n+2)u$ bounded by
$$
                          C_k(1+\log(2+n)).
$$
In particular there is no factor $\log u$ here.

To prove it take each normalized difference through order two, multiplying order $i$ by $u^{1+i}$. Its pointwise variance is bounded and its difference over displacement $h$ has standard deviation at most $C|h|_1/u$, by using one additional difference in the [symbol estimates](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds), valid for the vertex increment as well by the same integration. Cover the region by $C_k(n+2)^4$ unit-scale cubes in coordinates divided by $u$. In each take successive grids of mesh $2^{-l}$ up to the first level with $2^l\ge 4u$, rounding grid points to lattice sites, including endpoints. Use nearest parents, so a child-parent difference has standard deviation at most $C 2^{-l}$. The last level covers all lattice sites. There are at most $C_k(n+2)^4 2^{4l}$ differences at level $l$. The $L^2$ norm of their maximum is at most $C_k 2^{-l}\sqrt{1+\log(2+n)+l}$ by the Gaussian tail and the union bound. Include the first level with unit variance cost. Summation proves the estimate for all the normalized differences. A smooth extension equal to one on the required union of stencils costs only a constant depending on $k$ by a product of complementary cutoffs. This proves the assertion.

## 3. Tracking the logarithms in a product

Fix a target order $n$ in $g$, with $P=2+n+s$ at final time $s$. Use the combined insertion $h_s=[\prod_i(X_{f_i}-c(g))]_s$ of [the product argument (3)](WILSON_SEPARATED_PRICE_EXPANSION.md#2-propagating-the-product), containing the ordinary limiting formal constants $c(g)$. Below we track all orders $i\le n$ using a **common** starting length
$$
           r_0=\max\{1,m/(C_k(n+2))\},\qquad s_0=\log_2 r_0.
$$
Each order $i$ uses a union of neighborhoods of radii at most $C_k(i+1)r$ by the same additive range induction as in [the quantitative estimate](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim), since a product with a force of order $j$ adds at most $C j r$ to the preceding range. Make the constant in the denominator of $r_0$ sufficiently large. Then up to $s_0$ the combined insertion is the product of the separate centered insertions through order $n$, by [the no-contact identity (4)](WILSON_SEPARATED_PRICE_EXPANSION.md#2-propagating-the-product). At $s_0=0$ this is simply the initial value.

At every $u=2^v\le r_0$ the ordinary polarized norms of its coefficients at order $i$ including constants are at most
$$
                    C_k^{i+1}(2+i+v)^{600 i} u^{-4k}.                \tag{3}
$$
Indeed at order zero each factor has bound $C u^{-4}$ by its explicit free curl formula after centering, with no logarithm. The nonzero orders use (1)–(2) of the quantitative bound, with $300(j+1)\le600j$ for each $j\ge1$. Multiplication of normalized tensors costs at most one per choice of degrees and the sum over allocations costs at most $C_k^{i+1}$. This proves (3).

For $s\ge s_0$ we claim the bounds
$$
 \begin{aligned}
  N_r([g^n]\big(h_s-h_s(0)\big)) &\le C_k^{n+1} P^{1024 n}
                                   m^{-4k}(r_0/r)^2,\\
 \left|[g^n]\big(h_s(0)-a(g;\mathbf f)\big)\right|
                       &\le C_k^{n+1} P^{1024 n}
                                   m^{-4k}(r_0/r)^2,\\
 \left|[g^n]a(g;\mathbf f)\right|
        &\le C_k^{n+1}(2+n+\log(2m))^{1024 n}m^{-4k}.               \tag{4}
 \end{aligned}
$$
Here $a(g;\mathbf f)$ denotes the limit of the constant, with the even coefficients in (1). The constants $C_k$ may increase between displays.

For order zero, at $s_0$ each factor is a half-square of a curl plus a constant of size $O(r_0^{-4})$. Further free contractions on curls use covariance entries bounded by $C r_0^{-4}$ since $C_s-C_{s_0}\le M_{s_0} C$ and the filter has the stated symbol decay. On the length-$r$ input ball each remaining curl costs $C r^{-2}$. There are at least two such inputs in the nonconstant part. Thus the bound relative to $r_0^{-4k}$ is $C_k(r_0/r)^4$. At order zero a bound with $r_0^{-4k}$ is also what we need when this order occurs as a subtask of any higher order.

For a positive order propagate the nonconstant coefficients from $r_0$ by [the insertion equation](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials), measuring each at length $u$ in units $r_0^{-4k}(r_0/u)^2$. The constant of the mark never enters. At each stage the inhomogeneous terms use a contraction of a coefficient at field degree two higher, or a differentiated insertion at lower order joined to a force of order $j>0$. Use §2 for the contraction, and $C u^3$ for the shell row against the $u^{-3}$ from the force bound. For degree $l\ge2$ at a parent time the rescaling factor in these units from child length $u$ to parent length $w$ is $(u/w)^{l-2}$. Its integral in log time is bounded by an absolute constant whenever $l>2$, and by $P$ when $l=2$.

To check all multiplicities follow the single insertion through its recurrence, using the already proved estimates for each force it encounters. Choose the largest term at each addition and charge the number of choices. This gives one chain terminating at order zero or the initial time. The sum of orders $j$ of the force factors plus the final order $i$ is $n$. At most $n$ product steps occur. A contraction increases the remaining degree by two. At a product with a force of field degree $l_F$ the new degree is $l+1-l_F$ and decreases by at most $j$, since $1\le l_F\le j+1$. As the maximum degree is $n+2k$, there are at most $n+k$ contractions. A parent degree two charging the time factor $P$ occurs at most once in each segment ending in a product or termination, because contraction strictly increases degree. Thus at most $n+1$ such factors occur, even for large $k$.

All choices, derivatives and the contraction estimate per step excluding time and the force coefficient are bounded by $(C_k(n+2))^{12}$, using at most $C_k(n+2)^4$ choices for the order and the three species counts, at most two derivatives and §2. There are at most $2n+k+1$ steps including termination. The force factors cost at most $C^n P^{256(n-i)}$, and the terminal estimate (3) at most $C_k^{i+1}P^{600i}$ in the stated units. For converting $r_0^{-4k}$ to $m^{-4k}$ charge $(C_k(n+2))^{4k}$. For fixed $k$ all extra powers $(n+2)^{C k+C}$ are at most $C_k^{n+1}$, by $n+2\le 2^{n+1}$. The total growing power of $P$ is at most $600 n+24n+(n+1)\le626 n$ for $n\ge1$. This proves the first bound of (4) with room.

The constant derivative uses just one further contraction and no product terms. Integration from $s$ to infinity costs at most $C_k^{n+1}$ times the same unit and power bound, allowing a fixed extra power of $n+2$ for differentiation and §2. Indeed the supremum of $(P+t)^{626 n}2^{-t}$ over $t\ge0$ is bounded by $(C P)^{626n}$ since $P\ge 2+n$. The remaining $2^{-t}$ is integrable. For order zero use the direct bound above. This proves the second line of (4). Start at $s_0$ and apply (3) to get the last line, which proves the first line of (1) by evenness and $a_j=[g^{2j}]a$. Coefficients at each target order are determined independently of the truncation chosen above it.

## 4. Applying the growing-order estimate

Take $R=S^{5/4}$ and terminal time $T=\log_2 R$. Work on the single cube in §1 and consider first the actual product with ordinary deterministic subtraction $c^{(N)}(g)$ rather than the true mean. Keep terms through order $N$ in the combined insertion. On the main chart the Taylor remainder at time zero for this product is bounded by $C_k B^{k}B^{-7N/10}$ for sufficiently large $B$. For example each bare coefficient from a face times $g^n$ is at most $C^{n+1} B^{1/5-9n/10}$ on the cutoff. The retained centering terms cost at most $C B^{-9n/10}$ each by the single-face bounds. Sum products of total degree greater than $N$, including degrees beyond $N$ of the analytic face series, by a geometric majorant with a polynomial allocation count for fixed $k$.

For clarity we give the changes in [the growing-order iteration](WILSON_UNIFORM_JOINT_ITERATION.md#2-uniform-costs-in-the-pairing-argument). From (3)–(4) at the individual order $i\le N$, at length $u$ all nonconstant coefficients are bounded by $C_k^{i+1}(2+i+\log_2 u)^{1024i}$ even on dropping all distance gains. The support is the indicated union of $k$ neighborhoods. The derivative row of the mark costs $C_k(N+2)u^3$ times this norm. In a residual the $u^3$ cancels against the adjacent force bound. In an earlier-force error term keep the factor $u^3\le R^3$. With the notation of §2 of the growing-order estimate changed to total order $l$ and $P=2+N+T$, there are now at most $2l+2k+2$ slots. The paired product costs apart from the possible $R^3$ and cutoff derivative are bounded by
$$
             (C_{p,k}P)^{1400(l+k+1)}
                            B^{-l+(2l+2k+2)/10}
                      \le B^{-7l/10+C_k} .                           \tag{5}
$$
Indeed the coefficient powers are now at most $1024 l$, since there is at most one product mark. The remaining costs in (4) of the growing-order estimate still fit within $144(l+k+1)$ powers of $C_{p,k}P$, by the derivative counts, the bound $(2l+2k+2)!$ on pairings, $l\le(N+4)^2$ and the time volumes. The last inequality uses $C_{p,k}P\le B^{5/100000}$. All terms without a cutoff derivative in the integrated error have $l\ge N$ as before. The terms with one such derivative cost an additional $C L^6 q^{1/p}$ with $q\le e^{-t_B^3/4}$ by the chart proof. The time factors and $R^3$ are absorbed with room. This proves a total integrated error $O_{p,k}(e^{-c_p t_B^3})$. The cutoff complement at time zero costs at most $C_k B^{2k}q^{1/p}$ by boundedness of the actual prices.

At the terminal radius, restore the distance factors in (4). Each order $l\le N$ after substitution has size, apart from its limiting constant,
$$
            C_{p,k} B^{-7l/10+C_k} m^{-4k}(m/R)^2 ,
$$
by (4) and the single-mark version of (5). In particular the factor with $C_k$ in the exponent is harmless because $m\le1+S$. The sum is $O_{p,k}(m^{-4k} S^{-1/3})$. The same bound includes all preceding errors and dropping the cutoff on the deterministic constant, by its absolute series bound. This proves (1) with the deterministic centering.

Finally consider every sublist of $j<k$ factors with this same deterministic centering. Its conditional product is bounded in $L^p$ by $C_{k,p} m^{-4j}$ by the result just proved for deterministic centering, since its minimum separation is at least $m$. For $j=1$ use (1) of [the price proof](WILSON_STRETCHED_PRICE_PREDICTION.md#1-estimate) at $R=S^{5/4}$ giving $O_p(S^{-5})$, and for $j=0$ use one. By that proof the difference between the true mean and the deterministic centering is $O(S^{-5})$ per omitted factor. Thus expanding the change of centering costs at most
$$
        C_{k,p}\sum_{j<k} m^{-4j} S^{-5(k-j)}
                         \le C'_{k,p}m^{-4k} S^{-1}.
$$
This use of sublists is necessary at large separation. Bounding all other factors by their unconditioned magnitudes would lose the distance power. This proves (1).

