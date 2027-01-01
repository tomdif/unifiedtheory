# Finite probability data sufficient for the fixed patch test

28 December 2026 · Conditional argument for review · [Sufficient test](WILSON_SLAB_PATCH_CRITERION.md) · [Local transport](WILSON_TORUS_PATCH_TRANSPORT.md)

## 1. Rounding the coordinates, including the held coordinates

Use the bounded patch law $\mu$ of $Z$ with pin list $I$. The variables are finitely many links and tags at the one chosen resolution and below. Let $\rho$ be product probability Haar and product counting probabilities for finite tags, omitting any redundant deterministic coordinates. Assume $\mu$ has a density $p$ against $\rho$. Partition each coordinate into finitely many measurable cells. For any coordinate (including an edge tag) keep its cell label at the same location. Use the product partition $\mathcal P$, label probability vector $\pi$ and law $\bar\mu$ with density
$$
       \bar p=\mathbb E_\rho[p\mid\mathcal P].
$$
Write $H(\mu)$ for the supremum, over all real $|u|\le1$, of
$$
       \gamma V^I_Z(A,u)-\sum_{i\in W} V_Z^I(B_i,u).
$$
Define $H(\pi)$ the same way with just the labels, using the labels of the same pins and exterior indices as observations. Then
$$
 \boxed{\displaystyle
    H(\bar\mu)=H(\pi),\qquad
    |H(\mu)-H(\pi)|\le 4(\gamma+|W|)\|\mu-\bar\mu\|_{\rm TV}.}       \tag{1}
$$
In particular the error controls arbitrary discontinuous readings. No division by a small boundary probability is needed.

Indeed under $\bar\mu$, draw the labels and then independent uniforms, one per coordinate, to sample from the reference laws on these cells. An exterior variable or a pinned variable reveals its label. Given all the observed labels, its additional value carries no information about the unobserved variables. Thus the prediction energy of a pulled-back reading from the labels **and the corresponding observed uniforms** equals the original energy. The conditional distribution of every unobserved uniform is still uniform and independent. On readings of just the labels the energies coincide with the discrete ones, proving $H(\bar\mu)\ge H(\pi)$. For the other inequality add these independent uniforms to the discrete test. Average over the uniforms of unpinned coordinates inside $A$ and split orthogonally as in [the independent extension](WILSON_BOX_PREDICTION_SANDWICH.md#4-removing-all-the-uniforms-from-a-test). The conditional projections commute with the averaging, and every nonconstant component on these uniforms is seen at least once since the $B_i$ cover $A$. The remaining discrepancy is at most $H(\pi)$ on integrating over the other uniforms. This proves equality. Each variance term changes by at most four times the TV discrepancy between laws by taking the infimum over predictors bounded by one. This proves the rest of (1).

## 2. A finite maximum

For a vector $u$ indexed by all joint labels, let $o(x)$ be the observed sublist for one energy, comprising exterior and pins. Its energy is exactly
$$
      V_o(\pi,u)
        =\sum_x\pi_x u_x^2-
           \sum_{v:\pi(o=v)>0}
             \frac{\left(\sum_{x:o(x)=v}\pi_x u_x\right)^2}
                  {\sum_{x:o(x)=v}\pi_x}.                           \tag{2}
$$
Allow an approximate probability vector $\pi'$ and maximize the expression defining $H$ just over vectors with entries on a finite grid in $[-1,1]$ of covering radius $d$, calling the result $H_d(\pi')$. If $\|\mu-\bar\mu\|_{\rm TV}\le b$ and $\|\pi-\pi'\|_{\rm TV}\le b'$, then
$$
 \boxed{\displaystyle
   H(\mu)\le H_d(\pi')+
                  (\gamma+|W|)\big(4b+4b'+2d\big).}                \tag{3}
$$
The additional probability perturbation uses exactly the same argument. For a single energy the squared residual norm changes by at most $2d$ under pointwise rounding by $d$, using that the residual projection is contractive and both original and rounded norms are at most one. A grid including only signs in general does not suffice to maximize an indefinite quadratic expression.

Instead of the grid maximum one can use any certified upper bound. For example, form the symmetric matrix $H_*$ of the signed combination of (2). A vector $v\ge0$ with $\operatorname{diag}(v)-H_*$ positive semidefinite gives the upper bound $\sum_x v_x$ valid even on the entire continuous cube of label readings. The labels may have zero probability.

## 3. Uniformity with respect to refinement

For fixed $P,h,k$ the upper label probabilities can vary with the fine law. Here is a sufficient condition for a **single partition** to work for an arbitrary requested $b>0$, uniformly in that variation. Use the last-step score bound at $U_h$, and fixed forward kernels from $h$ down to $k$. More generally a family of these lower kernels compact in the integrated TV metric of §4 is enough. We distinguish this condition from merely having uniform density bounds. Pointwise bounded densities alone need not have a uniform finite-partition approximation.

Let $X$ be the links of $U_h$ in the $\delta$ enlargement of $C$. By forward locality their conditional kernel $Q(x,dz)$ produces the patch, copying the required $U_h$ entries. The marginal density $p_X$ against product Haar has a version obeying
$$
   |\log p_X(x)-\log p_X(x')|
              \le C_h\sum_e \operatorname{dist}(x_e,x'_e).
$$
Indeed condition on the input and last-step tags producing $U_h$ and use their product likelihood and the [noise score bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#3-a-score-covariance-bound-for-the-actual-kernel), then mix. Take $N>h$. Given $\zeta>0$, choose a finite product partition of $X$ of log oscillation at most $\zeta$. Conditional on each cell replace $X$ by reference Haar on that cell. The probabilities $\xi_l$ of these cells are exact. The resulting patch law
$$
              \mu_*=\sum_l \xi_l Q_l,\qquad
   Q_l=\int Q(x,\cdot)\,d{\rm Haar}(x\mid l)
$$
lies between $e^{-\zeta}\mu$ and $e^\zeta\mu$ as measures and is within $e^\zeta-1$ in TV. In particular the dependence on the upper law in this approximation is entirely through finitely many probabilities of $X$.

Each fixed $Q_l$ has a density against $\rho$. The copied coordinates start from restricted Haar, the tags have finite reference and the lower links use ordinary noise densities. Integrate out any unwanted entries. Take successively finer product partitions of $Z$, generating its Borel sets. By approximation in $L^1(\rho)$ the reference conditional averages of these finitely many densities converge simultaneously. Thus the TV errors for the corresponding averages of $\mu_*$ tend uniformly to zero for arbitrary mixtures. Averaging over cells contracts TV. It follows that
$$
       \|\mu-\bar\mu\|_{\rm TV}
          \le 2(e^\zeta-1)+\max_l\|Q_l-\overline{Q_l}\|_{\rm TV}.
$$
First take $\zeta$ small and then a fine enough partition. Only finitely many translates, masks and calendar shapes occur at a fixed period and the indicated fixed levels.

## 4. Kernel variation and scope

For variable lower kernels on a fixed shape use the distance
$\int \|Q(x,\cdot)-Q'(x,\cdot)\|_{\rm TV}\,d{\rm Haar}(x)$.
Total boundedness in this metric suffices by finite nets, because the density of $X$ has a common finite upper bound at the fixed resolution. For example this holds if the kernels vary continuously in this metric on a compact parameter set. Copies of $U_h$ common to both kernels do not cause a TV discrepancy at fixed $x$. For merely measurable, varying branch selections a uniform approximation must be justified separately.

In particular one may budget half of $\exp(-P^{3+2\sigma})$ for the errors in (3) and the remaining half for $H_d(\pi')$. The partition argument establishes finiteness under the stated conditions. It gives neither an affordable cardinality nor the required **uniform bounds on actual probabilities**. A certificate computed from the law at just one finest depth would leave that last issue open.
