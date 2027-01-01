# A critical Wilson reading must carry a coherent local color vector

28 December 2026 · Analytic proof for review · [Energy-weighted flatness](WILSON_CRITICAL_WILSON_FLATNESS.md) · [Two-spin estimate](WILSON_TILTED_PAIR_LIMIT.md) · [Implication for gap tests](WILSON_CRITICAL_MODE_EXCLUSION.md)

## 1. Necessary form of the response

Under precisely the assumptions of [the flatness theorem](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori), let $i=(x,\mu)$, $m_i=\Sigma_i/|\Sigma_i|$ for the staple sum from $x$ to $x+\hat\mu$. If the sum vanishes use the first staple in a fixed ordering. Define the color triple and coefficient
$$
  \xi_i=\frac{\operatorname{Im}(U_i m_i^{-1})}{\sigma_i},\quad
  \sigma_i^2=\tfrac13 P_i|\operatorname{Im}(U_i m_i^{-1})|^2,\qquad
  c_i=P_i(\xi_i Q_i h),\qquad E=\sum_i\|Q_i h\|^2 .
$$
Here $\sigma_i>0$, $P_i\xi_i=0$ and $P_i\xi_i\xi_i^\top=\mathrm{Id}$. For gauge-invariant $h$, the coefficient $c_i$ is equivariant in the adjoint representation at the starting vertex $x$. It is a function of the field excluding link $i$. No choice of a global gauge is needed.

For $j=(x+\hat\nu,\mu)$, $\nu\ne\mu$, write $L_{ij}=U_{x,\nu}$, using inverse transport for the other transverse neighbor. We obtain
$$
 \boxed{\begin{aligned}
   \sum_i\|Q_i h-c_i\cdot\xi_i\|^2 &=o(E),\qquad
                              \sum_i\|c_i\|^2=(1-o(1))E,\\
   \sum_{i,j\parallel_* i}\|c_i-\operatorname{Ad}_{L_{ij}}c_j\|^2 &=o(E),\\
   \sum_{i,k}\|Q_k c_i\|^2 &=o(E).
 \end{aligned}}                                                       \tag{1}
$$
The last line uses all links $k$, acting componentwise. These estimates concern unit lattice steps and the unaccelerated update rates. They do not assert the presence of a parallel vector over a nonzero physical distance.

## 2. Saturation of the two-spin estimate

Fix an opposite pair and hold all other links fixed. For the forward shift identify $U=U_i$, $V=U_{x,\nu}U_j U_{x+\hat\mu,\nu}^{-1}$. Then the shared face has scalar part $U\cdot V$. The other five staples on each link give exactly the vectors $A,B$ of [the two-spin estimate](WILSON_TILTED_PAIR_LIMIT.md#1-a-uniform-two-spin-estimate), in the same frame. The pair responses are $a_i=Q_i h$, $a_j=Q_j h$, while the conditional triples in that estimate are $\xi_i$ and $\operatorname{Ad}_{L_{ij}}\xi_j$. All statements about these triples on good pairs use nonzero staple sums.

For fixed small $\epsilon>0$, mark a pair bad if
$\inf_e(|A-5e|+|B-5e|)>\epsilon$ over unit $e$. This event is measurable in the other links. If every incident plaquette chord is at most $\epsilon/16$, each of the ten staples is within $\epsilon/16$ of its own link and $|U-V|\le\epsilon/16$. Taking $e=U$ gives total deviation at most $15\epsilon/16$. By [energy-weighted flatness (2)](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori), the sum of $\mathbb E 1_{\rm bad}(a_i^2+a_j^2)$ is $o_\epsilon(E)$. This argument tests the actual two-link exterior under the energy weight, with no appeal to a uniform pointwise bound on all the plaquettes.

By the parallel row of [the local moment identities](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion),
$$
    \sum_{i,j\parallel_* i}
       \left(\langle a_i,a_j\rangle+\tfrac1{12}(\|a_i\|^2+\|a_j\|^2)\right)
                              =o(E).
$$
In fact the first sum is $-E+o(E)$ and the second is $E$ because every link has six opposite neighbors and the count is ordered. On a bad pair bound the inner product by half the two squared norms. On good pairs apply (1) of the two-spin estimate conditionally. The error coefficient vanishes in the iterated limit of refinement followed by $\epsilon\downarrow0$, by the uniform sequential statement there. Therefore there exist color triples $b_{ij}$ measurable in the two-link exterior such that
$$
 \sum_{i,j\parallel_*i}
  \left(\|a_i-b_{ij}\cdot\xi_i\|^2+
        \|a_j-b_{ij}\cdot\operatorname{Ad}_{L_{ij}}\xi_j\|^2\right)=o(E). \tag{2}
$$
One can always use the conditional least squares solution, half the sum of the two conditional cross moments in the common frame, including on bad pairs. Its error there is at most the cost of the zero vector.

By conditional orthogonality the first squared norm splits as $\|a_i-c_i\cdot\xi_i\|^2+\|c_i-b_{ij}\|^2$. The second splits in the same way with coefficient $\operatorname{Ad}_{L_{ij}}c_j$ since $L_{ij}$ is exterior. This proves the first two lines of (1).

## 3. Stability under resampling

If $k\ne i$ is not cofacial with $i$, $\xi_i$ is independent of coordinate $k$ as a function, and the corresponding conditional integrations commute. Thus
$$
                 Q_k c_i=P_i(\xi_i Q_k a_i),\qquad
                 \|Q_k c_i\|^2\le\|Q_k a_i\|^2 .
$$
This uses conditional Bessel and extends to the possibly large triple by truncation or conditional integration. The sum over these pairs is $o(E)$ even with the weights $\min(|d_{ik}|^2,R^2)$ by [the last moment bound](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion). For $k=i$ the residual is zero. For each cofacial $k$ choose $j$ parallel to $i$ shifted one step along an axis outside that plaquette. Then $k$ is distinct and noncofacial with $j$, and $L_{ij}$ does not use $k$. Consequently
$$
    \|Q_k c_i\|\le\|c_i-\operatorname{Ad}_{L_{ij}}c_j\|+\|Q_k c_j\| .
$$
Summing the squares costs only a fixed multiplicity. This proves the last line of (1) and in fact
$$
        \sum_{i,k}(1+\min(|d_{ik}|^2,R^2))\,\|Q_k c_i\|^2=o(E).      \tag{3}
$$
The local coefficient is therefore stable even in a norm charging all distances together. The statement is stronger than stability for any one fixed update.

## 4. Why ordinary gauge averaging does not close the proof

For invariant readings, Haar gauge average at $x$ kills the three components of $c_{x,\mu}$. Apply the [star estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) at $x$ to each component. It gives
$$
      \sum_{i,k}\|Q_k c_i\|^2
                     \ge \frac{1-o(1)}{1+16\beta}\,E .
$$
This lower bound tends to zero relative to $E$ and is consistent with (3). The direction comparison in (1) is transverse, at one tick, and has no rate comparable to $1/\beta$. A fixed positive lower bound in (3) on the relevant coefficients would give an obstruction, but it would need substantially more than the single-vertex calculation. In particular the hypotheses have not been contradicted by the estimates here.
