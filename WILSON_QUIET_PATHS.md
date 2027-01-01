# Short products on long segments in a Coulomb frame

29 December 2026 · Proof for review · [Linear rows](WILSON_CHART_ROWS.md) · [Application to averaged curvature](WILSON_WIDE_PATCH_CURVATURE.md)

## 1. Product estimate

Use [the setting (1)](WILSON_CHART_ROWS.md#1-setting-and-scales), $g=B^{-1}$, patch length $L\le C B^{3/4}$ and the open Coulomb representative there. Consider words of length at most $C L$ built of oriented links on a bounded number of axis-parallel segments, with bounded shifts and bounded multiplicity in the resulting fixed-width tubes. Individual factors may also be normalized arithmetic midpoints of one link and its parallel copy transported from an adjacent slice by two clock links, with the same geometric condition on all occurrences of raw links. Include inverses where desired. Paths for these midpoints stay inside the patch. Use the representative at both endpoints. For every such deterministic word $P$,
$$
                    \boxed{\displaystyle
                  P-1=O_p(g B^{1/2})=O_p(B^{-1/2}).}              \tag{1}
$$
The same bound holds for adjoint matrices and partial products. This is a moment bound uniform in the choice of deterministic word. It is not an assertion about a supremum of random variables over all possible paths.

Indeed the linear part of the product is $g\sum_l v_l a_l$ with the deterministic signed occurrence coefficients, using half weights for the midpoint alternatives. The total absolute sum is at most $C L$. For each $l$ the $K_2(l,k)$ sum over the occurrences is bounded by the line sum of $(1+|j|)^{-2}$ times a constant. By [the link estimate (4)](WILSON_CHART_ROWS.md#4-link-tests),
$$
                  a(v)=O_p(B^{1/8}\sqrt L+g L^2)=O_p(B^{1/2}).
$$
On the chart the remainder is $O_p(g^2 L^2)$ by the product Taylor formula. For instance telescope the product and use the chord sum up to each occurrence in the quadratic error. The individual second-order remainders are bounded by $C g^2$ times sums of squares of the local logs using the smooth midpoint normalization near one. Since $g^2 L^2\le C B^{-1/2}$, this proves (1). Off the chart a bounded convention and the negligible probability suffice. The bound holds for differences of frames rooted at the same vertex by expressing their relative rotation at any common vertex using a path inside the intersection. Both frames may first be rerooted there by separate constant conjugations.

## 2. Derivatives in a frame

Use a target face $i$ and write $P_i$ for the frame rotation along a path from a common starting vertex $o'$ to its base. This may be a time prefix and normalized arithmetic midpoint path. Alternatively let $P_i$ be the rotation from one frame at $i$ to a second one, with a common fixed root $o'$. Assume the common paths and overlap of §1. In either case put $H_i=I-P_i$. Use a rooted working frame $r$ with fixed root $o$ and differentiate by $D_{e,r_e^{-1}u}$ on the raw field, where $u$ is any fixed color unit. The two-frame case here can use $o=o'$.

For a path let $m_i(e)$ count the raw occurrences in all alternatives, with multiplicity, and put it zero in the two-frame case. Define
$$
      l_i(e)=m_i(e)+K_3(i,e)+K_3(o,e)+K_3(o',e),\qquad
      b_i(e)=K_2(i,e)+K_2(o,e)+K_2(o',e).
$$
On the cutoffs the following estimates hold:
$$
 \begin{aligned}
   H_i&=O_p(B^{-1/2}),\\
   D_{e,r_e^{-1}u}H_i
      &= g c_{ie}\operatorname{ad}_u+
                  O_p(g B^{-1/2} l_i(e)+g^2 b_i(e)),\\
    |c_{ie}|&\le C l_i(e),\qquad \sum_e l_i(e)\le C L,\qquad
    \sum_e|\beta_{i,s_0}(e)|(l_i(e)+b_i(e))\le C .                  \tag{2}
 \end{aligned}
$$
For the comparison of frames with a smaller patch, use derivatives in the larger frame when the force row extends to its full support. A missing input in one patch gives zero for its own frame derivative.

To verify the path formula freeze the gauge transformation first. Differentiation on a single factor divided by $g$ gives the signed insertion of $u$ at the identity, with the midpoint alternatives receiving signed halves. Its error on the chart is $O_p(g)$. For the adjoint word the leading insertion is therefore the indicated multiple of $\operatorname{ad}_u$. Replacing both surrounding products by identity costs $O_p(B^{-1/2})$ per occurrence by (1), also for any truncated path. When the frame is restored, gauge equivariance leaves only endpoint terms. By [the rooted derivative formula (2)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) their generators are $g$ times scalar multiples of $u$ with $K_3$ bounds plus errors $O_p(g^2 b_i(e))$. Again (1) bounds the product error. For two frames apply the two endpoint derivative formulas directly. On their intersection the input unit in the second frame differs by $O_p(B^{-1/2})$ from $u$ by the same path comparison. These arguments prove the derivative bounds. The last sums follow by line summability, bounded $K_3*K_3$, and bounded $K_3*K_2$ in four dimensions. We will also use $g^2\sum_e b_i(e)\le Cg^2 L^2\le C'gL$.

## 3. Correcting the auxiliary attenuation

For the normalized noisy midpoint of a reserved slot, write $M$ for its noiseless arithmetic mean and $N$ for a standard isotropic Gaussian in four real coordinates. The noise is $gN/2$. [The conditional adjoint mean](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links) is
$$
    \mathbb E_N \operatorname{Ad}_{(M+gN/2)/|M+gN/2|}
                   =\gamma_g(|M|)\operatorname{Ad}_{M/|M|}.
$$
One can compute this attenuation exactly. Put $\tau=g/(2u),\ \kappa=1/(2\tau^2)$ for $u>0$. Rotate to $M=u$ and write $Q=1/\tau+N$. The rotation trace divided by three is $1-\tfrac43|\operatorname{Im}Q|^2/|Q|^2$. Conjugation invariance makes the mean scalar. Integrating $1/|Q|^2$ by its Laplace transform and completing the four Gaussian squares gives
$$
 \mathbb E\frac{|\operatorname{Im}Q|^2}{|Q|^2}
 =3\int_0^\infty (1+2t)^{-3}e^{-2\kappa t/(1+2t)}\,dt
 =\frac32\int_0^1 z e^{-\kappa(1-z)}\,dz.
$$
Here $z=(1+2t)^{-1}$. Thus $\gamma_g(u)=1-4\tau^2+8\tau^4(1-e^{-\kappa})$. This also gives the derivative estimate $|\gamma'_g(u)|\le Cg^2$ on $3/4\le u\le 1$.

Set $c_g=\gamma_g(1)$. On $3/4\le u\le1$ one has
$$
           |1-c_g|\le Cg^2,\qquad
              |\gamma_g(u)-c_g|\le C g^2 |1-u|+C g^4 .             \tag{3}
$$
Indeed after removal of the rotation, expand the smooth adjoint of the normalized quaternion at the identity with argument $1+gN/(2u)$. The first and third order averages vanish by symmetry on $|gN|\le1/2$. The second order term is a constant scalar matrix times $g^2/u^2$ by conjugation symmetry, the fourth remainder is $O(g^4)$, and excluded tails are negligible. This proves (3), uniformly in $u$.

On the good chart $1-|M|=O_p(g^2)$ by the identity $1-|M|^2=|X-Y|^2/4$ for the two transported unit links. On any one transverse path using $n_i$ distinct reserved slots, $n_i\le C L$, replace its deterministic test weight $w_i$ by $w_i c_g^{-n_i}$ **before** the many-step inequality. This deterministic factor is bounded uniformly because $g^2 L=o(1)$. After conditional averaging over the auxiliary noises, independence of the distinct slots on this path multiplies the noiseless product by $\prod_e\gamma_g(|M_e|)/c_g^{n_i}$. The difference of this factor from one costs $O_p(g^4 L)$ by (3), telescoping and $|\gamma_g|\le1$. The bound on the exceptional set uses the original products and the bounded deterministic correction. Overlaps between different paths do not enter this conditional average. Thus a test with total absolute weight $O(1)$ has error $O_p(g^4 L)$ when replacing the corrected noisy transports by the normalized arithmetic ones, also after multiplication at each endpoint by $F_i=O_p(1)$. This is smaller than $L^{-2}$ throughout (1) of the linear-row setting.

