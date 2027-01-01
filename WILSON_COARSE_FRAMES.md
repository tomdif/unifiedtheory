# Joining local Coulomb gauges by a coarse grid of rotations

29 December 2026 · Deterministic proof for review · [Overlap estimate](WILSON_OVERLAP_ROTATION.md) · [Global correction](WILSON_PRIMITIVE_GAUGE.md)

## 1. Cover and inputs

Take a four-dimensional open cube of $L$ vertices per side and an integer $s\ge8$, $L\ge 13s$. Let $n=\lceil (L-1)/s\rceil$, $M=1+n$ and $\lambda=\log(2L)$. On each axis choose centers $\lfloor i(L-1)/n\rfloor$ for $0\le i\le n$, with consecutive gaps comparable to $s$ and at most $s$. Their products define centers $p_i$ indexed by the coarse grid. At each center take a local open cube $P_i$ with $12s+1$ vertices per side, translating the nominal cube into the large one at outer boundaries. Use the tensor product of the linear interpolation weights on the center grid for a partition of unity $\chi_i$. The weights are nonnegative, supported within distance $s$ of $p_i$, have first differences at most $C/s$, and have bounded overlap also after a bounded number of lattice shifts.

Suppose each $P_i$ has a gauge $G^i$ in which the unscaled logs $u^i$ satisfy
$$
 u^i=d_i^*\Theta^i,\qquad
       \max(\|u^i\|_\infty,\|\Theta^i\|_\infty)\le t,\qquad
                                  \lambda M t\le c                 \tag{1}
$$
for sufficiently small $c$. Then there is a gauge $G$ on the large cube with unscaled logs $u$ satisfying
$$
 \boxed{\displaystyle
 u=d^*\Theta+v,\quad \|\Theta\|_\infty\le C t,\quad
 \|v\|_\infty\le C\lambda M t/s,\quad
 \|u\|_\infty\le t+C\lambda M t/s.}                                 \tag{2}
$$
No probability hypothesis is needed in this argument.

## 2. Choosing the constant rotations

For adjacent coarse vertices choose $H_{ij}$ equal to $G^i_y(G^j_y)^{-1}$ at one point of the overlap, with $H_{ji}=H_{ij}^{-1}$. By [the overlap estimate (2)](WILSON_OVERLAP_ROTATION.md#1-the-estimate) the discrepancy at any other point there is at most $C\lambda t$. Every unit coarse square has a common intersection of the four cubes, so its ordered $H$ product differs from identity by at most $C\lambda t$. Use the four actual transitions at a common point, for which the product telescopes. All estimates here are in quaternion chord distance, preserved by multiplication by units on either side.

For each coarse vertex $i$, choose $R_i$ equal to the $H$ product along the path from the all-zero index to $i$ that completes coordinates in increasing order. For a positive neighbor $j$ append that step to the path to $i$. Move it left across all the steps in later coordinates to obtain the path to $j$. There are at most $3n$ moves, each changing the product by at most one square error. Hence
$$
                          |R_i H_{ij}-R_j|\le C M\lambda t.         \tag{3}
$$
The reverse inequality with exchanged indices follows by inversion of the edge. For any indices active within distance two of a common fine vertex, and at every vertex in that neighborhood, it follows that
$$
                       |R_i G^i_y-R_j G^j_y|\le C M\lambda t .      \tag{4}
$$
Indeed one can join the indices by a bounded number of coarse steps with each intermediate center between their coordinates, hence all the relevant cubes contain that neighborhood. The overlap bounds apply there. If larger fixed shifts are used one may increase the fixed sizes of the local cubes and the minimum $s$ accordingly.

## 3. Assembly and its error

Let $G_y$ be the normalization to unit length of $\sum_i\chi_i(y)R_i G^i_y$. The norm before division is at least $1/2$ by (4). For a relevant $i$ write $h^i_y=G_y(G^i_y)^{-1}$. We have, on the needed stencil neighborhoods,
$$
                   |h^i_y-R_i|\le C M\lambda t,\qquad
                   |D h^i_e|\le C M\lambda t/s .                   \tag{5}
$$
Indeed normalize the sum in the $i$ frame first. Terms differentiated in the weights can have the constant $R_i$ subtracted by the partition identity and then use (4). The other terms are bounded by the gradient estimate in [the overlap proof](WILSON_OVERLAP_ROTATION.md#1-the-estimate), since each active stencil has distance comparable to $s$ from any artificial wall. The normalized map has bounded derivative on these sums. This proves (5) including at the real outer wall. The same proof applies wherever an index has nonzero weight on one of the neighboring cells even if its weight at $y$ vanishes.

At a link $e=yz$ with relevant index $i$, the transformed group element is $h^i_y e^{u^i_e}(h^i_z)^{-1}$. Replacing $h^i_z$ by $h^i_y$ and taking the local log therefore gives
$$
                    u_e=\operatorname{Ad}_{h^i_y}u^i_e+O(M\lambda t/s).
$$
This proves the sup estimate in (2). Multiply by $\chi_i(y)$ and sum. Use [the product rule (1)](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) with weights $\chi_i\operatorname{Ad}_{h^i}$ and define
$$
             \Theta_f=\sum_i\chi_i(y_f)\operatorname{Ad}_{h^i_{y_f}}\Theta^i_f
$$
at face base $y_f$. For a contributing incidence all cells needed inside $P_i$ are present, by the support margins or the common outer wall. Thus the identity is the open adjoint on the **large** cube without any further boundary term. The product errors have size at most $C(1/s+M\lambda t/s)t$ by (5) and bounded overlap. Together with the log replacement this proves (2).

## 4. Consequence

If $M^2\lambda^3 t$ is small enough, (3) of [the primitive calculation](WILSON_PRIMITIVE_GAUGE.md#3-removing-an-approximately-transverse-error) holds by $L\le Ms+1$. Thus after one further rotation $\exp(\zeta)$ the unscaled logarithm $u^C$ satisfies
$$
 \begin{aligned}
     D^*u^C&=0,&
      \|T^*u^C\|_\infty &\le C M^2\lambda^2 t,\\
     \|u^C\|_\infty&\le t+C\lambda^2 M t/s,&
       \|D\zeta\|_\infty &\le C\lambda^2 M t/s .                    \tag{6}
 \end{aligned}
$$
On each active stencil the final relative rotation $\tilde h^i=e^\zeta h^i$ has gradient at most $C\lambda^2 M t/s$. In particular $|u_e^C-\operatorname{Ad}_{\tilde h^i_y}u^i_e|\le C\lambda^2 M t/s$. Formula (6) describes a sufficient deterministic condition, including the cost of accumulating the coarse rotations. A bound on the individual fine link logs alone was not used in place of (1).

