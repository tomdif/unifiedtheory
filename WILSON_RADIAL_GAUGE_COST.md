# Radial gauge rotations with a fourth-power curvature error

28 December 2026 · Deterministic proof for review · [Interior estimate](WILSON_SMALL_ACTION_INTERIOR.md) · [Logarithmic charge](WILSON_LOGARITHMIC_CHARGE.md)

## 1. The rotation cost

Center at the tail $0$ of a marked link $i$. Use Euclidean distance $|x|$ in the radial cutoff and maximum distance in $B_M$. Let $M$ be a large integer, $h_p=|1-P_p|$ the plaquette chord and $\omega_k$ the [modified weight](WILSON_LOCAL_COLOR_SMOOTHING.md#1-the-localized-inequality) with fixed $m\ge1$. There is a linear choice of infinitesimal vertex gauges $b_y(e)$ for $e\in\mathbb R^3$ with $b_0(e)=e$ and support in $B_M$, such that the link velocities $v_k(e)=b_y(e)-\operatorname{Ad}_{U_k}b_z(e)$, $k=(y,z)$, satisfy
$$
 \boxed{\displaystyle
 \sup_{|e|=1}\left(\sum_k |v_k(e)|^2/\omega_k\right)^{1/2}
       \le \left(\frac{2\pi^2}{\log M}
                  +O_m((\log M)^{-2})\right)^{1/2}
             + C M(1+\log M)^{1/4}\|h\|_{4,B_{M+2}} .}              \tag{1}
$$
The constant in the error can depend on fixed $m$. Only edges meeting the support enter. The choice of gauges may depend on the configuration. No differentiability of that choice enters the pointwise estimate.

## 2. Transporting the color

For a base $a$ uniformly chosen in $B_{M+1}$, let $P_y^a$ be the product along the path from $a$ to $y$ in coordinate order $1,2,3,4$. For a positive link $k=(y,z)$ with endpoints in that cube set $g_k^a=|1-P_y^a U_k (P_z^a)^{-1}|$. Then
$$
                 \mathbb E_a\sum_k(g_k^a)^4
                               \le C M^4\sum_{p\in B_{M+2}}h_p^4 .   \tag{2}
$$
Indeed for $k$ on axis $\mu$, move its final step backwards through each segment on $\nu>\mu$ until it combines or cancels with the $\mu$ segment. At most $C M$ swaps are needed. The loop chord is bounded by the sum of the plaquette chords of these swaps, with inversions and conjugations harmless. Its fourth power costs at most $(CM)^3$ times the sum of the fourth powers. For a swap with segment $\nu$, the face has coordinates before $\nu$ fixed by $y$, coordinates after $\nu$ fixed by $a$, and coordinate $\nu$ on the segment between $a_\nu$ and $y_\nu$. Thus any fixed face occurs for at most $C M^{\nu-1} M^{4-\nu} M^2=C M^5$ pairs $(a,y)$, allowing both signs of traversal. Divide by the number of bases, of order $M^4$, to get (2).

Choose a base with at most the mean cost and suppress its superscript. Write $\phi(y)$ for one on $|y|\le1$, zero for $|y|\ge M$ and $\log(M/|y|)/\log M$ in between. Set
$$
                b_y(e)=\phi(y)\operatorname{Ad}_{P_y^{-1}P_0}e.
$$
After a rotation to common frames the velocity splits into the scalar difference times a unit color and a term bounded in norm by $2g_k$ for $|e|=1$. By Cauchy–Schwarz and (2) the latter part costs in weighted norm at most
$$
       2\left(\sum_k\omega_k^{-2}\right)^{1/4}
                  \left(\sum_k g_k^4\right)^{1/4}
                   \le C_m (1+\log M)^{1/4}M\|h\|_{4,B_{M+2}},
$$
with sums on the indicated cube. This uses $\omega_k\ge c_m(1+|y|^2)$. Using only one deterministic path system rooted at the marked vertex would have left large multiplicities in (2).

## 3. The scalar constant

Off the two boundary layers of width two, with $r=|y|$,
$$
  (\phi(y+\hat\mu)-\phi(y))\log M=-y_\mu/r^2+O(r^{-2}),\qquad
                       1/\omega_{(y,\mu)}=r^{-2}+O_m(r^{-3}).
$$
The midpoint and the fixed modification of the weight enter only the second error. After squaring, multiplying by the reciprocal weight and summing over the four outgoing edges, the result times $(\log M)^2$ is $r^{-4}+O_m(r^{-5})$. The inner layer costs $O_m(1)$ in this normalization and the outer layer $O_m(M^{-1})$ by the cutoff difference bound. Comparing to unit-cube integrals of $|x|^{-4}$ with error $O(|y|^{-5})$ shows
$$
         \sum_k(\phi(y)-\phi(z))^2/\omega_k
                  =2\pi^2/\log M+O_m((\log M)^{-2}).
$$
Here $2\pi^2$ is the area of the unit three-sphere. The triangle inequality proves (1).

For any differentiable color vector $f$ transforming at the root by the adjoint and invariant under all other gauges used here, the differential along $v(e)$ is $[e,f]$. Thus, with $\Lambda$ the right side of (1),
$$
        8|f|^2=\sum_{j=1}^3|[e_j,f]|^2
                         \le\Lambda^2\sum_k\omega_k|D_k f|^2 .         \tag{3}
$$
Indeed the columns $v(e_j)/\sqrt\omega$ form a matrix of **operator** norm at most $\Lambda$. Compose it with the matrix of the weighted differential and use the Hilbert–Schmidt norm of the latter. This avoids a factor three from bounding the columns separately. The bracket is twice the cross product in the unit quaternion convention.
