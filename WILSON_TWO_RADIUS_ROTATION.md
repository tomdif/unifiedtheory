# Two different ranges in the gauge rotation

29 December 2026 · Proof for review · [Rooted curvature](WILSON_ROOTED_FRAME_AVERAGES.md) · [One radius](WILSON_PAIRED_GAUGE_CAPACITY.md) · [Application to a charge](WILSON_TWO_THIRDS_CHARGE.md)

## 1. A smooth common frame with bounded total derivative

Use the [Wilson conventions and rectangle maximum](WILSON_PAIRED_GAUGE_CAPACITY.md#2-a-differentiable-common-frame) with
$$
 g=\beta^{-1/2},\quad 1/2<v<2/3,\quad M=\lfloor\beta^v\rfloor,\quad
 \epsilon=(2/3-v)/100,\quad A=\beta^\epsilon .
$$
All periods exceed $10^4 M$. Use the cube of radius $100M$ for $T$. Its exceptional probability for $T>1$ is smaller than every inverse power of $\beta$ by the same strip estimate, which only needs $v<1$. On the cube of radius $2M+2$ construct smooth equivariant matrices $O_x$ from the links into real three by three matrices, of norm at most one, as follows. On $T\le2$ they are rotations from the frame at $x$ to the frame at the origin, $O_x=\operatorname{Ad}_{p_x}$, satisfying
$$
       |1-W_{\rm segment}|\le Cg A\,d^{1/2+\epsilon},
             \qquad W_{xy}=p_x U_{xy}p_y^{-1},                   \tag{1}
$$
on every straight coordinate segment of length $d\ge1$ there, including unit links. On **all** configurations,
$$
               \sup_x\sum_k |D_k O_x|_{\rm HS}^2\le C .           \tag{2}
$$
Here $k$ runs over all lattice links, and the norm includes all three link directions of differentiation and all matrix entries. The sum over positions $x$ is not part of (2).

Use the recursion from the one-radius construction,
$$
   L_3(x,y)=P(x,y),\qquad
   L_{2r}(x,y)=\sum_z w_r(x-z)L_r(x,z)P(z,y),\qquad
   w_r(u)=(2r-1)^{-4}1_{\{|u|_\infty<r\}},
$$
where $P$ is ordered coordinate transport, with start $x$ and end $y$ in the word convention. Let $r_*$ be the first radius $3\cdot 2^j\ge4M+4$ and $B$ the centered cube of radius $M$. **Average the target as well**, using the quaternion
$$
               R_x=|B|^{-1}\sum_{w\in B} L_{r_*}(x,w)L_{r_*}(0,w)^* .
$$
Star here is quaternion conjugation. Take $p_x=R_x^*/|R_x|$ when nonzero and use $O_x=\operatorname{Ad}_{p_x}$ multiplied by a smooth function of $|R_x|$ equal to one from $3/4$ and zero through $1/2$, with zero matrix at the origin of quaternion space. The endpoint transformation is exact because the gauge factors at $w$ cancel. All paths and rectangle interchanges fit in the enlarged cube.

On $T\le2$ each $L_{r_*}(x,w)$ is within $C g A M^{1/2+\epsilon}$ of the ordered path, by summing the rectangle costs at doubled radii as in the [original recursion](WILSON_UNIFORM_PATH_GAUGE.md#2-keeping-the-path-estimate-on-all-shorter-scales). The product of the two ordered paths differs from $P(x,0)$ by the same order, by sorting a bounded number of straight segments. Consequently $|R_x|\ge3/4$ for large $\beta$. For two starts separated along an axis by $d$ the segment estimate for $L_{r_*}$ is uniform in the target. Indeed at radius comparable to $d$ use the ordered-path comparison, and at each higher radius bound the change in weights by $O(d/r)$ against the $O(g A r^{1/2+\epsilon})$ path discrepancy. The sum is $O(g A d^{1/2+\epsilon})$. If the initial radius for this comparison is already the final radius the ordered-path comparison suffices. Right multiplication by $L_{r_*}(0,w)^*$ is a contraction independent of the start being compared. Average and normalize to obtain (1).

To check (2), expand the two recursions as a distribution of paths. For the first one the intermediate vertices are independent draws in cubes about $x$, one for each radius $r=3,6,\ldots,r_*/2$ with law $w_r$. The last destination is uniform on $B$ independently of these draws. An ordered piece from the radius $r$ draw to the next has length $O(r)$, and each endpoint has independent coordinates of largest point mass $O(1/r)$, including at the top. For a specified link to occur, the three spectator coordinates must be specified. Each of those is taken from one or the other endpoint according to the axis order. The probability is at most $C r^{-3}$, even if both orientations are counted. The sum of these probabilities over links is at most $C r$. Thus their counting $\ell^2$ norm is at most $C/r$. The initial piece has bounded length. The second recursion, read backwards from the common target, obeys the same bounds using its marginal law. Independence between the two paths is unnecessary for this estimate.

A derivative of a unit word is bounded in norm by a constant times the number of visits to that link. Take expectations and use the triangle inequality in counting $\ell^2$, summing $C/r$ over the geometric radii of both paths. The final cutoff and normalization are smooth with uniformly bounded derivative. This proves (2).

## 2. A second cutoff

Take $s,t$ to be powers of two with $s\asymp\beta^{1/6}$, $t\asymp\beta^{1/3}$. Use the same fixed radial cutoff at both radii for the [truncated Green functions](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#1-compactly-supported-bands) $G_s,G_t$ of the scalar lattice Laplacian, acting componentwise by convolution. Let $d$ now denote exterior difference from links to plaquettes. On plaquettes based at $x$ put $F_x^p=O_x\operatorname{Im}U_p$ using the indicated orientation even outside $T\le2$. Set
$$
 B_l=(d^*(G_t-G_s)*F^p)_l,\qquad
 h_*=\beta^{-2/3+4\epsilon},\qquad B_*=\max_l |B_l|/h_*              \tag{3}
$$
for positive links with tails within maximum radius $3M/2$. The notation for the operator in (3) means apply $d^*$ after convolution. Let $\kappa$ equal one through one, zero from two, linear in between. Use
$$
 \mathcal H=\{T\le1,\ B_*\le1\},\qquad \chi=\kappa(T)^2\kappa(B_*)^2 .
$$
Both are gauge invariant. We have
$$
  \Pr(\mathcal H^c)=O_N(\beta^{-N})\quad\text{for every }N>0,\qquad
  |D\chi|\le C\sqrt\chi\,\beta^{1/2-\epsilon}\quad\text{a.e.}        \tag{4}
$$

Indeed telescope $G_t-G_s$ into $G_{2r}-G_r$ with $s\le r<t$. After one difference each scalar kernel has size $O(r^{-3})$ and first differences $O(r^{-4})$ on support of side $O(r)$. Divide by $r$ to apply the [common-frame estimate (1)](WILSON_ROOTED_FRAME_AVERAGES.md#1-the-estimate). All enlarged boxes needed fit, since $t=o(M)$. There are polynomially many tests. On $T\le2$ outside their exceptional event,
$$
             \max_l |B_l|\le C(g A/s+g^2 A^2 t)
                              \le C\beta^{-2/3+2\epsilon}=o(h_*).
$$
For the derivative at any configuration with $T\le2$, each shell kernel has counting $\ell^2$ norm $O(1/r)$ and $\ell^1$ norm $O(r)$. Differentiating the plaquette itself uses the first norm by bounded incidence. Differentiating the frame uses the second, times $C g A$ by (2) and the unit-face estimate. Thus
$$
     \max_l |D B_l|\le C(s^{-1}+g A t)\le C\beta^{-1/6+\epsilon}.
$$
Taking a maximum costs no counting factor. Together with $|DT|\le C/(g A)$ from simple rectangle traversal, this gives (4). In particular this cutoff can be differentiated against densities which may concentrate at the edge of the good event. Only the estimate of its **ordinary** probability uses the auxiliary midpoints.

## 3. Splitting the two parts of the Hodge identity

Use the notation of the [one-radius expansion](WILSON_PAIRED_GAUGE_CAPACITY.md#3-approximating-the-connection-by-a-gradient-and-a-force). On $T\le2$ the imaginary link $u=\operatorname{Im} W$ satisfies
$$
      du=F^p+O(g^2 A^2),\qquad
      j_k=O_{x(k)}D_k S=(d^*d u)_k+O(g^2 A^2)
$$
in the left derivative convention. The frame is held fixed in the Taylor expansions. For $\xi=\nabla^*(G_t*u)$ one has $|\xi|\le C g A t$ on the needed vertices. On $T,B_*\le2$, for the links of (3),
$$
 \boxed{\displaystyle
            u=\nabla\xi+G_s*j+E,\qquad |E_l|\le C h_* .}           \tag{5}
$$
In fact apply $\Delta=\nabla\nabla^*+d^*d$ to $G_t*u$, with $\Delta G_t=\delta_0-\psi_t$. Use $j$ for $d^*d u$ only under $G_s$, and $F^p$ for $du$ under the remaining difference. This gives exactly
$$
    u=\nabla\xi+G_s*j+B+\psi_t*u+O(g^2 A^2(s^2+t)).
$$
Along each straight line of length $O(t)$ every partial sum of $u$ is bounded by $C(g A t^{1/2+\epsilon}+g^2 A^2 t^2)$ by expanding the segment in (1), since $g A t=o(1)$. Summation by parts in that direction, using $|\psi_t|\le C t^{-4}$ and $|\partial\psi_t|\le C t^{-5}$, costs $C/t$ over all lines. Hence
$$
       |\psi_t*u|\le C(g A t^{-1/2+\epsilon}+g^2 A^2t).
$$
All terms left after the gradient and force are $O(h_*)$. This proves (5).

The advantage is that the skew form used to cancel the force can have radius $s$ even when the gradient eliminates a whole band out to $t$. The error terms $g^2s^2$, $g/s$, $g^2t$ and $g/\sqrt t$ all have power $-2/3$ at the chosen radii, before the small losses. The gain needs a probabilistic estimate for $B$, but the derivative bound is deterministic throughout the support of the cutoff.
