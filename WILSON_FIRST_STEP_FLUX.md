# The first Wilson decrement in the 79-path scheme

27 December 2026 · Computer-assisted proof for review · [Quadrature and error bounds](WILSON_FIRST_STEP_QUADRATURE.md) · [Laurent coefficients](scripts/wilson_first_step_flux.py) · [One-loop convention](WILSON_ISOTROPIC_LOOP.md)

## 1. Result and interpretation

Take the four-dimensional $SU(2)$ Wilson action $b\sum_p(1-\mathrm{Re}\,U_p)$ with unit quaternions and $b=4/g^2$. At each scale-two output link in direction $i$ form the weighted mean $M$ of the 79 ordered transport paths in [the transverse rule](WILSON_ISOTROPIC_ALIASES.md). The three transverse offsets are independent with masses $(1,2,1)/4$ at $-1,0,1$. The path uses a uniform order of nonzero offsets, takes two $i$ steps, then reverses the offset path after translation. Write $t=|M|$. Use the normalized observation with leading cost
$$
 \alpha\,r(t)\big(1-V\cdot M/t\big),\qquad
 r(t)=\frac{t}{\sqrt{c+(1-c)t^2}},\qquad c=\frac1{401}.
$$
Use either $\alpha=12$ or $\alpha=12.015/\sqrt{1+0.05^2}$. Work on the regular branch, on the cover. With $B$ the **output plaquette angle** in plane $01$, write $K(B)$ for the first pivot in the fine links with a rooted cell tree fixed. Per output site let
$$
 d_0=-2[B^2]\left\{\tfrac12\tau\log K(B)
                   -\tfrac32\sum_{i=0}^3\log r(t_i(B))\right\}.
$$
Here $\tau$ includes all real colors, only zero total displacement, and all 49 free links per cell. Thus $d_0=-\lambda_{0,0}$ in [the normalized one-loop calculation (1)](WILSON_ISOTROPIC_LOOP.md). **For both choices of $\alpha$**
$$
                  \boxed{0.829013< d_0 <0.829035.}                    \tag{1}
$$

This corrects a proposed input to [Route D, MH4T §1.2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4T_MULTISTEP_AXIAL49_INDUCTION_GV_CRUSH_AND_BALABAN_GLUING.md). For the raw Wilson stiffness, the upper side $d_0\le5\kappa/4$ of H-1Loop-J fails already at $k=0$, where $\kappa=11\log(2)/(3\pi^2)\simeq0.257512$. Even the charged determinant alone gives a decrement above $0.58$. The finite-flux numbers in [MH4O §4.2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4O_UNCONDITIONAL_KSTAR_ZERO_RP_WIGHTMAN_AND_MULTI_J_BETA0.md) are consistent with a large initial transient. This calculation takes the derivative at **zero** field in the bulk. It does not infer the derivative from one allowed flux on a small torus.

The result also covers the specific concern that MH4O used a constant polar precision. For the same flat $\alpha$ and the constant rule $r=1$, the decrement belongs to $[d_0,d_0+3c/8]$ by §5. Retaining $r$ in the Hessian but omitting the scalar normalization would instead give $d_0+3c/8$. All these conventions violate the upper bound. The conclusion concerns the stated 79 paths, Wilson input and stiffness measured directly by curvature. An already shifted coupling coordinate can give a different increment.

## 2. Extracting a constant field from small Fourier modes

Here is an alternative to a shrinking-flux limit of magnetic cells. Freeze the 15 fine links of a spanning tree in each $2^4$ cell. The root is its even corner. The directions are [the balanced choice](mass_gap_swarm_20261221/route_d_rg_bridge/mh4t_cert.cpp), namely for children $b=1,\ldots,15$ in little-endian bit order
$$
    (0,1,1,2,2,2,1,3,0,1,0,3,0,3,1).
$$
Remove the link in that direction entering the child. Tree gauge has constant Haar Jacobian by successively using the independent vertex rotations off the root. At the background one can freeze the tree to its **background values**. Taking it to the identity rotates the remaining left tangents by orthogonal matrices.

On the fine cover take links $\exp(\mathbf i f(x_0))$ in direction 1, and identity elsewhere. For **any** small bounded $f$ use the off-stationary extension consisting of the fine Wilson Hessian in left exponential coordinates, plus $\alpha\sum_i r(t_i)P_i^*P_i$ at each cell, restricted to free links. Here $P_i$ is the left-frame derivative of $M_i/t_i$ and $V_i$ follows $M_i/t_i$ in evaluating the background. The pivot itself differentiates in the fine links **at fixed** $V$. This is why there is a pin Hessian. Terms differentiating $r$ do not enter that Hessian at alignment.

For $f(x_0)=F x_0$ this is the desired pivot. The oppositely oriented Wilson staples cancel in the gradient. The detours contribute opposite phases of size $2F$ for either direction of the plane, giving $t_0=t_1=\cos^2 F$, $t_2=t_3=1$. The aligned output has $B=4F$. Both the fine field and the output are then on the stationary background branch. For variable $f$ we will use no such stationarity claim.

Let $L(f)$ be the trace of $\tfrac12\log K(f)$ **on diagonal entries based in cell zero**. Adding any constant $a$ to $f$ is a site gauge transformation on the cover, given by $\exp(-\mathbf i a x_1)$. It conjugates the pivot by rotations diagonal in the link labels, also for the stated extension away from a stationary solution. The diagonal trace is invariant. Consequently its mixed second derivative at zero has coefficients $C_{uv}$ in the fine heights satisfying
$$
 \sum_u C_{uv}=0,\qquad \sum_v C_{uv}=0 .
$$
For formal variations $e^{ipx_0},e^{-ipx_0}$, take the complex bilinear extension of the real second derivative. Then
$$
 [p^2]\sum_{u,v} C_{uv}e^{ip(u-v)}
  =-\tfrac12\sum_{u,v} C_{uv}(u-v)^2
  =\sum_{u,v} C_{uv}uv
  =\left.\partial_F^2 L(Fx_0)\right|_{F=0}.                          \tag{2}
$$
Since $B=4F$, divide this result by **16**, then change sign for the decrement. The normalization contributes $-3c/8$ separately.

For clarity, the locality justification for (2) follows. At zero field the real symbol is positive semidefinite as a sum of squares, and is invertible by the residual test in [the quadrature proof](WILSON_FIRST_STEP_QUADRATURE.md). Hence it has a positive lower bound. The pivot has bounded range. Small bounded $f$ preserve a common spectral interval in $(0,\infty)$. The same is true for small **slopes** on the cover. To see this, restrict a test vector to every translated box of side $l$, divide the sum of its restricted quadratic forms by $l^4$, and compare with the original form. Each nonzero matrix entry loses a fraction $O(1/l)$, giving error at most $C\|v\|^2/l$ by bounded absolute row and column sums. On a box and its fixed enlargement subtract the central constant by gauge, so the coefficients differ from the flat ones by $O(l|F|)$. Take $l$ large, then $|F|$ small.

Choose $s>0$ with $\|I-sK\|\le\theta<1$ throughout these real neighborhoods. Expand the log in powers of $I-sK$. The term of degree $j$ contributing to cell zero uses only a box of radius $O(j)$ and can be computed with the compression to that box. Each derivative costs a polynomial in $j$ times $\theta^{j-2}$ for the first two derivatives, by the product rule with the undifferentiated powers estimated in operator norm. Slope derivatives cost at most two extra powers of $j$ in total. There are only polynomially many heights. This proves absolute convergence with the moments in (2), allows the unbounded slope test, and permits computing the mixed derivative first on tori with commensurate $p$ and then taking the cover limit. Indeed the mixed diagonal trace is independent of the base cell since the external phases cancel, and each finite-degree trace stabilizes before the tail. Density and continuity give real $p$.

## 3. Exact coefficient generation

Use the neutral real tangent along $\mathbf i$ and one complex tangent $z\mathbf j$ for the two charged real coordinates. The half-log has weights $1/2,1$ respectively. With $a$ the prefix phase of a path, take the prefix **before** a forward link and **after** a backward link. A signed charged tangent insertion has multiplier $\sigma e^{2\mathbf i a}$, $\sigma=\pm1$.

For a real linear phase $d(f)=\sum_u d(u) f(u)$ put $d_j=\sum_u u^j d(u)$ for $j=0,1,2$, and
$$
 J(d)=d_1^2-d_0d_2=[p^2]d(e^{ip\cdot})d(e^{-ip\cdot}).
$$
The mixed derivative of $\exp(\mathbf i d)$ or $\cos d$ at zero therefore contributes $-J(d)$ at order $p^2$. In the following formulas $d_0$ as a moment is local to the phase and is unrelated to the decrement in (1).

* For a positively oriented plaquette let $\phi$ be its total phase. For insertions $h,l$ the neutral matrix entry is $\sigma_h\sigma_l\cos\phi$. The charged one is $\cos\phi$ on the diagonal, otherwise $\sigma_h\sigma_l\exp(\mathbf i d)$ with
$$
             d=2(a_l-a_h)-\operatorname{sign}(l-h)\phi .
$$
Indeed $(z\mathbf j)(w\mathbf j)=-z\bar w$, and conjugating the ordered product for the opposite matrix entry reverses the angle.
* For a pin write $\phi_P$ for each total path phase, $\bar\phi$ for its weighted average and $\delta_P=\phi_P-\bar\phi$. The mean has argument $\bar\phi+O(f^3)$ and length $1-\tfrac12\sum_P w_P\delta_P^2+O(f^4)$. Up to second order, $P_i$ in the charged sector has terms $w_P\sigma_h\exp(\mathbf i(2a_h-\delta_P))/t$. In the neutral sector the corresponding numerator has $\cos\delta_P$ instead of the exponential. These follow by rotating the variation back by the output and projecting to the tangent.
* Thus a pin pair $h\in P,l\in Q$ has weight $\alpha w_Pw_Q\sigma_h\sigma_l$. For the charged exponential use the phase $d=(2a_l-\phi_Q)-(2a_h-\phi_P)$. In the mixed coefficient use $-J(d)$ for charge and $-J(\delta_P)-J(\delta_Q)$ for neutral. In **both** add
$$
        (2-c)\sum_P w_P J(\delta_P)
$$
from $r(t)/t^2$. The sum equals $2$ for either direction of the plane and zero otherwise. Each $\delta_P$ has zeroth moment zero.

Use a Fourier mode $e^{ik\cdot x}$ in **coarse** cells. In the table, a row in cell $x$ and column in $y$ from a plaquette or pin based in cell zero have multiplier $e^{ik\cdot(y-x)}$. Accumulate six matrices with this multiplier. $H$ is the flat pivot. $C,N$ use the mixed $p^2$ coefficients above for charge and neutral. $T_j$ for $j=0,1,2$ use only the charged exponentials, with weight times
$$
                  \sum_u (u-x_0-y_0)^j d(u).
$$
In fact the first variation transfers $k-pe_0$ to $k+pe_0$ because $p$ is in fine units, giving $e^{-ip(x_0+y_0)}$ in addition to the multiplier and the external phase. Neutral first variations vanish. The charged first vertex is
$$
             V(p)=\mathbf i T_0-p T_1-\tfrac12\mathbf i p^2 T_2+O(p^3).
$$
Each $T_j$ is anti-Hermitian on real momenta, so $V(-p)=V(p)^*$. [The integer generator](scripts/wilson_first_step_flux.py) groups occurrences at a fixed link before pairing them. This uses only polarization
$J(b-a)=J(b)+J(a)-(2a_1b_1-a_0b_2-a_2b_0)$.
The common path denominator is 384. At $\alpha=12$ the six Laurent tables together use denominator $1,231,872$ and 39,729 nonzero triples of displacement, row and column. All displacements have coordinates in $\{-1,0,1\}$.

## 4. Integral

Define $H_j$ by multiplying each flat coefficient by $(y_0-x_0)^j$ before Fourier summation. Write $G=H^{-1}$ and
$$
 X=G T_0,\qquad Y=G(H_1X-T_1),\qquad
 Z=G\big((H_2 X-T_2)/2-H_1Y\big).
$$
Then $G(k+pe_0)V(p)=\mathbf i X+pY+\mathbf i p^2 Z+O(p^3)$, by multiplying on the left by $H(k+pe_0)$. The opposite factor is obtained by changing $p$ to $-p$. The coefficient of $p^2$ in the trace of their product is $-2\operatorname{tr}(XZ)-\operatorname{tr}(Y^2)$.

The mixed derivative of $\operatorname{Tr}\log K$ is $\operatorname{Tr}(G K_{uv})-\operatorname{Tr}(G K_u G K_v)$. In the second term center the integration momentum between the external modes. Equations (2) and the two color weights give, using normalized Haar measure on the momentum torus,
$$
 d_0=\int_{\mathbb T^4}
 \frac{-\operatorname{tr}(G N)/2-\operatorname{tr}(G C)
       -2\operatorname{tr}(XZ)-\operatorname{tr}(Y^2)}{16}\,dk
       -\frac{3}{3208}.                                             \tag{3}
$$
There is only one ordered product in the mixed log derivative. Using two would change the sign of the numerical answer.

The approximate decomposition at $\alpha=12$ is

| Term | Contribution |
|---|---:|
| Neutral determinant | $+0.240141391$ |
| Charged, mixed vertex | $+1.756409078$ |
| Charged, pair of first vertices | $-1.166591686$ |
| Normalizing density | $-0.000935162$ |
| Total | $+0.829023621$ |

[The error budget](WILSON_FIRST_STEP_QUADRATURE.md) uses a Laurent inverse residual, contour quadrature and a node residual test. It gives (1) independently for both pin strengths. The printed digits in the table illustrate the cancellation. Only the enclosing bound is asserted. An independent choice of tree in [the small grids](data/wilson_first_step_flux.json) changes the individual charged terms considerably, while giving the same limiting sum within the resolution of that diagnostic.

## 5. Two consequences

At fixed flat $\alpha$, let $U$ denote the positive portion of the flat pin Hessian from directions 0 and 1. It has rank at most two in a single color, and $0\le U\le H$. The change from $c=0$ to $c=1/401$ subtracts $2c U$ from **each** of $C,N$, fixing $G,T_j$. Hence the determinant decrement increases by
$$
            \frac{3c}{16}\int\operatorname{tr}(GU)\,dk\in[0,3c/8] .
$$
The normalization subtracts $3c/8$, proving the comparison in §1.

For the running coupling, inserting $d_0$ at scale zero changes the leading decrement there by more than $0.571$ relative to the limiting $\kappa$. This difference persists as $b_0\to\infty$. It cannot go in a uniformly $O(1/b_0)$ error. If the [summable transient estimate (2)](WILSON_ISOTROPIC_LOOP.md) is used, the coordinate change $x_i=b_i+\sum_{l\ge i}(\kappa-d_l)$ gives the constant leading step in $x$. Doing that still requires control of the rest of the action over many steps. This calculation by itself provides no such uniform nonlinear bound and no infrared spectral gap.

