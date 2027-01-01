# Local Wilson score and cube identity in a Coulomb representative

29 December 2026 · Proof for review · [Patch estimates](WILSON_COULOMB_PATCH_MOMENTS.md) · [Composite averages](WILSON_COMPOSITE_CURVATURE_BOUNDS.md) · [Finite checks](scripts/wilson_second_price_checks.py) · [Record](data/wilson_second_price_checks.json)

Use the periodic $SU(2)$ Wilson law, chart, $L\asymp B^{7/10}$, $b=B^2$, $g=1/B$, $a,F$, and $O_p$ convention of the [patch estimates](WILSON_COULOMB_PATCH_MOMENTS.md#1-estimates). The basis of imaginary quaternions is orthonormal for the unit three-sphere, so $[u,v]=2u\times v$. We use the ordinary cubical differentials $D,d,d_2$ in degrees zero through two. A face $f$ is based at its least vertex $x(f)$, oriented using increasing coordinates. All indices in local products below belong to the patch. For a link score take an interior link with all its incident faces in the patch.

## 1. Lift and derivatives

The transformations $G_y$ are specified up to a common left multiplication, sampled with probability Haar law. Write $r_y=\operatorname{Ad}G_y$, and write $r_e$ for the frame at a link's tail. A fixed raw derivative $\partial_{e,h}$ multiplies $U_e$ on the left by $\exp(tg h)$, with $|h|=1$. Choose the lift restoring Coulomb gauge by vertex rotations $\exp(tg\zeta_y)$ to first order with $\sum_y\zeta_y=0$. This lift preserves the raw integration by parts formula. In a rooted local section the lift adds a vertical field $q\omega(U)$ on the common multiplier $q$, of Haar divergence zero by left equivariance. This also follows from [the moving frame construction](WILSON_COULOMB_BOX_LAW.md#5-differentiating-moving-frames), whose smallness requirement for the differential here is $g L B^\epsilon=o(1)$.

For the fixed basis $u_1,u_2,u_3$ put
$$
 L_{e,j}=\sum_i (u_j\cdot r_e u_i)\,\partial_{e,u_i}.
$$
Thus the insertion direction in the current frame is $v=u_j$. For raw derivatives use $v=r_e h$. We use $J_0=\Delta_0^\dagger D^*$ and $\Pi=I-DJ_0$ on the open cube. Set $K_m(x,e)=(1+|x-e|)^{-m}$ using cell centers and $H(x,e)=\log(2+|x-e|)K_3(x,e)$. We have
$$
\begin{split}
 \zeta_y&=J_0(y,e)v+g\,O_p(K_2(y,e)),\qquad |\zeta_y|\le C K_3(y,e),\\
 \partial_{e,h}r_y&=g\,\operatorname{ad}(\zeta_y)r_y,\\
 \partial_{e,h}a_l&=\Pi(l,e)v+g\,O_p(H(l,e)),\\
 \partial_{e,h}F_f&=d(f,e)v+g\,O_p(K_3(f,e)).
\end{split}                                                        \tag{1}
$$
The same estimates apply to $L_{e,j}$. For these moving derivatives the coefficients of $g$ in (1), defined by exact subtraction and division, have joint limits with all fixed moments at fixed interior offsets as the distance to the walls tends to infinity. Here and below joint limits refer to convergence in law with convergence of polynomial moments, also jointly with any fixed collection of $a,F$.

Indeed differentiation of the link logarithm gives
$$
 \partial a_l={\bf1}_{l=e}v-D\zeta_l+E_l,\qquad
 |E_l|\le Cg|a_l|({\bf1}_{l=e}+|\zeta_y|+|\zeta_z|),\qquad
 \zeta=J_0({\bf1}_e v+E)
$$
for $l=yz$. The equation is linear in the variation and its inverse exists by contraction in $\sup_y|\zeta_y|/K_3(y,e)$. The perturbation costs $C g B^\epsilon L$ by $K_3*K_3\le C K_2$ and $K_2\le C L K_3$. Here convolutions are absolute sums with the open grid truncated. This proves smooth local sections by the implicit function theorem, since the mean-zero infinitesimal slice is complementary to common rotations. Using (2) of the patch estimates gives $E_l/g=O_p(K_3(l,e))$. Then $J_0 E/g$ has bound $C_p K_2$ and $\Pi E/g$ has bound $C_p H$. For the latter use
$$
        K_4*K_3(x,e)\le C\log(2+|x-e|)K_3(x,e).
$$
For separation $R\ge2$ the two regions at distance below $R/2$ from either endpoint give $O(R^{-3}\log R)$ and $O(R^{-3})$, respectively. Outside these regions sum the two comparable-scale shells and then the larger dyadic shells. This keeps the logarithm local to the pair.

For each fixed entry, $E_l/g$ has a limit by smooth expansion of the logarithm using the first term for $\zeta$ and the [local Gaussian law](WILSON_COULOMB_PATCH_MOMENTS.md#6-the-potential-and-its-local-limit). In $J_0 E/g$ and $\Pi E/g$ the tails around fixed entries go to zero uniformly in every fixed moment by the same absolute convolution bounds. The fixed kernels converge to their infinite-grid versions by the reflected-box construction and the vanishing contribution of distant images. This proves the joint limit statements so far.

All formulas are used with smooth cutoffs equal to one on the $B^\epsilon$ chart and supported at most at $2 B^\epsilon$, using uniqueness on the enlarged chart. A product of radial link factors extends by zero by compactness and the interior smooth sections. Cutoff derivatives are polynomially bounded and vanish outside a negligible event. Use nested cutoffs if a product contains several chart factors. Contributions from changing cutoffs, including differentiated factors, are $O_N(B^{-N})$ for every fixed $N$ in all fixed moments for the polynomially many terms used below. For identities involving derivatives, always differentiate in the smooth chart before restriction.

## 2. The trace improvement and the score

For $e$ on the oriented boundary of $f$, let $H_{fe}$ be the product in this frame from $x(f)$ to the tail of $e$ in the boundary word. Stop before a positive occurrence and just after a negative one. Put $R_{fe}=\operatorname{Ad}H_{fe}$ and $A_{fe}$ equal to the signed sum of $a_l$ along that path. Then $R_{fe}=I+g\operatorname{ad}A_{fe}+O_p(g^2)$, with a local Taylor coefficient at order two. Put $y_f=\operatorname{Re}U_f^C$. Direct differentiation gives
$$
 \partial F_f=d(f,e)\{y_f R_{fe}v+g(R_{fe}v)\times F_f\}
                         + g[\zeta_{x(f)},F_f].                    \tag{2}
$$
Take the term in braces to be absent off the boundary of $f$. This finishes (1) including the assertion about limits. The color trace has the stronger estimate
$$
 \sum_j u_j\cdot L_{e,j}F_f=3d(f,e)+g^2 T_{fe},\qquad
                         T_{fe}=O_p(K_2(f,e)).                    \tag{3}
$$
Indeed $y_f-1=-g^2|F_f|^2/(1+y_f)$ on the chart. The first-order rotation in $R_{fe}$ is skew. Both $u_j\times F_f$ and $[J_0(x(f),e)u_j,F_f]$ have zero component in direction $u_j$. The only remaining term off the boundary comes from $(\zeta-J_0 v)/g$ in (1). These facts and the second-order local Taylor expansion give the joint limits of $T_{fe}$.

Let $L_e^*1$ be the vector with components $L_{e,j}^*1$ for the Wilson and free Haar law. The raw logarithmic derivative of the density for an insertion $v$ is $-\sum_f d(f,e)\,v\cdot R_{fe}^{-1}F_f$. This follows from $bg^2=1$ and the real part of a quaternion product. The divergence of the moving coefficients has components in the vector
$$
        g\sum_i[\zeta_{y}(e,r_e u_i),r_e u_i],\qquad y=\operatorname{tail}(e).
$$
Here $\zeta(e,v)$ denotes the solution for input $v$. Linearity allows the orthonormal basis $r_e u_i$ to be replaced by $u_i$ in both slots. The scalar leading kernel $J_0(y,e)$ gives zero bracket. Thus this divergence divided by $g^2$ has bounded moments and a joint limit by (1). Subtracting the divergence in the adjoint gives
$$
 L_e^*1=(d^*F)_e+g Z^1_e+g^2 R^1_e,\qquad
               Z^1_e=-\sum_f d(f,e)[A_{fe},F_f].                 \tag{4}
$$
The vector $R^1_e$ has bounded moments and a joint limit. It can contain a nonlocal contribution from the frame divergence.

## 3. The other half of the Hodge identity

For a unit three-cell $c$ there are fixed paths $H_{cf}$ to the bases of its faces, a common starting corner, and an order of those faces so that
$$
         \prod_{f\subset\partial c} H_{cf}(U_f^C)^{d_2(c,f)}H_{cf}^{-1}=1 .
$$
To see this as a word identity, start with a square on the boundary sphere and attach the four side squares in cyclic order, then the last square. At each attachment replace the shared boundary arc by its complementary arc with the same endpoints. The change of the based boundary word is insertion of a conjugated face word with the boundary orientation. Moving the insertion to the start conjugates it by a boundary prefix. Rotate each face word to its designated base by extending the path. The last attachment cancels the whole boundary. This construction is translated identically for cells of a given type.

Write $\sigma_f=d_2(c,f)$, and $A_{cf}$ for the signed sum along the paths. Expand the imaginary part through second order using $U_f^C=y_f+g F_f$. In the fixed order just described,
$$
\begin{split}
 (d_2 F)_c&=g Z^3_c+g^2 R^3_c,\\
 Z^3_c&=-\sum_f\sigma_f[A_{cf},F_f]
                -\sum_{f<f'}\sigma_f\sigma_{f'} F_f\times F_{f'} .
\end{split}                                                        \tag{5}
$$
The remainder after division has bounded moments and a joint limit by local Taylor expansion. Products of a bounded number of links have uniformly bounded Taylor remainders after factoring the indicated powers of the scaled fields, because $g B^\epsilon=o(1)$.

For a deterministic finitely supported two-form $\kappa$ with its stencil inside the patch, write $\eta=d^*\kappa,\ \xi=d_2\kappa,\ h=\Delta_2\kappa=d\eta+d_2^*\xi$. Use the infinite-grid kernels for compactly supported forms. Combining (4) and (5) gives
$$
 \boxed{ F(h)=\delta\eta+g Q_h+g^2 R_h,\qquad
  \delta\eta=\sum_e\eta_e L_e^*1,\quad
  Q_h=-\eta\cdot Z^1+\xi\cdot Z^3,\quad R_h=-\eta\cdot R^1+\xi\cdot R^3 .}       \tag{6}
$$
These pairings leave the color index free. In particular $\|R_h\|_{L^p}\le C_p(\|\eta\|_1+\|\xi\|_1)$. The nontrivial summation estimate needed for the quadratic term is proved in [the next note](WILSON_COMPOSITE_CURVATURE_BOUNDS.md).

