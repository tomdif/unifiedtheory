# Pairing distinct Wilson forces to rotate a color vector

28 December 2026 · Analytic argument for review · [One-link formula](WILSON_ROTATION_CURRENTS.md) · [Green estimates](WILSON_GREEN_KERNEL_BOUNDS.md) · [Finite checks](scripts/wilson_rotation_current_checks.py)

## 1. An exact family of subtractions

Use the actual periodic $SU(2)$ Wilson law proportional to $e^{-\beta S}$, $S=\sum_p(1-\operatorname{Re}U_p)$. Center at the tail of the selected link $i$. Use the weighted derivative cost $G_f=\sum_k w_k\|D_k f\|^2$ from [the rotation test](WILSON_ROTATION_CURRENTS.md#3-a-sufficient-estimate-permitting-all-pairs-of-links). In this note $G$ without a subscript is a scalar Green kernel on a ball of tails of radius at most $R$ as in [the kernel bounds](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks). Write $g_{kl}=G_{x(k),x(l)}$ for tails in this ball, zero otherwise. There are four links per tail. No logarithmic relation between $R$ and $\beta$ is required for the identity.

At each unordered distinct pair $k,l$, choose orthonormal-frame conventions or, more generally, lists of three divergence-free smooth tangent fields $T_{k,a},T_{l,b}$ on the two unit spheres, with maps $T_k,T_l$ from $\mathbb R^3$ of operator norm at most one. Given the exterior of the pair, each list uses **only its own link**. The lists may be different for each pair. Choose any exterior-measurable real three-by-three matrices
$$
                 M_{lk}=-M_{kl}^{\top},\qquad
                       \|M_{lk}\|_{\rm op}\le H g_{kl}.              \tag{1}
$$
All exterior dependences are allowed to be merely measurable. Write $J_{k,a}=T_{k,a} S$ for the force components in the chosen fields, with dependence on the other index understood. Define a new velocity by summing over these pairs,
$$
                    Z_l^{\rm pair}=\sum_{k\ne l} T_l M_{lk}J_k.      \tag{2}
$$
Concretely one can take the left multiplication fields $aU_k$, giving $J_k=\operatorname{Im}(U_k\overline{\Sigma_k})$ for the staple sum $\Sigma_k$. There is no independence hypothesis on the two links. In particular cofacial pairs are included.

For any smooth one-form $\alpha$ on the product, conditioning only on the pair exterior gives the exact formula
$$
  \int \alpha(Z^{\rm pair})\,d\mu
      =\frac1\beta\int\sum_{k<l}\sum_{a,b}
                (M_{lk})_{ba}\,d\alpha(T_{k,a},T_{l,b})\,d\mu .     \tag{3}
$$
Indeed integrate $T_{k,a}\alpha(T_{l,b})-T_{l,b}\alpha(T_{k,a})$ against the conditional law. The two fields commute and each is divergence-free for conditional product Haar. The two derivatives of the weight produce the two terms of (2) with their relative minus sign. The absence of derivatives in the exterior is important. A common random frame computed from all the links cannot simply be inserted in (3).

## 2. Diagonal terms without a pole denominator

Independently on each single link, in any left and right frames fixed by its exterior, write $q=(t,x)$ for its unit quaternion. Allow an exterior vector $a_l$ with $|a_l|\le H g_{ll}$ and define
$$
           \iota_{Z_l^{\rm diag}} v=2\,d x_{a_l}\wedge d_l S .      \tag{4}
$$
Here $v$ is the spherical volume form, $x_a=a\cdot x$. Then
$$
       \int\alpha(Z_l^{\rm diag})\,d\mu
             =\frac2\beta\int\frac{d_l\alpha\wedge d x_{a_l}}v\,d\mu. \tag{5}
$$
This is Stokes applied to $e^{-\beta S}\alpha\wedge d x_{a_l}$ conditionally. In the pole coordinates $q=U_l m_l^{-1}$ one gets $Z_l^{\rm diag}=|\Sigma_l|R_{a_l}(q)$ since $d_l S=-|\Sigma_l|dt$. Thus it works at weak staples as well. The coefficient in (4) does not divide by the tilt. In any fixed frames, writing the staple sum as $(s_0,s)$ in the same frames, the spatial part of (4) is
$$
                       2a_l\times(s_0 x-t s).                        \tag{6}
$$
Indeed the ambient gradients of $x_{a_l},S$ are $(0,a_l),-(s_0,s)$. Evaluate their two-form on oriented tangent pairs, or take the ambient determinant with $q$. The real part of the velocity is $-2x\cdot(a_l\times(-s))=2x\cdot(a_l\times s)$ by tangency and continuity. At identity the spatial part is exactly $[a_l,-s]$.

Set $Z=Z^{\rm pair}+Z^{\rm diag}$. The tensor on the right of (3),(5) has weighted operator norm at most $C H/\beta$, uniformly in all the choices in (1)–(5). Each off-diagonal block has norm at most $H g_{kl}/\beta$ and each diagonal at most $2H g_{ll}/\beta$. Apply [the positive kernel estimate](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks) to block norms. In particular for every fixed unit root color $e$,
$$
      \boxed{\displaystyle
         \left|\mathbb E\langle[e,f],D f[Z]\rangle\right|
                                    \le C H G_f/\beta .}            \tag{7}
$$
The estimate is global on the torus, including on rough configurations. It extends to the first Sobolev space by smooth approximation on each compact product, since each velocity is bounded at fixed mesh. Neither a derivative bound on the frames in exterior links nor a lower bound on any staple is needed.

## 3. A concrete residual test

For each root and each of its three basis colors $e$ define
$$
      d_i(e,Z)^2=\inf_{b_0=e}
           \sum_{l=(y,z)} \frac{|b_y U_l-U_l b_z-Z_l|^2}{w_l} .     \tag{8}
$$
The $b$ here may use the entire configuration. They occur only in the pointwise gauge identity, after (7). The infimum is measurable by taking a countable dense set and can be realized by finite-dimensional least squares. For an equivariant $f$ one has almost everywhere
$$
 \big|\,|[e,f]|^2-\langle[e,f],D f[Z]\rangle\,\big|
              \le 2|f|\, d_i(e,Z)
                                \big(\sum_l w_l |D_l f|^2\big)^{1/2}.
$$
This follows first for fixed $b$ with the corresponding norm and then by infimizing, using the finitely many vertex generator identities on a common full-measure set. In particular let $C=\sum_i\|c_i\|^2$ and $f_i=72\beta(L_{\rm conf}+72\beta)^{-1}c_i$ use the configuration diffusion of the [weighted comparison](WILSON_WEIGHTED_COLOR_CHARGE.md#2-a-weighted-smoothing-inequality-at-arbitrary-coupling). For each axis it suffices to find the above coefficients with $H=O(1)$ and
$$
             \sum_i\mathbb E\, |f_i|^2 d_i(e,Z)^2=O(C/\beta) .      \tag{9}
$$
Indeed the summed costs satisfy $\sum_i G_{f_i}\le72\beta C\mathcal A$, so the left side of the integrated gauge identity summed over axes and roots would be $8(1-o(1))C$ and its right side at most $O(C\mathcal A+C\sqrt{\mathcal A})$ on the proposed critical sequence. In fact a necessary condition on **any** such sequence, for **every** choice of the corrections with bounded $H$, is
$$
  \boxed{\displaystyle
    \liminf\frac{\beta\mathcal A}{C}
         \sum_{e,i}\mathbb E\,|f_i|^2 d_i(e,Z)^2 \ \ge\ \frac{2}{27}.} \tag{10}
$$
For the constant, after using (7) the remaining upper bound is
$2\sqrt{3\cdot72\beta C\mathcal A}\,(\sum_{e,i}\mathbb E |f_i|^2 d_i^2)^{1/2}$. Squaring and using $64/864=2/27$ gives (10). The inequality also applies to averages of the allowed corrections by linearity of (7). Thus conditional on the critical reduction, it is enough to exhibit **one** successful choice in a large class of pairwise corrections. The test (9) remains open for the periodic Wilson measure.

## 4. Contact with the linear theory

For illustration choose fixed identity frames everywhere, $T_{k,a}=aU_k$, and put
$$
 M_{lk}=\mathbf1_{\mathrm{axis}(k)=\mathrm{axis}(l)}
        \tfrac12(\phi_l+\phi_k)\, g_{kl}\operatorname{ad}_e,\qquad
 a_l=\phi_l g_{ll} e,\qquad 0\le\phi_l\le1 .
$$
Use the fixed identity frames also in (4). At the identity input the force is zero. The spatial differential of (2),(4) on imaginary displacements $u$ is exactly
$$
   \operatorname{ad}_e\,\frac{\Phi G+G\Phi}{2}\,d^*d\,u ,           \tag{11}
$$
where $\Phi=\operatorname{diag}(\phi)$ and $G$ acts separately on each orientation, restricted to the chosen tails and extended by zero. Indeed the derivative of the force is the linearized plaquette Hessian $d^*d$, and (6) gives its same-link contribution since $s_0=6$ at identity. This derivative is at a fixed finite mesh. It gives no uniform error bound on typical configurations. Even at first order one must distinguish $d^*d$ from the scalar Laplacian $d^*d+DD^*$. Equality on transverse fields in the interior does not justify replacing the law by independent scalar Gaussians.

The [comparison calculation](WILSON_COLLECTIVE_ROTATION.md) isolates the part of the estimate that works for a scalar precision. In (8) one may already optimize over gauge gradients vanishing at the root. [Gauge averaging](WILSON_ROOTED_FORCE_PAIRS.md) eliminates the fixed-frame example of this section in the full law, but preserves a covariant modification with the same differential. A valid nonlinear estimate still has to handle transport, the longitudinal component, boundary terms and accumulation of errors on the full range of radii. An estimate of each force separately would discard the cancellations in (11).
