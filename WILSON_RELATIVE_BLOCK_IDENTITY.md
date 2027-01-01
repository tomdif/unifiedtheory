# Splitting a Wilson heat generator into conditional residuals

28 December 2026 (New York) · Proof for review · [Relative operators](WILSON_RELATIVE_COULOMB_OPERATORS.md) · [Block comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md)

## 1. A finite identity

Use the four-dimensional $SU(2)$ cube with $F$ all links touching a site of $I$ and the other links held fixed. Work in the product of unit three-spheres on $F$, with density proportional to $e^{-b S}$ for $S=\sum_p(1-\operatorname{Re}P_p)$. Forms, gradients and configuration Hessians in this section refer to the free variables. Write $d$ for exterior differentiation, $\delta_\mu$ for its weighted adjoint and $H=\delta_\mu d$ on functions. The squared norm of a two-form sums over unordered pairs of distinct frame coordinates. Use $L^2$ norms including the probability, either at fixed exterior or averaged. Write $|\,\cdot\,|$ for pointwise norms.

Take any finite cover of $F$ by link sets $U_j\subset F$, $1\le j\le J$. Choose deterministic numbers $p_{j,e}\ge0$ supported on $e\in U_j$ with $\sum_{j=1}^J p_{j,e}=1$. Complete the list separately at each link by
$$
             p_{0,e}=\sqrt{1-\sum_{j=1}^J p_{j,e}^2},
              \qquad c_e=(p_{j,e})_{0\le j\le J},\quad |c_e|=1 .
$$
For a smooth real function $u$ invariant under gauge transformations at $I$, define
$$
  \alpha=du,\quad (w_j)_e=p_{j,e}\alpha_e,\quad h_j=\delta_\mu w_j,\quad
      T=\operatorname{Hess} S + D_I D_I^* .
$$
Here $D_I$ is the infinitesimal gauge action on free links, with the counting metric at the sites of $I$. In left velocity coordinates $(D_I\theta)_{xy}=\theta_x-\operatorname{Ad}_{U_{xy}}\theta_y$, with zero boundary values. Its adjoint is pointwise. Use the metric to identify vectors with covectors.

For $P_U=\mathbb E[\,\cdot\,\mid U^c]$ the conditional expectation given all links off $U$,
$$
        \sum_{j=1}^J h_j=Hu,\qquad P_{U_j} h_j=0 .
$$
These follow by linearity and by integration by parts against functions off $U_j$. For the latter one can integrate directly in the factors of $U_j$, since the other components of $w_j$ vanish identically. We have
$$
 \begin{aligned}
 &\sum_{j=0}^J
       \left(\|h_j\|_2^2+\|d w_j\|_2^2+b\|D_I^*w_j\|_2^2\right)\\
 &\qquad=\|Hu\|_2^2
        -\frac b2\,\mathbb E\sum_{e,f\in F}|c_e-c_f|^2
                              \langle \alpha_e,T_{ef}\alpha_f\rangle .      \tag{1}
 \end{aligned}
$$
In particular keeping only $\sum_{j=1}^J\|h_j\|_2^2$ on the left gives an upper estimate on this cost.

For proof use
$$
     \|\delta_\mu w\|_2^2+\|dw\|_2^2
       =\|\nabla w\|_2^2+2\|w\|_2^2+
                  b\,\mathbb E\operatorname{Hess} S(w,w).
$$
Indeed the two mixed derivative terms in the unweighted operator $d\delta+\delta d$ on a covector leave the Ricci contraction $2w$ upon interchanging covariant derivatives, and the pure term is the connection Laplacian. Adding $b\,\iota_{\nabla S}$ to $\delta$ adds $b(\nabla_{\nabla S}w+(\operatorname{Hess} S)w)$ by the product rule. The resulting drift Laplacian pairs to $\|\nabla w\|_2^2$ by weighted integration by parts. Add the divergence square $b\|D_I^*w\|_2^2$. For $w=\alpha$ both $d\alpha$ and $D_I^*\alpha$ vanish. The factor projections in the product metric are parallel, so the norm and derivative costs sum exactly for $w_j$. In the remaining form use $\sum_j p_{j,e}p_{j,f}=1-|c_e-c_f|^2/2$. This proves (1), including near the free ends.

## 2. The cost at weak coupling

Take the homogeneous law, $B=\sqrt b$, $B\le m\le B^{1+1/2000}$ sites per side, periods greater than $400m$. Suppose $u$ can depend on all exterior links, and $|\nabla_F u|$ is bounded by a fixed power of $B$. Assume for some $d_*>0$ that
$$
      |c_e-c_f|\le \frac{\pi}{\sqrt{2}\,d_*}
$$
for links of the same orientation at neighboring base sites, and $|c_e-c_f|\le C/d_*$ whenever the two links meet the same plaquette or vertex. Then
$$
  \boxed{\displaystyle
       \sum_{j=1}^J\|h_j\|_2^2
       \le\|Hu\|_2^2+\frac b{d_*^2}
                  (2\pi^2+O(B^{-9/10}))\|\nabla_F u\|_2^2
                         +O(B^{-\infty}).}                            \tag{2}
$$
Use the true average over exterior as well. Here $O(B^{-\infty})$ means a bound by $C_a B^{-a}$ for each fixed $a>0$.

On the event of [the straight path bound](WILSON_UNIFORM_PATH_GAUGE.md#1-a-polynomial-range-of-lengths), choose an isometric gauge putting every link of the cube and its boundary within $C B^{-1+10^{-9}}$ of identity. This is used just to compare $T$ at a sample, without differentiating that gauge. The action Hessian and the gauge correction are covariant with the exterior transformed as well. The entries are smooth local blocks with uniformly bounded derivatives, and every row has a bounded number of nonzero blocks supported on the pairs in the assumptions. At identity, $T=d_1^*d_1+d_0d_0^*$ by the ordinary quadratic expansion of the plaquette. By [the relative link identity](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions), off the diagonal it is $-1$ times the color identity between like components at neighboring base sites and zero otherwise. There are at most eight such neighbors. In (1) use $2|\alpha_e||\alpha_f|\le|\alpha_e|^2+|\alpha_f|^2$. The coefficient at identity is bounded by $8\pi^2/4=2\pi^2$. The entry errors cost $O(B^{-9/10})$ in this coefficient. On the exceptional set of probability $O(B^{-\infty})$ use the uniform entry bounds and $|c_e-c_f|\le2$, with the polynomial gradient bound. This proves (2).

Identity (1) also works without a small-field event. The uniform sparse-matrix bound then gives an absolute constant in place of $2\pi^2+O(B^{-9/10})$, without any exceptional error or pointwise gradient assumption.

