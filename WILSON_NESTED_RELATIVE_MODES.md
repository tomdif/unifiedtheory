# Relative modes in a subcube with a different exterior

28 December 2026 (New York) · Proof for review · [Outer readings](WILSON_CONDITIONAL_SLOW_READINGS.md) · [Scalar application](WILSON_BARE_BLOCK_RESOLVENT.md)

## 1. Aligning an interior box

In the homogeneous four-dimensional $SU(2)$ Wilson law take $B=\sqrt b$, $B\le w\le m\le B^{1+1/2000}$ and all periods greater than $400m$. Let $I=\{1,\ldots,m\}^4$ and $I'=s+\{1,\ldots,w\}^4\subset I$. Denote the free links touching these sets by $F$ and $F'$. Use $P_U$ for conditional expectation given all links off $U$ and $D_U=1-P_U$. Write $l=m+1$, $l'=w+1$. Assume
$$
              l'/l\to\rho>0,\qquad s/l\to t,\qquad
                        Q=t+(0,\rho)^4\subset (0,1)^4 .
$$
The boundaries of the limiting cubes may meet. No common corner is needed.

Write $g_o,g_i$ for the two gauge transformations that realize the relative representatives from the original sample, outer and inner. There is an $SU(2)$ rotation $R$ chosen using only the exterior of $F'$ such that, except on a set of probability $O(B^{-\infty})$,
$$
   \max_{x\in s+\{0,\ldots,l'\}^4}
              |g_i(x)g_o(x)^{-1}-R|\le C B^{-1}M l^{5/8}=o(1),
                         \qquad M=B^{1/5000}.                         \tag{1}
$$
Both representatives and cutoffs are good on this event. Use the same product bound as in [the common corner argument](WILSON_BARE_OVERLAP_TEST.md#2-inner-frames-and-the-missing-layer), with straight log sums at most $C B^{-1}M r^{5/8}$ on every length $r$. Take the upper corners $z_o=(l,\ldots,l)$ and $z_i=s+(l',\ldots,l')$. Let $W$ be the product of original links along a coordinate path from $z_o$ to $z_i$ with nonincreasing coordinates, taking inverses when needed. No vertex on the path belongs to $I'$. Thus
$$
                      R=g_i(z_i) W^{-1}g_o(z_o)^{-1}
$$
is known from the exterior of $F'$ by the [exterior frame choices](WILSON_COMPATIBLE_WILSON_FRAMES.md#1-an-exterior-only-choice). The outer representative path product $g_o(z_o)Wg_o(z_i)^{-1}$ is within $C B^{-1}M l^{5/8}$ of one. Now compare products from $z_i$ to $x$ in both frames to prove (1). Take arbitrary fallback rotations where the boundary choices fail.

## 2. A map between lists of modes

Use [the normalized trigonometric modes](WILSON_CONDITIONAL_MAXWELL_MODES.md). Let $(\Phi_a)$ denote their orthonormal continuum direction and color lists on the unit cube with the transverse constraint, and let $r_a=\pi^2|q_a|^2$. Write $\Phi_u^Q(x)=\rho^{-2}\Phi_u((x-t)/\rho)$ for the corresponding lists on $Q$. Use real coefficients and fix a finitely supported list $v=(v_a)$. On the lattice let
$$
             f_v=\sum_a v_a f_a,\qquad
              A_v=\sum_a v_a\sqrt{r_a}\Phi_a
$$
where $f_a$ are the [smooth normalized outer readings](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition). The second expression is a continuum one-form. When writing $f'_u$ we mean the normalized inner reading, using its own true conditional centering and cutoff, with all colors of its test transported by $\operatorname{Ad}_R$ from (1).

Define
$$
    b_u(v,Q)=\langle A_v|_Q,\Phi_u^Q\rangle_{L^2(Q)},\qquad
    (T_Q v)_u=\frac{\rho}{\sqrt{r_u}} b_u(v,Q) .
$$
Then
$$
 \boxed{\begin{aligned}
   &\lim_{N\to\infty}\limsup_{B\to\infty}
        \left\|D_{F'} f_v-\sum_{|q_u|\le N}(T_Qv)_u f'_u\right\|_2=0,\\
   &\lim_{B\to\infty}\langle D_{F'} f_v,D_{F'} f_z\rangle
                           =\langle T_Qv,T_Qz\rangle_{\ell^2}
                          \quad(z\text{ also finitely supported}).
 \end{aligned}}                                                       \tag{2}
$$

## 3. Proof by gradients

The field $A_v$ has zero ordinary divergence. Its restriction to $Q$ is orthogonal to gradients of products of Dirichlet sine functions by integration by parts. In the complete product sine-cosine component basis on $Q$ the directions deleted to form the transverse list are exactly these normalized gradients, one per all-positive frequency and color. This follows by differentiating the sine product and using the completeness of the one-dimensional sine and cosine bases. Thus
$$
       \sum_u b_u(v,Q)^2=\|A_v\|_{L^2(Q)}^2 .
$$
In particular no normal trace constraint is imposed on the restriction.

Set $h_N=f_v-\sum_{|q_u|\le N}(T_Qv)_u f'_u$. It is invariant at $I'$ and smooth in $F'$ since $R$ is held fixed there. We claim for fixed $N$ that
$$
         \lim_{B\to\infty}\frac{l^2}{b}\,
                  \mathbb E|\nabla_{F'} h_N|^2
             =\left\|A_v|_Q-\sum_{|q_u|\le N} b_u(v,Q)\Phi_u^Q
                        \right\|_{L^2(Q)}^2.                           \tag{3}
$$
Indeed in the inner representative, with the color rotation $\operatorname{Ad}_R$ removed from the components, the outer gradient multiplied by $l/B$ is within $o(1)$ in counting norm of the restricted sum of the outer discrete unit lists weighted by $v_a l\sqrt{\lambda_{m,a}}$. Here $\lambda_{m,a}$ is the lattice eigenvalue at side $m$. This uses (1) and [the gradient estimate](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients), with $l\sqrt{\lambda_{m,a}}\to\sqrt{r_a}$. Likewise the scaled inner gradients have coefficients $(T_Qv)_u l\sqrt{\lambda_{w,u}}\to b_u(v,Q)$. Off the event the suprema grow at most polynomially for each fixed $N$. Their contribution tends to zero.

For the deterministic lists, $l^2$ times a unit outer entry converges uniformly to the sample of $\Phi_a$ and $l^2$ times a unit inner entry to the corresponding sample rescaled by $\rho^{-2}$. This uses the convergence of the discrete polarization rotations and the half-cell shift in the cosine. One can take the trigonometric formulas just outside the limiting cube to handle any rounding in the endpoints. Squaring the differences leaves the Riemann weight $l^{-4}$, proving (3).

Apply [the conditional variance theorem](WILSON_CONDITIONAL_WILSON_VARIANCE.md) to $h_N$ at side $w$, absorbing its fixed polynomial bound in the additive error. Then $\limsup\|D_{F'}h_N\|_2^2$ is at most $\rho^2/(3\pi^2)$ times the right side of (3). This bound tends to zero as $N\to\infty$. Each $f'_u$ has conditional mean $O(B^{-\infty})$ in $L^2$, and the finite covariance matrices tend to identity, uniformly for the exterior-dependent color rotation. This proves both lines of (2). In particular $T_Q$ is contractive on finitely supported vectors by projection contraction and the convergence of the outer covariance matrices as well. It therefore extends uniquely to $\ell^2$.

The two conditional means in (2) are those of different exterior sigma algebras. No approximation of either mean by a harmonic extension is used.

