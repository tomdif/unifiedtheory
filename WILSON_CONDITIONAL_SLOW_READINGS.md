# Smooth readings of the lowest relative Wilson modes

28 December 2026 (New York) · Proof for review · [Coordinate differential](WILSON_RELATIVE_GAUGE_RESPONSE.md) · [Generator estimate](WILSON_MODE_GENERATOR_RESIDUAL.md)

## 1. Definition

Use the same cube, parameters and exterior set as [the conditional projection law](WILSON_LOG_PROJECTION_LAW.md). Choose any fixed number $k$ of orthonormal modes $a_i\in\mathcal H$ of the relative Laplacian with eigenvalues $\lambda_i$ such that $m^2\lambda_i\le K$ for fixed $K$. They can be chosen measurably based on the exterior. For example take the [trigonometric modes](WILSON_CONDITIONAL_MAXWELL_MODES.md) at a fixed list of frequencies. Set
$$
        r_i=m^2\lambda_i,\qquad
        \mathfrak L=\frac{m^2}{b} L_F,\qquad
                \Gamma(f,g)=\frac{m^2}{b}
                                     \langle\nabla_F f,\nabla_F g\rangle .
$$
Here $L_F$ is the positive configuration diffusion generator of [the conditional heat argument](WILSON_CONDITIONAL_WILSON_MIXING.md). The $r_i$ are bounded below by $m^2\lambda_m$ with $\lambda_m=12\sin^2(\pi/(2(m+1)))$, hence also uniformly away from zero. The subscript $m$ in this last notation refers to the side length.

For the true conditional expectation $\mathbb E_F$ use the zero-extended $X$ of the projection law. Define on the relative section
$$
      f_i=\chi(X)\sqrt{\lambda_i}\,
                      \langle a_i,X-\mathbb E_F X\rangle .
$$
Use a smooth product of cutoffs in the segment inequalities as in [the posterior proof §2](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section), equal to one at $[X]_\beta\le3M/4$, supported at $[X]_\beta\le 7M/8$, with values in $[0,1]$. Extend the reading by interior gauge invariance and then by zero outside the section and on exceptional exteriors. It is smooth in the free variables, since the parameterization is injective and smooth with nonsingular Jacobian in the enlarged region and the supported parameter set times the compact gauge group lies inside the chart. The suprema of $|f_i|$ and of their free gradient norms are at most a fixed power of $B$ by [the differential bound (1)](WILSON_RELATIVE_GAUGE_RESPONSE.md#1-restoring-the-section), the finite number of segment constraints of polynomial size and the polynomial bound on the scaled logs.

## 2. Variances, distributions and gradients

Write $f=(f_i)_{i=1}^k$ and $\delta=B^{-1/1000}$. Uniformly at every permitted good exterior,
$$
 \begin{aligned}
  \|\mathbb E_F f\|&=O(B^{-\infty}),\qquad
          \|\operatorname{Cov}_F f-1\|_{\rm op}\le C_K\delta ,\\
  \|\mathcal L_F(f)-\gamma_k\|_{\rm TV}&\le C_K\sqrt{k}\,\delta,\\
  \|\Gamma(f_i,f_j)-r_i{\bf1}_{i=j}\|_{L^p_F}&\le C_{K,p}B^{-1/125}
                                      \quad (1\le p<\infty).          \tag{1}
 \end{aligned}
$$
All statements are for the actual conditional law. The probability of failure of the section or $[X]_\beta>3M/4$ is $O(B^{-\infty})$ there. Indeed use [the restriction estimate (1)](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law) and then [the uniform posterior tail (2)](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section) on its observation set. This proves the first two lines from the conditional projection law, since the change on this event costs at most a polynomial in moments and its probability in TV up to a factor two.

In the frame at the representative, off that event, the actual gradient direction is
$$
                   \nabla_F f_i=B\sqrt{\lambda_i}(a_i+e_i),\qquad
                                   \|e_i\|\le C_K B^{-1/125}
$$
by [the low direction comparison (2)](WILSON_RELATIVE_GAUGE_RESPONSE.md#2-low-direction-estimate). These frame identifications use isometries. The polynomial sup bound controls any fixed moment off the useful set. This proves the last line, also showing that the expected squared gradient divided by $b\lambda_i$ tends to one. The readings at a fixed exterior are gauge invariant at the interior vertices. All assertions integrated over actual exteriors follow from the same bounds with zero on their exceptional set.

