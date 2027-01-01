# All finite conditional rates visible to bounded Wilson readings

28 December 2026 (New York) · Proof for review · [Exterior coefficients](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md) · [First rate](WILSON_SHARP_CONDITIONAL_RATE.md)

## 1. Statement

Use the four-dimensional $SU(2)$ Wilson law with $B=\sqrt b\le m\le B^{1+1/2000}$, all periods greater than $400m$, $I$ a cube of $m^4$ sites and $F$ the links touching it. Write $P_F$ for expectation given all exterior links, and
$$
       \mathfrak L_B=\frac{m^2}{b}
           (-\Delta_{\mathrm{conf},F}+b\nabla_F S\cdot\nabla_F)
$$
for the scaled positive configuration generator at fixed exterior, with $S$ the sum of face prices. Use the full $L^2$ norm including the exterior. Define the discrete set
$$
        \mathcal R=\pi^2\{0,3,4,6,7,8,9,\ldots\}.
$$
For real $|u|\le1$ invariant at the vertices of $I$, with arbitrary exterior dependence, one has
$$
    \boxed{\displaystyle
       \sup_u\|\mathbf 1_H(\mathfrak L_B)u\|_2=o(1)
             \quad\text{for every compact }H\subset[0,\infty)
                                      \text{ disjoint from }\mathcal R.} \tag{1}
$$
Every point of $\mathcal R$ carries nonvanishing limiting weight for some such bounded readings in every fixed neighborhood. The positive rates below start at $3\pi^2$ and skip $5\pi^2$ even after products of modes are included. The normalization is that of the **conditional diffusion**. These numbers are not physical particle masses.

Here is the more precise statement. Use the [fixed trigonometric mode system](WILSON_CONDITIONAL_MAXWELL_MODES.md) and smooth normalized readings $f_a$. For a finitely supported nonnegative multi-index $\alpha$ let
$$
    H_\alpha(x)=\prod_a\frac{\operatorname{He}_{\alpha_a}(x_a)}
                                    {\sqrt{\alpha_a!}},\qquad
       H_{\alpha,B}=H_\alpha(f),\qquad
              r_\alpha=\pi^2\sum_a |q_a|^2\alpha_a ,
$$
where $\exp(tx-t^2/2)=\sum_j\operatorname{He}_j(x)t^j/j!$. For any bounded interval $J$ in $[0,\infty)$ whose relative boundary misses $\mathcal R$,
$$
 \boxed{\displaystyle
   \sup_u\left\|\mathbf 1_J(\mathfrak L_B)u
           -\sum_{r_\alpha\in J}
              H_{\alpha,B}\,P_F(H_{\alpha,B} u)\right\|_2=o(1).}       \tag{2}
$$
The sum is finite since every nonzero occupation costs at least $3\pi^2$ and only finitely many modes lie below each fixed bound. Indicators in this note are spectral projections. Including zero in a neighborhood of zero is permitted, with the constant Hermite term $P_Fu$.

## 2. Limits of spectral measures

Take any sequence of permitted readings, first subtracting $P_Fu$ so the sup bound is at most two. Use the coefficient subsequence $v,Q$ of [the coefficient lemma](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#1-taking-a-subsequence-of-the-coefficients). The independent Gaussian heat $S_t^0$ has orthonormal basis $H_\alpha$ of eigenfunctions with multipliers $\exp(-t r_\alpha)$. Indeed apply the Gaussian transition formula to the generating function at each coordinate. Orthogonality and normalization follow by integrating two generating functions and expanding their expectation $e^{st}$. Completeness follows, for example, by expanding the finite-coordinate imaginary exponentials in $L^2$ using the generating functions and then their density. In the single-coordinate expansion the sum of squared coefficients of $e^{itx}$ is $e^{-t^2}\sum_{j\ge0}t^{2j}/j!=1$, so this argument gives norm convergence.

All the $|q_a|^2$ are integers. A zero direction forces three positive transverse frequencies, giving minimum three. The next all-positive minimum is four. Five is impossible since increasing any of the unit frequencies costs at least three. Both three and four occur, and every integer at least six is a nonnegative integer combination of three and four by the base cases six, seven and eight. Thus $\mathcal R$ is exactly the set of $r_\alpha$.

At positive $t$ the [heat trace limit (4)](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#3-the-heat-pairing-sees-only-the-coefficient-trace) gives all the Laplace transforms. Consequently on the compactified half-line $[0,\infty]$ the spectral measures of the centered readings converge along this subsequence to
$$
     \sum_\alpha \langle H_\alpha,Q H_\alpha\rangle
                       \delta_{r_\alpha}
                 +(v-\operatorname{Tr} Q)\delta_\infty .             \tag{3}
$$
In detail use the homeomorphism $r\mapsto e^{-r}$ to $[0,1]$. The constant moment is $v$, and all positive integer moments converge by the trace formula. Polynomial approximation gives weak convergence. The term at infinity allows varying readings whose weight leaves every bounded energy range. The coefficient at zero is zero because $Q1=0$. This proves (1) by the closed-set upper bound and the subsequence argument. Restoring the conditional mean changes only the spectral atom at zero.

## 3. Returning the projections

For fixed $\alpha$, conditional moments of $H_{\alpha,B}$ of every fixed order are uniformly bounded on the good exteriors by [the mode moments](WILSON_CONDITIONAL_PATH_BOUNDS.md#3-moments-of-mode-readings). On other exteriors the smooth readings defining it are zero, so it is just the constant $H_\alpha(0)$. Conditional inner products of any fixed list of the $H_{\alpha,B}$ tend to identity uniformly on the good exteriors by the finite-dimensional normal limit with these moment bounds. They are strongly convergent realizations of $H_\alpha$ in the [mode sense](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space). Indeed approximate the Gaussian polynomials by the bounded basis span of the coefficient lemma and use convergence of the mixed moments at each fixed approximation.

Still using centered $u_B$, put $d_{\alpha,B}=P_F(H_{\alpha,B}u_B)$, uniformly bounded for each fixed $\alpha$. Then
$$
             \mathbb E d_{\alpha,B}^2\longrightarrow
                                   \langle H_\alpha,Q H_\alpha\rangle .
$$
For bounded basis approximations this is exactly the definition of $Q$. The error in $L^2$ of the coefficients is at most twice the $L^2$ approximation error of the polynomials by conditional Jensen and the sup bound on $u_B$.

Also $S_1^B H_{\alpha,B}$ converges strongly to $e^{-r_\alpha}H_\alpha$ by the heat convergence on the bounded basis functions in [the coefficient proof §3](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#3-the-heat-pairing-sees-only-the-coefficient-trace) and $L^2$ contraction. Hence for each $r_\alpha\in J$,
$$
            \|(1-\mathbf1_J(\mathfrak L_B))H_{\alpha,B}\|_2\to0
$$
by the positive separation of $e^{-r_\alpha}$ from the image of $J^c$. Multiplication by the bounded $d_{\alpha,B}$ commutes with the projection. Write $h_B$ for the sum in (2). Then
$$
 \begin{aligned}
       \|h_B\|_2^2&=\sum_{r_\alpha\in J}\mathbb E d_{\alpha,B}^2+o(1),\\
       \langle u_B,\mathbf1_J(\mathfrak L_B) h_B\rangle
                     &=\sum_{r_\alpha\in J}\mathbb E d_{\alpha,B}^2+o(1).
 \end{aligned}
$$
The first follows from the conditional Gram estimate and the second from the projection estimate and coefficient definition. By (3) the squared norm of the exact projection of $u_B$ has the same limit. Expand the squared difference to prove (2) for centered readings. For exterior functions the spectral contribution is exactly at zero. Their positive-order coefficients tend to zero in $L^2$ by the conditional Gram assertion with the constant, and the coefficients are bounded. Thus restoring the exterior means preserves the conclusion. Extraction from any putative failing sequence proves the uniform statement.

## 4. Visibility

For a chosen $\alpha$ take $u=\operatorname{sgn}(H_{\alpha,B})$. Its coefficient at $\alpha$ has mean tending to $\mathbb E|H_\alpha|>0$ by the same moment convergence. Pairing it with the projected eigenfunction approximation, or using (2) and the conditional Gram estimate, gives a lower limit of at least $(\mathbb E|H_\alpha|)^2$ for the squared projected norm in every neighborhood of $r_\alpha$. These statements are about bounded-reading weight. They allow exceptional spectrum of negligible weight and high rates tending to infinity.

