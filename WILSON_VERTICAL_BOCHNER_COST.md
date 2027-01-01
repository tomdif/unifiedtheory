# The two derivatives forced by the vertex gauge symmetry

27 December 2026 (New York) · Proof for review · [Integrated form](WILSON_INTEGRATED_BOCHNER.md) · [Additional transverse tests](WILSON_LOCAL_DERIVATIVE_TESTS.md)

## 1. Exact Ward identities

Use [the integrated conventions and bounds](WILSON_INTEGRATED_BOCHNER.md). At one sample write $N=\nabla^{\rm conf} f$ for the matrix on all link variations, $D$ for the gauge gradient $D\theta=(D_i\theta)_i$, and
$$
                (B_f\theta)_i(x)=(\theta(x)+T_i\theta(x))\times f_i(x).
$$
The map $B_f$ here is from the vertex list to the link list. It is different from the gauge divergence $B_U=D^*$. Then
$$
                  \boxed{N D=B_f,\qquad N^*D=B_f .}                 \tag{1}
$$
For the first equation differentiate equivariance with velocity $D\theta$. The ordinary derivative is $2\theta(x)\times f_i(x)$ and the connection correction subtracts $(\theta(x)-T_i\theta(x))\times f_i(x)$. For the second equation keep $\theta$ fixed and differentiate $\langle f,D\theta\rangle=0$ in any direction $a$. The ordinary derivative of $D_i\theta$ is $-2a_i\times T_i\theta$ and the connection subtracts $a_i\times D_i\theta$, giving $-a_i\times(\theta+T_i\theta)$. Metric compatibility and the scalar triple product prove the transpose equation. In particular $D^*B_f$ is symmetric. No symmetry of the full $N$ is needed.

## 2. A bounded-range dual test

Let
$$
  L_k(t)=\tfrac1{16}\sum_{j=0}^{k-1}(1-t/16)^j,\qquad
  A=L_k(D^*D),\quad Q=D A D^*,\quad
     W=B_f A D^*,\qquad M_k=W+W^*-QW .
$$
Both $Q$ and $QW$ are symmetric, the latter by $D^*B_f=B_f^*D$. All matrices have finite range for fixed $k$. Exactly,
$$
 \boxed{\displaystyle
       \langle N,M_k\rangle_{\rm HS}
            =2m^{-4}\operatorname{Tr}(B_f^*B_f A)
                                     -\langle W^*,W\rangle_{\rm HS}.} \tag{2}
$$
Use (1) for the two pairings with $W,W^*$ and $Q N=D A B_f^*=W^*$ for the last. The common weights on the trace and matrix pairings are as in the integrated conventions.

For fixed $k$, all entries of $M_k$ are linear combinations of finitely many local values of $f$ with uniformly bounded coefficients depending on the local links. In particular $\|M_k\|_{\rm HS}\le C_k\|f\|$. To evaluate (2) and $\|M_k\|_{\rm HS}^2$ **in expectation** one may set links to identity in the regular gauge and replace all shifted $f$ values in a row or column by one common value, with error $o(1)$. On the regular event use $\max|1-u_e|\to0$ in probability, Cauchy, [the norm condition (3) and estimate (4)](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration) and bounded path lengths. Off that event both sides of (2) after the exact reduction, and squared norms, are bounded by $C_k\|f\|^2$ and have negligible expected contribution. The same replacements apply to mixed products with any other such fixed local matrix, evaluated in common frames. The finite stencil lies inside the surrounding cube wherever a term of the zero-extended $f$ can contribute.

## 3. Constant-field Fourier value

For a constant list $v$ let $B(p)$ be the multiplier $\theta\mapsto((1+e^{ip_i})\theta\times v_i)_i$. Write $g_i=e^{ip_i}-1$, $w=\sum_i |g_i|^2$, $\delta=-g$ and $Q_0=\delta\delta^*/w$ on edge direction labels. All formulas act identically on colors unless indicated. As $k\to\infty$ the symbols of $Q,W,M_k$ on this list tend almost everywhere to
$$
      Q_0,\quad W_0=B\delta^*/w,\quad
                          M_0=W_0+W_0^*-Q_0 W_0 .
$$
There is domination by $C|v|^2/w$ for squared matrix norms of $W,M_k$ and for the integrands on the right of (2), since $0\le wL_k(w)\le1$. This is integrable. Hence both operations on the frozen coefficients, first limiting in sample size and then in $k$, are justified, with convergence of the finitely many quadratic coefficients uniformly on the unit sphere of $v$. The Fourier integral here is just the sum over translated offsets of a finite stencil prior to the $k$ limit, by Parseval.

Now $W_0 Q_0=W_0$ and $Q_0 W_0$ is self-adjoint. In the decomposition of the link space into $Q_0$ and its complement, $M_0$ has both off-diagonal blocks supplied by $W_0$ and $W_0^*$, the common diagonal block once, and zero on the complementary diagonal. Thus the squared norm and the pairing in (2) have the same limiting integrand
$$
                  2|W_0|_{\rm HS}^2-|Q_0 W_0|_{\rm HS}^2 .
$$
For one unit component $v_i$ the two separate integrated squares are
$$
     2\int\frac{4-t_i}w=8G_4-\tfrac12,\qquad
     2\int\frac{(4-t_i)t_i}{w^2}=4G_4-\tfrac12,\qquad t_i=|g_i|^2 .
$$
Use [the four-dimensional identity §5](WILSON_SPIN_COEFFICIENTS.md#5-four-dimensional-evaluation-and-signs). The second square has zero integrated mixed terms since $\bar g_i(1+e^{ip_i})$ is odd in $p_i$. The first square already separates by rows. The factor two in each square comes from the Hilbert–Schmidt norm of the color cross operation on a unit vector. We obtain, using the normalization $\mathbb E\|f\|^2=1$,
$$
 \boxed{\begin{aligned}
  \lim_{k\to\infty}\limsup_{b\to\infty}
       |\mathbb E\langle N,M_k\rangle_{\rm HS}-(12G_4-\tfrac12)|&=0,\\
  \lim_{k\to\infty}\limsup_{b\to\infty}
          |\mathbb E\|M_k\|_{\rm HS}^2-(12G_4-\tfrac12)|&=0 .
 \end{aligned}}                                                       \tag{3}
$$
For every bounded-range matrix whose frozen constant-list multiplier annihilates gradients on **both** sides, the limiting mixed pairing with $M_k$ vanishes. Indeed each term of $M_k$ in the frozen calculation has a right or left factor projecting on the gradient range.

The forced cost from (3) by itself leaves the constant
$$
            \mu_\infty+2+(12G_4-\tfrac12)=3-24G_4<0 .
$$
It is necessary to keep track of how the short-wavelength part of $f$ changes with the sampled links.
