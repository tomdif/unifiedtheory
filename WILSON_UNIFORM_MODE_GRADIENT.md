# A per-link gradient bound for relative Wilson modes

28 December 2026 · Proof for review · [Earlier Euclidean-norm bound](WILSON_RELATIVE_GAUGE_RESPONSE.md) · [Budget application](WILSON_BARE_LINK_BUDGET.md)

## 1. Statement

Use [the relative box notation](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions) with $B=\sqrt{\beta_{\rm Wilson}}$, $h=B^{-1}$, $M=B^{1/5000}$, $N=\lfloor B^{1/20}\rfloor$ and $B\le m\le B^{1+1/2000}$. Work in the relative section on its allowed enlarged set, with representative link quaternions $\exp(hX_e)$. Let $a$ be a free-link list with $d_0^*a=0$, zero tangential extension, $\|a\|_\infty\le A$, $\|d_1 a\|_\infty\le K A/m$ at fixed $K$. For $\ell_a=\langle a,X\rangle$, in the initial vertex frames of this representative,
$$
  \boxed{\displaystyle
        \max_e|B^{-1}D_e\ell_a-a_e|\le C_K B^{-1/125} A .}          \tag{1}
$$
This concerns variation of the **restored** logs, with the exterior fixed. For finite sums of fixed trigonometric modes one may take $A=C m^{-2}$. A bound on the total squared error alone would allow a much larger error on individual links.

## 2. The adjoint equation

Write $d=d_0$, $\Delta_0=d^*d$, $T=T(hX)$ for the linearized gauge change of the logs, and $D=T-d$ in this proof only. For a link velocity $v$, [the differential formula](WILSON_RELATIVE_GAUGE_RESPONSE.md#1-restoring-the-section) gives
$$
      \dot X=(1-T(d^* T)^{-1}d^*)B\mathcal L(hX)^{-1}v .
$$
Here $\mathcal L$ is the diagonal exponential differential of [the section calculation](WILSON_RELATIVE_COULOMB_SLICE.md), and invertibility follows there. Thus $B^{-1}\nabla\ell_a=\mathcal L(hX)^{-*}(a-y)$, with
$$
     y=d(T^*d)^{-1}T^*a,\qquad y=d\Delta_0^{-1}D^*(a-y).
$$
The second equality follows by applying $T^*$ to $a-y$ and using $d^*a=0$. Crucially $d_1y=0$, including on boundary faces.

For any free list $z$ extended by zero on tangential boundary links we claim
$$
 \begin{split}
 \|d\Delta_0^{-1}D^*z\|_\infty
 \le C\big[&hM(N\log(2m)+m N^{-3/16})\|z\|_\infty\\
           &+ h M N m\|d_1z\|_\infty
                   +h^2M^2\log(2m)\|z\|_\infty\big].              \tag{2}
 \end{split}
$$
To see it, test a single output link against a unit color, using as vertex test $\theta=\Delta_0^{-1}d^*\delta_e$ with that color. The first and second difference estimates of [the folded kernels](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm) give
$\|\theta\|_1\le C m$ and $\|d\theta\|_1\le C\log(2m)$.
Indeed the summands on shells of radius $j$ are bounded by $C(1+j)^{-3}$ and $C(1+j)^{-4}$ with $O((1+j)^3)$ sites. The same estimates hold at normal boundary links by the odd extension of the vertex Green function.

## 3. Cancellation in the curl

By [the exact differential and its expansion](WILSON_RELATIVE_COULOMB_SLICE.md) at a link $i=xy$,
$$
       (D\theta)_i=hX_i\times(\theta_x+\theta_y)
                           +O(h^2 M^2 |(d\theta)_i|).
$$
The error paired with $z$ is controlled by the last term of (2). Pair $X$ in the main term with the list $b_i=(\theta_x+\theta_y)\times z_i$. Write
$$
       X=d_1^* W+R,\qquad \|W\|_\infty\le C NM,\qquad
                                \|R\|_\infty\le C M N^{-3/16}
$$
by [the relative form estimate](WILSON_RELATIVE_COULOMB_SLICE.md#1-a-small-form-bound-for-the-link-list). The remainder costs at most $C M N^{-3/16} m\|z\|_\infty$ before multiplication by $h$. In the curl of $b$ subtract twice the value of $\theta$ at the initial vertex of the face from every endpoint sum. The subtracted part contributes twice that value crossed with $d_1z$. Every other summand contains a difference of $\theta$ across at most two sides. Tangential boundary values are zero, and all multiplicities are bounded. Hence
$$
     \|d_1 b\|_1\le C(\|d\theta\|_1\|z\|_\infty
                                  +\|\theta\|_1\|d_1 z\|_\infty).
$$
This proves (2) by pairing with $W$.

Apply (2) to $z=a-y$. Its curl is exactly $d_1a$, independent of $y$. The coefficient of $\|z\|_\infty$ is $O(B^{-1/125})$ since $-1+1/5000+1+1/2000-3/320<-1/125$ and the other powers have extra room. The curl cost is at most $C_K hMN A$. Absorb the small multiple of $\|y\|_\infty$. Finally $\mathcal L(hX)^{-*}=1+O(hM)$ link by link, proving (1). Gauge transport back to the original configuration rotates each gradient isometrically.

For cutoff readings the assertion is used where the cutoff is identically one. On the exceptional set use the polynomial derivative bound and the probability smaller than every fixed inverse power from [the smooth readings](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients). The estimate involves no derivative of an exterior-dependent choice of frames.
