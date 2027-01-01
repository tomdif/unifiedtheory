# Integrated Bochner forms for local Wilson variations

27 December 2026 (New York) · Proof for review · [Sampled horizontal Hessian](WILSON_HORIZONTAL_INDEX.md) · [Integrated result](WILSON_MESOSCOPIC_BOCHNER_GAP.md)

## 1. The operator and normalization

Work with the full four-dimensional $SU(2)$ Wilson probability law
$$
         d\nu_b=Z_b^{-1} e^{-b S_4}\,dU,\qquad
              S_4=\sum_{p}(1-\operatorname{Re}U_p)
$$
on a rectangular torus. The unnormalized sum defining the density is important. Use the product round metric of unit three-spheres, and let $\mathscr L=-\Delta_{\rm conf}+b\,\nabla S_4\cdot\nabla$ act on scalar readings. We will use link fields $f_i(x;U)$ written as velocities of $\exp(t f_i(x))U_i(x)$ as in [the spin identity](WILSON_SPIN_HESSIAN.md#1-operator-and-constraint). Take $f$ smooth in the configuration, equivariant under all vertex gauges and exactly horizontal, meaning
$$
       f_i(x;U^g)=\operatorname{Ad}_{g_x} f_i(x;U),\quad
       U_i^g(x)=g_x U_i(x)g_{x+\hat i}^{-1},\qquad
                 B_U f=\sum_i D_i^* f_i=0 .
$$
Here $D_i=I-T_i$ with $T_i$ the covariant shift. Set $h=b^{-1/2}$, $mh\to L\in(0,\infty)$, and take all periods greater than $400m$. Assume $f$ is supported on the internal links of a specified cube of $m$ sites per side for every $U$. Its dependence on $U$ may be global.

Use weight $m^{-4}$ on output lists, on the sum over sites in all quadratic forms and on the sum of squares of **all entries** of a matrix derivative. There is no additional weight on the input index of the derivative. Define
$$
     \mathcal B_b(f)=\mathbb E_{\nu_b}\left[
           \|\nabla^{\rm conf} f\|_{\rm HS}^2+2\|f\|^2+bH_U(f)\right]. \tag{1}
$$
Here $H_U$ is the Hessian form of $S_4$ with the single common weighting of the quadratic, and $\nabla^{\rm conf}$ the metric covariant derivative in configuration space. In right-invariant frames for the chosen quaternion convention
$$
       (\nabla^{\rm conf}_{a} f)_i(x)=
                       \partial_a f_i(x)-a_i(x)\times f_i(x).
$$
The bracket of right-invariant basis fields is minus twice the cross product on that link, and half that bracket gives the connection. The product Ricci tensor is twice the metric, from unit sectional curvature in dimension three in each factor.

For a smooth gauge-invariant scalar $F$ with $f=\nabla F$, equivariance and horizontality follow by isometry and differentiation. In this case
$$
                  \mathcal B_b(f)=m^{-4}\mathbb E|\mathscr L F|^2.     \tag{2}
$$
Indeed commute the gradient through the scalar Laplacian using the Ricci identity, and through $\nabla S_4\cdot\nabla$ by the product rule. This gives the weighted rough Laplacian on $f$ plus $\operatorname{Ric} f+b\operatorname{Hess}(S_4)f$. Pair against $f$ and integrate by parts on the compact product. The left side before commuting is $\mathbb E\langle\nabla F,\nabla\mathscr L F\rangle=\mathbb E|\mathscr L F|^2$ in ordinary counting norms. The derivative term in (1) is thus intrinsic to the integrated question.

## 2. Normalization and a hypothesis on concentration

Consider sequences satisfying
$$
               \mathbb E\|f\|^2=1,\qquad
                      \sup_b \mathbb E\big[(\|f\|^2)^2\big]<\infty.   \tag{3}
$$
The fourth moment here concerns the **total** squared field norm at a sample. It does not bound individual entries or derivatives. It is an additional hypothesis. We only need to study subsequences with $\mathcal B_b(f)$ bounded above when proving a lower bound.

Choose the [regular gauge](WILSON_OPTIMAL_GAUGE.md) on a surrounding cube of side $3m$, with the event from [the box estimate §3](WILSON_HORIZONTAL_SPECTRUM.md#3-uniform-integrability-of-local-eigenvalue-counts) using a sufficiently small fixed tolerance. Write $\mathscr G$ for that event and $X=h^{-1}\operatorname{Im}u$ for the gauged links. Use the selected coordinates just for evaluating arrays and norms. No derivative in (1) is ever taken through the frame selection. Write $A=\|X\|_{32}$ in the surrounding region on $\mathscr G$, zero otherwise. Then
$$
            \Pr(\mathscr G^c)=O(h^{20}),\qquad
                       \sup_b\mathbb E A^{64}<\infty .
$$
On $\mathscr G$ put $q_{\ell i}=\delta_\ell f_i/h$ with $\delta_\ell$ the ordinary difference $1-S_\ell$ in the selected gauge, on the zero extension. Write $G_U f=h^{-1}(D_\ell f_i)_{\ell i}$ in any gauge. Under (3) and the upper bound on (1),
$$
     \boxed{\displaystyle
     \mathbb E\big[
       \|\nabla^{\rm conf}f\|_{\rm HS}^2+\|G_U f\|^2+
                      {\bf1}_{\mathscr G}\|q\|^2\big]\le C .}          \tag{4}
$$
On the regular event one has
$$
     b H_U(f)=b H_{1,U}(f)
        \ge c(\|G_U f\|^2+\|q\|^2)-C(1+A)^{16/7}\|f\|^2 .
$$
Use [the uniform lower bound (3)](WILSON_HORIZONTAL_SPECTRUM.md#3-uniform-integrability-of-local-eigenvalue-counts) and the same interpolation for $\|G_U f\|\le\|q\|+C\|\mathcal X_*|f|\|$, with $\mathcal X_*$ a finite sum of neighboring absolute link fields. On the complement, $|bH_U(f)|+\|G_U f\|^2\le C h^{-2}\|f\|^2$ by finite range and bounded coefficients. Its expected contribution is $O(h^8)$ by (3). The remaining weighted norm is bounded in expectation by Cauchy. This proves (4).

In particular any fixed finite stencil can replace the values of $f_i$ at a bounded displacement after transport to the same initial frame, in mean squared norm at cost $O(h^2)$ for the squared error. Telescope the differences along its bounded paths and use (4) and the sum over all positions. This applies in the **original** coordinates without restricting to $\mathscr G$. In the selected coordinates the analogous assertion for untransported values holds with the regular-event indicator.
