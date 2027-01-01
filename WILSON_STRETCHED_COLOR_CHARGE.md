# A lower bound on local adjoint update cost over a stretched exponential interval

29 December 2026 · Proposed proof for review · [Overview](WILSON_STRETCHED_COLOR_COST.md) · [Rotation estimate](WILSON_TRANSPORTED_ROTATION_BOUNDS.md)

## 1. Statement

Use the isotropic four-dimensional $SU(2)$ Wilson law with coefficient $b$ multiplying half the trace in a periodic Gibbs state on $\mathbb Z^4$. This is the class in [the periodic mirror argument](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope). Write
$$
  B=\sqrt b,\quad t_B=B^{1/100000},\quad S=\exp(t_B).
$$
Center an open cube $P$ of side $L\asymp S^{4/3}$ at zero, and take $F$ to be the links internal to the concentric cube of half the side. Let $x_k$ be a link midpoint and $|y_*|\le1$. Put $w_k=1+|x_k-y_*|^2$ on $F$. Write $Q_k$ for identity minus the Wilson conditional mean on link $k$ given all others.

For any bounded real color triple $c$ transforming by the adjoint at zero and invariant under gauge transformations at the other vertices in the inner third of $P$ (concentric cube of side $L/3$), we propose
$$
 \boxed{\displaystyle
    \sum_{k\in F}w_k\|Q_k c\|_2^2
     \ \ge\
       \left(\frac{2}{3\pi^2}-o(1)\right)\frac{t_B}{b}\|c\|_2^2
                    -e^{-t_B^3/100}\|c\|_\infty^2 .}                \tag{1}
$$
The triple may depend also on the exterior. The little-oh is uniform in the triple. In this proof the only estimate on the surrounding law beyond the Wilson conditional specification is the existence of the [stretched exponential chart](WILSON_STRETCHED_WILSON_CHARTS.md#1-statement-and-schedule). In particular (1) also holds for any family with the same chart and cutoff probability bounds. No uniform estimate on ordinary finite tori at the physical scale is inferred from the infinite-state hypothesis.

## 2. A smoothed triple and its exceptional contributions

Set $m=t_B^{1/10}$ and take
$$
   \omega_k=(\sqrt{m^2+|x_k-y_*|^2}-(m-1))^2,\qquad
              P_c=\sum_{k\in F}\omega_k\|Q_k c\|_2^2 .
$$
Then $1\le\omega_k\le w_k\le C m^2\omega_k$. For cofacial neighbors $\omega_i/\omega_j=1+O(m^{-1/2})$, since the logarithmic derivative of the square root is bounded by $C/\sqrt m$. To see this split the radius at $\sqrt m$ and $m$, using $\sqrt{m^2+r^2}-m=r^2/(\sqrt{m^2+r^2}+m)$.

Let $D_k$ be the gradient in the unit sphere metric, $\mathcal L=\sum_{k\in F}\mathcal L_k$ with $\mathcal L_k=D_k^*D_k$ for the conditional Wilson density, and $\mathcal L_\omega=\sum_{k\in F}\omega_k\mathcal L_k$. Define
$$
    t=6 b,\qquad f=t(\mathcal L+t)^{-1}c,\quad
    U=\|f\|_2^2,\quad G=\sum_{k\in F}\omega_k\|D_k f\|_2^2.
$$
Use this resolvent with the exterior fixed. It commutes with the required gauge action and is an average of a Markov semigroup, so $\|f\|_\infty\le\|c\|_\infty$. First take smooth inputs in the free links. The ordinary [diffusion comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement) gives
$$
                 \|c-f\|_2^2\le (14/6) P_c                           \tag{2}
$$
by $(x/(x+6b))^2\le(14/6)x/(x+14b)$ and $\omega\ge1$. We give the exceptional-set estimate needed to use the coefficient 6 instead of the larger global smoothing constant.

Write $D f$ for the full gradient on $F$. Spectral calculus gives $\|\mathcal L f\|_2\le t\|c\|_2$ and $\|D f\|_2^2\le t\|c\|_2^2$. On the product of unit spheres the integrated Bochner identity gives
$$
    \|\nabla^2 f\|_2^2\le \|\mathcal L f\|_2^2+24b\|D f\|_2^2 .
$$
Indeed the Ricci tensor is nonnegative and the action Hessian has absolute row bound $24b$ in blocks (six diagonal contributions and eighteen mixed). Equivalently commute the gradient past the weighted divergence in the square of $\mathcal L f$, picking up Ricci plus the action Hessian. Also
$$
                      \|D f\|_4^2\le C b\|c\|_\infty^2.              \tag{3}
$$
To see this integrate $\sum_a\langle D f_a,|D f|^2 D f_a\rangle$ by parts once. Its integral is bounded by $\|f\|_\infty\|D f\|_4^2(\|\mathcal L f\|_2+2\|\nabla^2 f\|_2)$ by the product rule. All these estimates hold for the marginal after integration over the exterior.

Take the chart cutoff $\chi$ of the rotation argument, $q=\mathbb P(\chi<1)\le e^{-t_B^3/4}$. When $\chi=1$ all faces touching $F$ have chord at most $C B^{-9/10}$ since their four scaled logs have norm at most $B^{1/10}$ in a common section. For $i\ne j$ the mixed integration formula gives
$$
     \langle\mathcal L_i f,\mathcal L_j f\rangle
           =\|D_iD_j f\|_2^2+\mathbb E\langle D_i f,\mathcal S_{ij} D_j f\rangle ,
$$
where $\mathcal S_{ij}$ is the mixed action Hessian. In the ordered sum with weights $\omega_j$ replace $\omega_j$ in the Hessian term by $\sqrt{\omega_i\omega_j}$ for an error bounded by $C b m^{-1/2} G$ using bounded degree. On $\chi=1$ the signed sum is bounded below by $-(6+C B^{-9/10}) b$ times the weighted gradient square pointwise, by [the signed face bound (3)](WILSON_LINK_RESOLVENT_COMPARISON.md#3-a-signed-face-calculation). One can also see this by adding the diagonal squares in a common face frame and bounding each error by $C b$ times the chord times the sum of four squares. On $\chi<1$ use the absolute bound and (3). This gives
$$
  \langle\mathcal L f,\mathcal L_\omega f\rangle\ge
    \sum_k\omega_k\|\mathcal L_k f\|_2^2-(6+o(1))bG
                        -C b^2 L^2\sqrt q\,\|c\|_\infty^2 .
$$
This inequality alone would lose a factor two in the negative term upon expanding the square. We need also
$$
    \langle\mathcal L f,\mathcal L_\omega f\rangle
                   \ge -o(b)G-C b^2 L^2\sqrt q\,\|c\|_\infty^2 .
$$
For this second inequality, include the diagonal in the Bochner calculation. The full expression is the sum of the nonnegative weighted covariant Hessian squares and the weighted quadratic form of Ricci plus the **full** action Hessian on $Df$. This follows by commuting $D_k$ past $\mathcal L$ and integrating the rough Laplacian once, as in [the local smoothing proof](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence) with constant cutoff. The diagonal action entry on $\chi=1$ for each link is at least $(6-CB^{-9/5})b$ since each face has real part one minus half the squared chord. Thus the diagonal cancels the leading negative bound for the mixed entries. The exceptional cost is the same by (3).

Expand $\sum_k\omega_k\|Q_k c-\mathcal L_k f/t\|^2\ge0$. Since $Q_k\mathcal L_k f=\mathcal L_k f$ and $c=f+\mathcal L f/t$, adding the two different lower bounds for the two copies of the mixed inner product gives
$$
            G\le(6+o(1)) b P_c+e^{-t_B^3/12}\|c\|_\infty^2 .        \tag{4}
$$
The $\sqrt q$ estimate pays for the large weights. No derivative of an exceptional-set indicator was taken.

## 3. The gauge identity and its two parts

Use $U_{yz}=h_y^{-1}\exp(g a_k)h_z$ in the rooted chart, $h_0=1$, $g=1/B$. With the frames and pinned links fixed, use the ambient pullback on $F$ of the real one-form
$$
                       \alpha_e=\langle [e,f],df\rangle
$$
for each of an orthonormal basis of imaginary quaternions $e$. One may hold the data outside $F$ fixed also in this expression. All real differentiation columns in [the rotation formula (4)](WILSON_LOCAL_ROTATION_IDENTITY.md#2-formula), including earlier derivatives of the initial data, are supported inside $F$ because $C(N+4)^2S=o(L)$. If desired set the output row of the one-form to zero away from the inner third. This does not change any used component or its derivative.

The infinitesimal gauge at vertex $y$ with parameter $\operatorname{Ad}_{h_y^{-1}}\phi_0(y)e$ gives $[e,f]$ on the triple. As a velocity on the ambient logs with $h$ fixed, it equals
$$
                  (J\Phi_0 a)_k+B(\phi_0(y)-\phi_0(z))H_k e ,
                \qquad k=(y,z),\quad J=[e,\cdot] .                  \tag{5}
$$
Indeed use $R_k^{-1}=H_k-g a_k\times$ and $R_k^{-1}\operatorname{Ad}_{\exp(g a_k)}=H_k+g a_k\times$ from [the log coordinates](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates). The two cross terms give the endpoint average in the first term of (5). The gauge action is on the original links. The use of fixed frames only computes its derivative at the chosen field. In particular the gauge velocity need not be tangent to the Coulomb slice.

For the second term of (5) in unit sphere metric, $\|R_k H_k\|\le1$ since the perpendicular length factor is $|\cos |g a_k||$ and the axial one is one. The scalar sum is
$$
   \lambda_B=\sum_{k=(y,z)}|\phi_0(y)-\phi_0(z)|^2/\omega_k
                    =(2\pi^2+o(1))/t_B .                            \tag{6}
$$
In fact at radii $d=|y|\ge 4m$ below $S e^{-4}$, $t_B$ times the forward difference equals $-y_\mu/d^2+O(d^{-2})$ and the reciprocal weight is $d^{-2}+O(m d^{-3})$. After squaring, multiplying and summing in the four directions the main term is $d^{-4}$. Comparing with the radial integral costs $O(1)$ in this normalization as in [the scalar sum](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant). The outer transition costs $O(1)$ and the inner part costs $O(m^2)$ using $\omega\ge1$ and the difference bound $C/(1+d)$. This is $o(t_B)$. By the operator Cauchy–Schwarz argument of that proof, the contribution of the second term of (5) to the sum of the three one-forms, integrated with $\chi$, has absolute value at most $\sqrt{8 U\lambda_B G}$. Here $\sum_e|[e,f]|^2=8|f|^2$.

For the first term use the rotation formula and [the uniform estimates (1)–(2)](WILSON_TRANSPORTED_ROTATION_BOUNDS.md#1-claim). The ambient log differential on each link has norm at most $g$ in the link metric. Its second covariant differential has norm at most $C g^2$ by the smooth exponential on the unit ball. Hence
$$
 \begin{aligned}
    \partial_j\alpha_{e,a}-\partial_a\alpha_{e,j}
                   &=2\langle [e,\partial_j f],\partial_a f\rangle,\\
   |\alpha_e|_{\max}&\le 2g |f||D f|,\\
   |\partial\alpha_e|_{\max}&\le C g^2\big(|D f|^2+
                               |f|(|\nabla^2 f|+|D f|)\big).
 \end{aligned}
$$
Apply the operator bound to the first line by Hilbert–Schmidt Cauchy–Schwarz. Replacing the weights $w$ there by $\omega$ costs at most $C m^2$. The velocity term uses the weighted vector bound and costs a factor $C m$ from this replacement. By §2 and Cauchy–Schwarz in the exceptional term, the total bound, summed over the three $e$, is
$$
      C m^2 b^{-1}G
       + C m B^{-9/10}\sqrt{t_B}\sqrt{U G}
       + e^{-t_B^3/12}\|c\|_\infty^2 .                             \tag{7}
$$
Here $L^{100}\sqrt q$ is absorbed in the exponential. The first term is bilinear in the first derivatives. Only the exponentially small remainder uses the Hessian estimate.

## 4. Conclusion

Apply (5) to the sum of the one-forms and integrate with $\chi$. Its left side is at least $8U-8q\|c\|_\infty^2$. By (6)–(7) this yields
$$
       8U\le \big(4\pi+o(1)\big)\sqrt{U G/t_B}
                   +o(1)G/t_B+ e^{-t_B^3/14}\|c\|_\infty^2 .
$$
Young's inequality, bounding the square-root term by $4U+(\pi^2+o(1))G/t_B$, proves
$$
        G\ge(4/\pi^2-o(1))t_B U-e^{-t_B^3/16}\|c\|_\infty^2 .        \tag{8}
$$
Combining (2), (4) and (8) proves (1). For example, $\|c\|_2^2\le(1+\epsilon)U+(1+1/\epsilon)(14/6)P_c$ with $\epsilon=\sqrt{t_B/b}$ suffices since $t_B/b\to0$.

For bounded measurable $c$ one can regularize by the product round heat kernel in the finitely many free variables, with fixed pinned data. This preserves the sup bound and covariance because the relevant vertex gauges act isometrically on free links only. At fixed $B$ the positive smooth conditional density is bounded above and away from zero on the compact free product. Thus the regularization converges in $L^2$, also after averaging the pins by dominated convergence. All one-link residuals are contractions. The real differentiations above may first be made with the pinned data parameters fixed, since the required columns are entirely interior. This finishes the proposed estimate.

The rate $t_B/b=b^{-1+1/200000}$ tends to zero. A critical coefficient supported on events of probability $\exp(-c b)$ could also fall below the additive error. Both distinctions matter in [the physical test](WILSON_CRITICAL_MODE_EXCLUSION.md#4-a-sufficient-test-at-a-single-marked-link).

