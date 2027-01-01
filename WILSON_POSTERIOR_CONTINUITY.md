# The posterior continuity equation on the actual compact links

27 December 2026 · Proof for review · [Convex chart](WILSON_CONVEX_POSTERIOR.md) · [Velocity](WILSON_LOCAL_TRANSPORT_FIELD.md) · [Rare scores](WILSON_RARE_SCORES.md)

## 1. Statement

Use the notation of [the convex chart](WILSON_CONVEX_POSTERIOR.md#1-purpose-and-notation), in particular $D=(V,U_F)$, lower free list $I$, and classical comparison center $Z(D)$. For a fixed unit direction at any one data link $v$, take the derivative of a conditional expectation on the **true** stack. For each $e\in I$ write
$$
                  A_{ev}= Z_e^{-1}\partial_v Z_e
$$
in the frame of the paths $U_e\exp(tA_{ev})$. Represent the other link velocities and gradients in the same orthonormal frame.

There are fields $B^{\rm reg}_{ev}(D,U)$ and $Y_{ev}(D,U)$, independent of the reading, such that for almost every $D$ and all smooth $f(D,U)$,
$$
 \boxed{\displaystyle
 \partial_v\mathbb E_{\nu_D}f
    = \mathbb E_{\nu_D}\!\left[\partial_v f+
         \sum_{e\in I}(A_{ev}+B^{\rm reg}_{ev}+Y_{ev})\cdot\nabla_e f\right].}
                                                                         \tag{1}
$$
Here $\partial_v f$ holds the remaining group variables fixed. With $N=2^J$, $P=C N^a$ and $b\ge P$, for any fixed finite $q\ge1$,
$$
 \begin{aligned}
       |A_{ev}|+|B^{\rm reg}_{ev}|&\le P e^{-d(v,e)/P},\\
       \|\ |B^{\rm reg}_{ev}|\ \|_{q}
                        &\le (P/\sqrt b)e^{-d(v,e)/P},\\
       \|\ |Y_{ev}|\ \|_{1+1/P}&\le e^{-(b+d(v,e))/P}.               \tag{2}
 \end{aligned}
$$
The norms include both the original data and the remaining links. The first bound is deterministic. The regular part is smooth in the integrated links, with first derivative at $j$ bounded by $P e^{-\operatorname{diam}(v,e,j)/P}$. The last term in (1) has the stronger functional estimate
$$
 \left|\mathbb E_{\nu_D}\sum_{e\in I}Y_{ev}\cdot\nabla_e f\right|^2
    \le \sum_{e\in I}\mathbb E_{\nu_D}[W_{ve}|\nabla_e f|^2],
                 \qquad \|W_{ve}\|_{1+1/P}\le e^{-(b+d(v,e))/P}.       \tag{3}
$$
All constants can be taken uniform in the periods and the deterministic retained list. The statement is about differentiating expectations. It does not presume existence of a pointwise flow of the last measurable field.

## 2. Regular field on the compact product

Choose a smooth bounded map $\ell$ on $SU(2)$ equal to the principal logarithm for $|1-g|\le 2\delta$ and zero outside a larger small ball. Use the $\delta$ from [the chart tail estimate](WILSON_CONVEX_POSTERIOR.md#3-where-the-extension-differs-in-a-true-sample), decreased if needed, with cutoffs on this scale. The components of $\ell$ are bounded by four, $|\ell(g)|\le C|1-g|$, and the needed derivatives are bounded by polynomials. Put
$$
             x_e=\ell(U_e Z_e^{-1}).
$$
Take $B_v(x)$ from [the Euclidean equation](WILSON_LOCAL_TRANSPORT_FIELD.md#1-differential-identity). At each link in $I$ define a group tangent vector by
$$
       \mathcal X_{ve}=U_e A_{ev}+\mathcal B_{ve},\qquad
       \mathcal B_{ve}=
           \theta(U_e Z_e^{-1})\,(\mathrm d\exp)_{x_e}[B_{v,e}(x)]Z_e . \tag{4}
$$
Here $B_{v,e}$ is the three-component vector at $e$, and $\theta$ is one on the $\delta$-ball, supported strictly inside the $2\delta$-ball so that whenever it is nonzero the displayed tangent is at the correct link. Extend by zero in the second summand elsewhere. Let $B^{\rm reg}_{ev}=U_e^{-1}\mathcal B_{ve}$.

The deterministic bounds follow from [the center derivatives](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center), the first line of [the velocity bounds (2)](WILSON_LOCAL_TRANSPORT_FIELD.md#1-differential-identity) and the cutoff derivatives. The moment estimate on $B^{\rm reg}$ follows by (5) of the velocity proof and the exponential moment (4) of the chart proof at each cell, summing the exponential kernel. This uses the true joint sample throughout.

## 3. The exact defect of the compact velocity

Set
$$
          G_v=\operatorname{div}_{U}\mathcal X_v
                         -\partial_v L-\mathcal X_v L
$$
where divergence is for product Haar and the data derivative of $L$ is at fixed $U$. Differentiation under the compact integral and integration by parts give
$$
     \partial_v\mathbb E_{\nu_D}f
        =\mathbb E_{\nu_D}[\partial_v f+\mathcal X_v f]
                           +\operatorname{Cov}_{\nu_D}(f,G_v).       \tag{5}
$$
Indeed $\mathbb E_{\nu_D}\mathcal X_v f=
\mathbb E_{\nu_D}[f(\mathcal X_v L-\operatorname{div}\mathcal X_v)]$ and the same right-hand expectation with $f=1$ vanishes. The first summand of (4) is divergence free and represents the movement of $\exp(x_e)Z_e(D)$ with $x$ held fixed on the chart.

The Euclidean identity, evaluated at the **cut** $x$ on every configuration, reads
$$
       \operatorname{div}_x B_v(x)-b B_v(x)\cdot\nabla\Phi(x,D)
                             -b h_v(x,D)=-b\,\pi h_v.                \tag{6}
$$
Subtract the left of (6) from $G_v$, defining $g=G_v+b\,\pi h_v$. We give the locality details since the velocity itself is not of finite range.

For each original term $L_h$ subtract its corresponding part of (6), using $\phi_h^{\rm ext}$ for that Taylor-extended summand of $\Phi$. Thus compare
$$
       -(\partial_v+\mathcal X_v)L_h
       \quad\text{with}\quad
       -b(\partial_v+B_v\cdot\nabla_x)\phi_h^{\rm ext}.
$$
Include anchors with original term zero. Their differences vanish exactly when the data tests and integrated link tests of [the chart proof §3](WILSON_CONVEX_POSTERIOR.md#3-where-the-extension-differs-in-a-true-sample) are good in a fixed neighborhood of the term. This is termwise equality by (4), the moving-coordinate chain rule, and the cutoff agreement in the extension. For each link compare its compact divergence with the Euclidean divergence on that link **together with** the corresponding extended Haar summand of (6). In the good ball these coincide, since the divergence of the pushed velocity in Haar is
$\operatorname{div}_{x_e} B_{v,e}+B_{v,e}\cdot\nabla_{x_e}\log J_e$. The other cut coordinates do not depend on $U_e$. The Haar term has no explicit data derivative at fixed $x$.

Every resulting difference $g_a$, anchored at some cell $a$, is therefore zero unless a violation occurs on a fixed list near $a$, of probability at most $e^{-b/P}$. Also
$$
 \begin{aligned}
             |g_a|&\le P b\,e^{-d(a,v)/P},\\
     |\nabla_j g_a|&\le P b\,e^{-\operatorname{diam}(v,a,j)/P}
                   \quad\text{if } j \text{ is outside that fixed list}.
 \end{aligned}                                                       \tag{7}
$$
For the first line use the global $P b$ bound on first compact likelihood derivatives, including at a zero mean, the data derivative bounds in the extension, and (2) for the regular velocity. A distant $j$ in the second line acts only on a velocity component or its first derivative. Use the first two differentiated velocity estimates and the bounded derivatives of $\ell$. We do not use a bound on pure second derivatives of $L$ of order $b$ near a zero mean.

Telescope $g_a$ by retaining the links in successive integer enlargements of its fixed list and setting all others to $Z$ before evaluation. The initial term and every increment vanish on the same local good event, since the fixed list is always retained. Summing the distant derivative bound along shortest arcs gives a bound $P b e^{-(r+d(a,v))/P}$ on increment $r$ by shell counting. There are polynomially many terms per cell. These are exactly the hypotheses of [the rare score estimate](WILSON_RARE_SCORES.md#1-a-covariance-estimate), which applies even though the exceptional event involves integrated variables.

The difference between $G_v$ and $g$ is constant at fixed data. Equations (2)–(3) of that estimate give (3) here and replace the covariance in (5) by the last velocity in (1). This completes the proof.

The construction separates a deterministic center derivative, a bounded smooth fluctuation response, and a small measurable correction. In particular it retains the full stationary interpolation matrix, which need not be close to scalar multiplication. Its norm in a chosen physical gradient space and its accumulation over a long sequence of different posterior laws are separate issues.
