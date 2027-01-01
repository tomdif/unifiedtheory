# The leading scale in the gradient of a Wilson conditional expectation

27 December 2026 · Proof for review · [Flat estimate](WILSON_TRANSVERSE_VELOCITY.md) · [Curved estimate](WILSON_COVARIANT_VELOCITY.md) · [Posterior velocity](WILSON_POSTERIOR_CONTINUITY.md) · [Variance estimate](WILSON_SHARP_POSTERIOR_GAP.md)

## 1. Result

Take the ordinary four-dimensional $SU(2)$ Wilson law $\mu_b$ and $J\ge1$ successive normalized scale-two [79-path observations](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) at the same $b$, using either indicated precision. Take any periodic rectangle with fine periods divisible by $N=2^J$. Use **all original links** and the real round metric. Let $f$ be any smooth gauge-invariant reading of the finest field alone, $V$ the final field and $H(V)=\mathbb E[f\mid V]$. Write
$$
 \begin{aligned}
    g_e&=|\nabla_e f|,\qquad
    \mathcal E(f)=\sum_e\mathbb E_{\mu_b}g_e^2,\qquad
    \mathcal S(f)=\sum_e\operatorname{Ent}_{\mu_b}(g_e^2),\\
    \operatorname{Ent}_\mu(h)&=\mathbb E_\mu[h\log h]
                                   -\mathbb E_\mu h\log\mathbb E_\mu h .
 \end{aligned}
$$
Use zero for the entropy of the zero function. Use $D_V$ for the nearest-neighbor [covariant difference](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports) on the coarse gradient, in the frames $V_v\exp(t a_v)$.

For a polynomial $P=C N^a$ independent of $b$, the periods and $f$, and $b\ge P$, one has
$$
 \boxed{\begin{aligned}
 \mathbb E\left(\|\nabla_V H\|^2+
                     \tfrac1{2000}\|D_V\nabla_V H\|^2\right)
      &\le N^2\mathcal E(f)
           +\frac{P}{\sqrt b}\sqrt{\mathcal E(f)
                                      \big(\mathcal E(f)+\mathcal S(f)\big)}\\
      &\qquad +e^{-b/P}\sum_e\|g_e\|_{L^{2(P+1)}(\mu_b)}^2 .
 \end{aligned}}                                                       \tag{1}
$$
This is an estimate on the true probability with **no curvature restriction**. In (1) the leading constant is the square of the spacing ratio, and the left side retains a strictly positive multiple of a derivative of the gradient. The entropy is a cost per link for concentrating the gradient at atypical fields. One simpler version replaces the entire error after $N^2\mathcal E$ by
$$
            \frac{P}{\sqrt b}\sum_e\|g_e\|_4^2+
                    e^{-b/P}\sum_e\|g_e\|_{2(P+1)}^2 .               \tag{2}
$$
Another, for any $0<\delta\le1$, allows the bound
$$
        (N^2+P\delta+P/b)\mathcal E(f)
                         +P e^{-b\delta^2/P}\sum_e\|g_e\|_{2(P+1)}^2
                                                                         \tag{3}
$$
for the full right side. The bare action at the input is used in the proof. In particular the statement is not asserted for each consecutive step on its own changing input distribution.

## 2. Deterministic regular term

Use the simultaneous tree section. In it evaluate the full gradient $h=(\nabla_e f)_e$ of the original finest reading including entries for tree links. Its individual norms are unchanged by the omitted rotations because $f$ is gauge invariant. At each **free** link the section derivative is the original derivative with that choice of gauge. The other integrated levels have zero derivative for the reading. Thus (1) of [the posterior continuity proof](WILSON_POSTERIOR_CONTINUITY.md#1-statement) gives
$$
        \nabla_V H=\mathbb E[(A+B)^*h\mid V]+\mathcal Y,
$$
with $A,B$ the finest stationary and regular corrections, with zero rows for tree links, and $\mathcal Y$ the last term bounded by (3) there. In particular
$$
            \mathbb E|\mathcal Y|^2
                      \le e^{-b/P}\sum_e\|g_e\|_{2(P+1)}^2           \tag{4}
$$
by summing the exponential kernel and applying Hölder.

For $w_x$ from [the curved estimate](WILSON_COVARIANT_VELOCITY.md#1-conventions), replace that envelope by
$$
    W_x=w_x+P/b+
        P\sum_z e^{-d(x,z)/P}
                  \sum_{j\in I\text{ at }z}|U_j-Z_j(V)| .
$$
The new sum includes **all** integrated levels in the section. The [velocity bound (5)](WILSON_LOCAL_TRANSPORT_FIELD.md#3-integration-and-evaluation-at-the-center) and the [compact definition (4)](WILSON_POSTERIOR_CONTINUITY.md#2-regular-field-on-the-compact-product) give
$$
                      |B_{ev}|\le e^{-d(e,v)/P}W_{x(e)}
$$
after increasing the polynomial. Put $H_V=I+D_V^*D_V/2000$. By (6) of [the curved calculation](WILSON_COVARIANT_VELOCITY.md#4-acting-on-gradients), and the identical cross-term estimate there for a matrix with the displayed bound, we have pointwise
$$
     \big\langle (A+B)^* h,H_V(A+B)^*h\big\rangle
         \le N^2|h|^2+\sum_e W_{x(e)}|h_e|^2.                         \tag{5}
$$
Indeed $G_U^*h=0$ for the full gradient, and the additional kernel entries are bounded by a polynomial exponential times a local envelope of the same form. For the cross term expand the matrix entries, use $2|h_e||h_j|\le|h_e|^2+|h_j|^2$, then sum the envelopes as in the curved proof.

Use conditional Jensen at fixed $V$ on this positive form. Add the last term of (4) by the squared triangle inequality with factors $1+1/b$ and $1+b$ and use $\|H_V\|\le1+16/2000$. Absorb fixed powers of $b$ in (4) by decreasing its exponential rate. The extra $N^2/b$ on the leading form and the factor on the envelope can both be included in $W$ by enlargement. The result is
$$
 \mathbb E\langle\nabla_V H,H_V\nabla_V H\rangle
 \le N^2\mathcal E(f)+\sum_e\mathbb E[W_{x(e)} g_e^2]
                      +e^{-b/P}\sum_e\|g_e\|_{2(P+1)}^2 .            \tag{6}
$$

## 3. Paying for the envelope

By [the stack energy estimate](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables) and [the center estimate (4)](WILSON_CONVEX_POSTERIOR.md#3-where-the-extension-differs-in-a-true-sample), with a possibly larger polynomial,
$$
                       \mathbb E \exp(b W_x^2/P)\le e .              \tag{7}
$$
Indeed each summand before the deterministic coefficients has such an estimate. The sum of the coefficients is polynomial. Apply convexity of the exponential of a square to their normalized combination. This argument covers the constant term $P/b$ also, after a change of polynomial. No independence is needed.

For $m_e=\mathbb E g_e^2>0$ use Jensen for log on the probability with density $g_e^2/m_e$. It gives
$$
          (b/P)\mathbb E[W_{x(e)}^2 g_e^2]
                       \le m_e+\operatorname{Ent}_{\mu_b}(g_e^2).
$$
This is the entropy of the original variation since its norm is unchanged by rotation. Zero $m_e$ terms vanish. Cauchy over both the probability and the link index gives (1) from (6). For (2) apply ordinary Cauchy at each link and (7). For (3) split each $W$ at $\delta$. Below that value use $\delta\,m_e$. Above, use Cauchy with $\|g_e\|_4^2$ and the exponential tail, and then monotonicity of the gradient norms.

For example at fixed depth, a family with $\mathcal S(f)=o(b)\mathcal E(f)$ and $\sum_e\|g_e\|_{2(P+1)}^2\le e^{o(b)}\mathcal E(f)$ has leading squared gradient amplification at most $N^2+o(1)$. The result by itself gives neither a strict contraction on the zero mode nor a volume-independent gap for the unconditioned fine law. The depth restriction $b\ge C(2^J)^a$ also remains. Controlling the **next input law** for a long sequence of steps, and obtaining an infrared estimate for the remaining coarse variance, are essential to a continuum argument.
