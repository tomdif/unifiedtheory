# Integrated Wilson variations allowing polynomial concentration

27 December 2026 (New York) · Proof for review · [Uniform tensor law](WILSON_STRONG_GAUGE_LAW.md) · [Earlier integrated result](WILSON_MESOSCOPIC_BOCHNER_GAP.md)

## 1. Strengthened statement

Use the homogeneous four-dimensional $SU(2)$ Wilson probability law, $h=b^{-1/2}$, $m/\sqrt b\to L\in(0,\infty)$ and all periods greater than $400m$. In both conclusions (2) and (3) of [the local Bochner estimate](WILSON_MESOSCOPIC_BOCHNER_GAP.md#1-the-estimate) the bounded fourth-moment condition can be replaced by
$$
     0<\mathbb E V_b,\qquad
       \left\|\frac{V_b}{\mathbb E V_b}\right\|_{L^p(\nu_b)}
                                \le C b^D                             \tag{1}
$$
for some fixed $p>1$ and finite $C,D\ge0$. Keep the support, equivariance and exact horizontal conditions there, with $V_b$ the squared norm of the link field in question. In particular for smooth gauge-invariant readings supported on those internal links,
$$
        \boxed{\displaystyle
          \liminf_b\frac{\mathbb E|\mathscr L F_b|^2}
                               {\mathbb E\sum_e|\nabla_e F_b|^2}
                              \ge\Lambda_L\ge 4\pi^2/L^2 .}           \tag{2}
$$
The same proof permits any extra smooth dependence on links outside the box for the vector formulation, provided the field itself is supported on the box.

One example covered by (1) is a reading with squared gradient bounded pointwise by a fixed polynomial in $b$ and expected squared gradient bounded below by the reciprocal of a fixed polynomial. No fixed lower bound on that expectation is required. When the reading has exponentially small energy the relative norm condition must still be verified.

## 2. Replacing the regular event

Use the normalization of [the integrated proof §2](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration) so that $V=\|f\|^2$ uses $m^{-4}$ sums and $\mathbb E V=1$. Select the common gauge on a cube of side $3m$ around the test cube and use [the event (1) of the uniform law](WILSON_STRONG_GAUGE_LAW.md#1-statement) as $\mathscr G$, evaluating stencils only in the middle region with a buffer. The period condition covers that larger cube. In place of the earlier random bound on the gauge norm we now have a deterministic bound $\|X\|_{32}\le C_L$ on this event on the required region by [the deterministic consequence §4](WILSON_STRONG_GAUGE_LAW.md#4-consequence-on-deterministic-samples), and $h\|X\|_\infty=o(1)$ uniformly there. Every sequence of such samples has the deterministic empirical properties needed for the spin expansion, projections and combined derivative test. All those proofs use only this list of estimates in the selected frame, so the specific new frame is admissible.

The probability measure $d\widetilde\nu=V\,d\nu_b$ satisfies
$$
                  \widetilde\nu(\mathscr G^c)=O_{D'}(B^{-D'})
                 \quad\text{for every fixed }D'>0,\quad B=\sqrt b
$$
by (1) and Hölder. In particular errors bounded by $C h^{-2} V$ on the complement vanish in expectation. The proof of [integrated control (4)](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration) now gives
$$
       \mathbb E\big[\|\nabla^{\rm conf}f\|_{\rm HS}^2+\|G_U f\|^2+
                                    {\bf1}_{\mathscr G}\|q\|^2\big]\le C
$$
on each subsequence of bounded-above integrated energy. Here $q=\delta f/h$ in the selected frame, and $G_U$ denotes the actual scaled differences. The negative regular-sample allowance is bounded by $C_L V$. This also gives a lower bound for the integrated form on all subsequences.

## 3. Checking every use of the moment assumption

After normalizing, define $u=f/\sqrt V$ at $V>0$, zero otherwise. This normalization is used **only to evaluate homogeneous quadratic expressions at a fixed sample**. In particular $u$ is never differentiated with respect to the configuration. On $\mathscr G$, put $Q=\|\delta u/h\|$. Then $\mathbb E_{\widetilde\nu}[{\bf1}_{\mathscr G}Q^2]\le C$. Quadratic expressions in $f$ and its spatial differences can be evaluated on $u$ under $\widetilde\nu$. The following details verify the passage through the previous proof.

* In [the vertical calculation §2](WILSON_VERTICAL_BOCHNER_COST.md#2-a-bounded-range-dual-test), the Ward identities are exact on the original fields. The remaining finite stencils cost $C_k V$ off $\mathscr G$, and on it have uniform link discrepancy $o(1)$ and displacement error bounded by $C_k h Q$ in normalized field norm. The same reasoning handles the mixed terms between the derivative tests.
* In [the integration by parts (3)](WILSON_LOCAL_DERIVATIVE_TESTS.md#2-exact-integration-by-parts-with-a-small-remainder), keep $f$ and the **original law**, before any restrictions. The only discarded derivative term uses Cauchy, the bound on $\mathbb E\|\nabla^{\rm conf} f\|_{\rm HS}^2$, and the mean squared increment bound $O(h^2)$ from $\mathbb E\|G_U f\|^2$. These have just been established. All terms remaining in (3) there are homogeneous quadratics at a sample and their off-event cost is at most $C h^{-2}V$.
* For expansions in [§3 of that calculation](WILSON_LOCAL_DERIVATIVE_TESTS.md#3-estimates-for-passage-to-the-common-gauge), (5) there is at most $C(1+Q)^{1/8}$ when evaluated on $u$ on $\mathscr G$, by the new $L^{32}$ bound. Its square and its product with the increment norm $C Q$ are uniformly integrable under $\widetilde\nu$ since $1+1/8<2$. The same estimates apply to bounded shifts. This also verifies the error control of [the transverse pairing §§2–4](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#2-a-replacement-rule-with-random-macroscopic-fields). Indeed at each fixed cutoff $Q\le K_0$ the coefficient replacements hold uniformly on $\mathscr G$ by deterministic compactness and the empirical laws, and the contributions beyond that cutoff vanish uniformly as $K_0\to\infty$ by the bounds just given.
* In [the combined estimate §§3–4](WILSON_BOCHNER_CANCELLATION.md#3-deterministic-lower-bound-on-selected-realizations), the deterministic lower bound with any fixed positive slack holds on **every** sample in $\mathscr G$ for sufficiently large $b$. A violating sequence would contradict that argument since it has all the necessary empirical properties. Its expected cost after multiplying by $V$ is thus bounded by the slack, plus the negligible exceptional cost. No moment bound on the regular-gauge constants is needed here.

This proves the same lower bound at each fixed filter order as in the combined estimate. Send the order to infinity and use the [same local conclusion](WILSON_MESOSCOPIC_BOCHNER_GAP.md#2-proof). This yields (2) and the vector assertion. The limits remain at fixed $L$, and no Poincaré inequality for arbitrary input readings follows just by dropping the squared generator in (2).
