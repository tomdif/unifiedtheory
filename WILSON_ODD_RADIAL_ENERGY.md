# Energy of every odd electric sector from the radial path sum

29 December 2026 (New York) · Proof for review · [Several sources](WILSON_RETURNING_SOURCES.md) · [Signed comparison](WILSON_RADIAL_TWIST_COMPARISON.md) · [Area estimate](WILSON_RADIAL_AREA.md) · [Checks](scripts/wilson_returning_source_checks.py) · [Record](data/wilson_returning_source_checks.json) · [Algebra](UnifiedTheory/Audit/WilsonReturningSourceBounds.lean)

## 1. Statement

Use the four-dimensional periodic pure $SU(2)$ Wilson theory at $0<b\le B$ with the same coefficient on every face, in the half-trace convention. Let the three spatial periods be even and at least six. Let $T_m$ be the positive gauge-projected transfer with any fixed magnetic bits $m\in\mathbb F_2^3$ as in [the twist representation](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes). Let $\Lambda$ be the Perron eigenvalue of the ordinary $T_0$. For spatial axis $x$, let $P_{x,-}$ be the projection onto the odd electric bit along it. We obtain
$$
                 \boxed{\ \|T_m P_{x,-}\|/\Lambda
                        \le e^{-\sigma L_x}.\ }                      \tag{1}
$$
Here the constants are those of the [rectangular area estimate](WILSON_RADIAL_AREA.md#1-result-and-scope).

| $B$ | 1.001 | 1.020 | 1.040 | 1.050 | 1.060 | 1.070 |
|---:|---:|---:|---:|---:|---:|---:|
| $\sigma$ | .295 | .250 | .195 | .165 | .120 | .060 |

In particular at $B=1.07$ on the even six-cube the ordinary nonzero electric sectors have energy at least $.360$ in lattice units. An eigenvector odd on several axes gets the largest of the individual bounds. The normalization in (1) is always the ordinary vacuum, even when $m\ne0$.

## 2. Detecting all odd states

On spatial link configurations, a cut flip changes the sign of every positive $x$ link with base at one fixed $x$ coordinate. It preserves the magnetic multipliers and commutes with the kinetic transfer and gauge projection. Two cut flips separated in $x$ differ by a vertex gauge transformation by the center in the intervening region. Thus a gauge-invariant odd eigenvector is odd under **every** such cut flip. The ordinary positive normalized vacuum $\phi_0$ is even by uniqueness.

Fix a unit odd eigenvector $\psi$ of $T_m$ of positive eigenvalue $\lambda$. There is a monomial $F$ in the real quaternion coordinates of the spatial links with
$$
                     \langle \psi,F\phi_0\rangle\ne0 .                \tag{2}
$$
Indeed the polynomial algebra is dense by separation of points, and multiplication by the positive continuous $\phi_0$ has a bounded inverse at this fixed volume. At least one individual monomial has a nonzero matrix element. Invariance of Haar measure and (2) imply that $F$ has **odd total degree** on the links of each $x$ cut. No restriction on the number of occurrences on a cut is justified or needed. The monomial itself can be gauge dependent.

## 3. The two different arcs

For integer $T\ge3$, use spatial Haar space and multiplication by $F$. Consider
$$
 I_T=\frac{\operatorname{Tr}\big(T_0^{\,T} F^* T_m^{\,T} F\big)}
                   {\operatorname{Tr}T_0^{\,2T}} .
$$
Gauge projections on both sides of each multiplication take its invariant compression automatically. Expand the two arcs in their respective orthonormal eigenbases. Each summand of the numerator is a product of nonnegative eigenvalue powers times a squared matrix element. In particular
$$
        I_T\ge
     \frac{(\lambda/\Lambda)^T|\langle\psi,F\phi_0\rangle|^2}
                 {\operatorname{Tr}(T_0/\Lambda)^{2T}} .             \tag{3}
$$
The denominator here tends to one at fixed spatial periods by trace class and simplicity of the ordinary Perron value.

The same numerator is the Wilson integral on a $2T$ time circle, with the spatial signs for $m$ on one arc, the ordinary ones on the other, and the two half weights at each common end. Temporal faces are ordinary. Insert $F$ at $t=0$ and $\bar F$ at $t=T$. This follows directly by integrating the vertex projection variables as temporal links on each step. The coefficients lie in [the signed class](WILSON_RADIAL_TWIST_COMPARISON.md#1-coefficients), including the averaged values at the ends.

Now read along $x$ and choose every second crossing. The monomial in (2) satisfies the hypothesis of [the restart bound](WILSON_RETURNING_SOURCES.md#1-the-two-planes) on all $L_x/2$ of them. Thus
$$
             0\le I_T\le C(F,L_x,L_y,L_z)e^{-\theta T L_x/2}.
$$
The fixed monomial matters here. Only now let $T$ tend to infinity. The $T$-th roots in (3) give $\lambda/\Lambda\le e^{-\theta L_x/2}$, proving (1) by compactness and $\sigma=\theta/2$. No lower bound uniform in the spatial sizes is needed for the nonzero overlap. Using the ordinary arc on one side also avoids losing a factor of two by estimating a product of two unknown magnetic eigenvalues.

## 4. Which part of the spectrum remains

Let $P_{\boldsymbol0}$ denote the simultaneous even projection. At any fixed even spatial sizes the ordinary nonvacuum gap is bounded below by the smaller of the gap **within** $T_0P_{\boldsymbol0}$ and $\sigma\min_i L_i$. For the matched sum $Z^\#$ of [the twist representation](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes) the same statement holds, since every additional magnetic sector is then assigned its nonzero electric label. In fact all levels strictly below this threshold, with multiplicity, agree for the ordinary and matched transfers, and are precisely the simultaneous even levels of the ordinary transfer there.

This is a result about energies. Taking a trace over arbitrarily many such high levels at a short clock would require a multiplicity estimate. It does not imply the corresponding small trace without that additional input. Also an ordinary even monomial can lose all its moving indices by contractions on the first plane. No neutral gap follows here. The parameter range is fixed in lattice units.

The [finite checks](scripts/wilson_returning_source_checks.py) test differentiated sphere coefficients by moments, sample restart histories, factorial inequalities, sign comparisons and finite mixed-arc models. The [Lean file](UnifiedTheory/Audit/WilsonReturningSourceBounds.lean) checks selected deductions. The analytic and combinatorial proof above and in its dependencies is for review.

