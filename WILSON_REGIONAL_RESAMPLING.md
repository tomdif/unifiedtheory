# A mesh-uniform weak variance inequality inside a physical region

27 December 2026 (New York) · Conditional proof for review · [Coupled refinement](WILSON_COUPLED_REFINEMENT.md) · [Prediction comparison](WILSON_BOX_PREDICTION_SANDWICH.md) · [Consequences](WILSON_REGIONAL_CONSEQUENCES.md) · [Geometry checks](WILSON_REGIONAL_GEOMETRY_CHECKS.md) · [Law checks](WILSON_REGIONAL_LAW_CHECKS.md)

## 1. Result

Use the original periodic four-dimensional fine $SU(2)$ Wilson law $U=U_N$ and the single-law analytic and schedule hypotheses of [the coupled construction](WILSON_COUPLED_REFINEMENT.md) and [the local two-way maps](WILSON_REVERSIBLE_POSTERIOR_MAP.md). This includes the [specified representation and normalized push](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/normalization.md), actual mark bounds with their calendar and period requirements, and local window and posterior estimates for arbitrarily large periods. Work at fixed sufficiently large $B$ in physical units with $D_i$ ticks per unit and $b_i=B+\xi\log D_i$. No reconstruction or positive mass hypothesis is used here. All assertions are conditional on these analytic inputs.

Write $Q_r(x)$ for a closed physical cube of maximum radius $r$ at $x$, locating links at their starting points. For any region $S$ write
$$
                 E_U(S,f)=\mathbb E\operatorname{Var}(f\mid U_{S^c}).
$$
Fix **any** physical update radius $a>0$ and $\epsilon>0$. Let $R\ge0$, take $P\ge 100(1+R+a)$, and use the center grid
$$
               G=\{az:z\in\mathbb Z^4,\ |az|_\infty\le R+2a\}.
$$
Translation of the whole arrangement is allowed. There is a finite $C$ depending only on $a,\epsilon,B$ and the fixed history data such that for every real reading $|f|\le1$ of the **entire** fine field and every $t\ge1$,
$$
 \boxed{\displaystyle
 E_U(Q_R(0),f)\ \le\
     \exp\!\left[C\big((1+R)^4+t\big)^{1+\epsilon}\right]
                   \sum_{x\in G} E_U(Q_a(x),f) + e^{-t}.}           \tag{1}
$$
In particular the coefficient does not diverge in the fine mesh limit at fixed $R,t$. The sum involves **only a bounded neighborhood** of the larger cube. At a fixed physical size the estimate allows an arbitrarily small additive error at the price of a worsening coefficient. It gives no strictly positive uniform spectral gap.

## 2. Preparing a level at which to compare fields

We can assume $0<\epsilon\le1$. Set
$$
 X=(1+R)^4+t+X_0,\qquad \delta=\epsilon/200,\qquad
 k=\lceil 10^6/\epsilon\rceil,\qquad K=k+1.
$$
Take $X_0$ sufficiently large in the fixed data. Let $H$ be the first level with $D_H\ge X^\delta$. If absent or $H=N$, then $D_N\le X^{2\delta}$ by the one-step overshoot. The direct argument at the end applies. Otherwise choose successive windows starting at $h=H$ as follows. Use the least $j>h$ with $D_j/D_h\ge b_h^k$, or $N$ if earlier. Stop at the first resulting level $l$ with $D_l\ge X^3$, or at $N$ if earlier. Use this same sequence in every stage.

As in [the choice of windows](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#5-choice-of-scales-and-proof-of-s1), by the polylogarithmic ratio bound and the calendar, for large $X$,
$$
 \begin{gathered}
       X^\delta\le D_H\le X^{2\delta},\quad D_l\le X^{3.1},
       \quad D_j/D_h\le b_h^{k+1}, \qquad q\le C\log X,\\
       c_\delta\log X\le b_h\le C\log X .
 \end{gathered}
$$
Use radius $R_*=R+6a+1$ in [the refinement](WILSON_COUPLED_REFINEMENT.md). This permits a fixed $C_*$ in that statement. All polynomial layer widths fit, since the sum of the physical losses in (1) there is at most $C(1+\log X)^{D+2}/X^\delta$, for the fixed layer exponent $D$. This also fits the required lower side bounds. Dependence of the threshold $X_0$ on the large fixed exponents is harmless.

For $l<N$, take the two-way maps at $l$ with read radius $\eta_0=a/1000$, actual field $Y=U_l$ and input $\mathcal V=(Y,\omega)$ with independent uniforms. For $l=N$ simply use $Y=U$, no uniforms and the identity map. Set $f'=f(\Psi_N(\mathcal V))$.

## 3. A bounded number of stages

Put $A_0=Q_{R+2\eta_0}(0)$. Take two samples of $\mathcal V$ conditionally independent given the common full exterior of $A_0$. The $Y$ pair has the true marginals with identical exterior. It is independent of the pair of uniform arrays, which have independent entries, shared outside $A_0$.

Color the centers by the four coordinate parities of $z$. Write $C_i(u)$ for the union of radius-$u$ cubes of color $i$ in any one fixed order. Apply [the two-field construction](WILSON_COUPLED_REFINEMENT.md) to the $Y$ pair for each color in turn, with the new pair becoming the next input. The deterministic permissible disagreement sets are
$$
       A_i=A_{i-1}^{+\tau}\setminus C_i(5a/8),
                  \qquad \tau=a/1000,\qquad 1\le i\le16 .
$$
An empty color can be skipped with this same enlargement. The final set is empty. Indeed any remaining point has radius at most $R+2\eta_0+16\tau$ and so is within $a/2$ of a center of $G$. Once that color has been used, the point's distance to the complement of that center's core is at least $a/8>16\tau$. Subsequent enlargements cannot reintroduce it. Thus on the retained part the two final $Y$ fields are identical.

Here are uniform estimates for all intermediate marginals and for the total discarded mass. Begin with log bound $m=1$. In each of the sixteen stages take $M_H$ in (3) of the refinement to be the right side there plus $X$, and take $m$ for the following stage to be the resulting $M_l$. Each stage therefore adds at most $X^{1+10\delta}$ before multiplying by
$$
                  F=\prod_{h\ {\rm starting\ a\ window}} b_h^{200}
                    \le (C\log X)^{200} X^{3.1\cdot200/k}.
$$
Use the lower ratio of each completed window and allow the last to be shortened. By the choices in §2,
$$
              (1+16 X^{1+10\delta})F^{16}
                    \le X^{1+\epsilon/2}=M_*                        \tag{2}
$$
at large $X$. The total loss is at most $320q e^{-4X}$. The procedure is a succession of subprobability kernels, thus all older marginal upper bounds hold on the retained trajectories. To retain previous positions in a path one can always disintegrate the next extension over its input pair, without reweighting any surviving sublaw to probability one. All of this is independent of the uniforms.

Use the first uniform array while following the first branch and the second array on the second branch. At their common final $Y$, replace the uniforms inside $A_0$ by those of the other array, in sixteen groups. Assign each location to the color of any center at distance at most $a/2$, with deterministic ties. Every intermediate uniform array still has its own product law independently of the $Y$ path. Follow the second branch backwards. We have at most 48 transitions, each changing $\mathcal V$ only within
$$
                             B_i=C_i(7a/8)
$$
for the respective color $i$. Each intermediate has sublaw bounded by $e^{M_*}$ times the true auxiliary input law. There are at most three transitions per color.

On one such transition insert the conditional mean of $f'$ given the $\mathcal V$ exterior of $B_i$. The inserted readings agree pointwise and the integral of the squared change of $f'$ is at most $4 e^{M_*} E_{\mathcal V}(B_i,f')$ by the two marginal dominations. For null exterior values choose the same version. Cauchy–Schwarz on the path and the bound four on the squared change over the discarded mass give
$$
       E_{\mathcal V}(A_0,f')\le
                  288 e^{M_*}\sum_{i=1}^{16} E_{\mathcal V}(B_i,f')
                                 +640q e^{-4X}.                     \tag{3}
$$
The left side is half the original mean squared endpoint difference. This proves the estimate even for arbitrary bounded joint readings of $Y$ and the uniforms.

## 4. Transfer back to the original cubes

First suppose $f$ reads only a radius $R+5a+1$ region. By [the two-sided comparison](WILSON_BOX_PREDICTION_SANDWICH.md) with its bounded-union upper estimate,
$$
 \begin{aligned}
 E_U(Q_R(0),f)&\le E_{\mathcal V}(A_0,f')+4\eta,\\
 E_{\mathcal V}(B_i,f')&\le E_U(C_i(7a/8+2\eta_0),f)+4\eta,\\
 \eta&\le C_a(1+R)^C \exp(-c_a D_l/b_l^{80}) \qquad(l<N).
 \end{aligned}
$$
Set $\eta=0$ for $l=N$. The upper comparison for a union uses just the local reads of the whole bounding box, so only a polynomial prefactor in $1+R$ is needed. The two comparisons use the true Wilson conditional predictors and the same joint sampler. If $l<N$, $D_l\ge X^3$, so even after multiplication by $e^{M_*}$ these errors and the discard term together are below $e^{-t}$ by increasing $X_0$.

Within a color the enlarged cubes are separated by more than the plaquette diameter at the fine level, since $D_N\ge D_H$ in this case. Given their common exterior, their interiors have independent Wilson conditional laws. The product variance inequality gives
$$
           E_U(C_i(7a/8+2\eta_0),f)
              \le\sum_{x\text{ of color }i} E_U(Q_a(x),f).
$$
Here the individual updates were enlarged by monotonicity. This step is why the cost of synchronizing an entire color can be paid only once. Equations (2)–(3) now imply (1) by absorbing $X_0$ and the fixed factor in $C$.

For general $f$, keep the links in a cube containing every update, say radius $R+4a$, and a one-plaquette collar. Generate the remaining exterior by its true conditional law given that collar and an independent uniform. At fixed uniform the resulting local reading is bounded by one. The collar is unchanged under every comparison update. The plaquette factorization shows that integrating each local conditional variance in the uniform gives exactly its original value, as in [the boundary calculation](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates). This proves (1) also for global readings.

## 5. The meshes below the starting scale

If $D_N\le X^{2\delta}$, condition on the exterior of $Q_R(0)$. On its $n$ links the bare conditional density against product Haar is between $\exp(\pm C b_N n)$, by the plaquettes that meet them. Partition the links by nearest center in $G$, with distance at most $a/2$. Compare the variance to Haar, apply the product variance inequality in these groups, and compare each group energy back using the infimum over predictors from the other groups. Each comparison costs at most $\exp(C b_N n)$. After integration the individual group updates can be enlarged to the stated radius $a$. Since $n\le C(1+R)^4D_N^4$ and $b_N\le C\log X$, the resulting coefficient fits (1) without an additive error. This also handles overlapping collars on very coarse meshes.
