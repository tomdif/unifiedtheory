# A lower-action pair of stars at a flipped sym27 target

23 December 2026 AST · Explicit counterexample for review · [Route D, W27-1B](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE27_PILLAR4_SUBCRITICAL_3D_SMEARED_AND_WEIGHTED_SCORE_WARD.md) · [Route E audit, §2.1](mass_gap_swarm_20261221/route_e_redteam/AUDIT_OPENAI_VERTEX_CLOSURE_AND_WAVE27D.md) · [Single star](WILSON_SYM27_ISOLATED.md) · [Hessian certificate](WILSON_SYM27_FLIP_LOCAL.md)

**24 December.** A [larger rational patch](WILSON_SYM27_FLIP_ARRAY.md) improves the switch bound to $9.397$, and gives a volume-uniform roughness estimate at a periodic array of targets.

## 1. Local stability and the global action

Take the actual binomial sym27 map with all permutations of each offset and the normalized polar average $B_f(U)=M_f(U)/|M_f(U)|$. The target $V$ is $-1$ on one coarse link $e$ and $1$ everywhere else. Let
$$
 \mathcal S_\alpha(U)=E(U)+\alpha P(U),\qquad
 E=\sum_p(1-\Re U_p),\qquad
 P=\sum_f(1-\Re[V_f^{-1} B_f(U)]) .                                  \tag{1}
$$
These are Wilson units with the overall coefficient $b_0$ removed. Each face and each link is counted once. At the identity $\mathcal S_\alpha=2\alpha$. Consider any coarse rectangular torus with each period at least three and the fine torus of twice those periods.

**At $\alpha=18$ the identity is not a global minimum.** There are configurations of action less than $27.1$, and even less than $24$, with no vanishing polar average. The identity has action $36$. The construction already lies in a common circle in $SU(2)$. It corrects the global reading of the subcritical calculation in W27-1B. The localized Hessian at the identity can be positive at exactly this penalty. The Gaussian stiffness and the linearized white-noise calculation are unaffected. Testing the Hessian does not justify localization of the pinned integral at that identity saddle.

## 2. The two stars

Orient $e$ from $a=0$ to $b=2\hat 0$ in fine coordinates. Fix a unit imaginary quaternion $n$ and $0<c<1$, $s=\sqrt{1-c^2}$. All links are identity except the following, specified **outward** from their respective centers,
$$
 q^a_{\pm i}=c\pm s n,\qquad q^b_{\pm i}=c\mp s n,\qquad i=1,2,3 .
$$
Both longitudinal links at each center are identity. Use inverses for reversed links. No fine plaquette meets both centers. At one center the 12 pairs of a longitudinal and a transverse direction cost $12(1-c)$. For each of the three distinct pairs of transverse axes the four signs sum to $4(1-c^2)$ in cost. Thus
$$
                      E=24(2-c-c^2).                               \tag{2}
$$

No interior vertex of a block path is an all-even site. During an offset at least one coordinate is odd, and in the middle of a straight double step the longitudinal coordinate is odd. Thus a path encounters modified links only at a star endpoint. For a coarse link with one star endpoint, orient it outward. With probability $1/8$ it starts along that direction, otherwise its first direction is uniform on the six transverse signed directions. The same holds for reversed links by symmetry. Hence for an outward direction $j$ the average is
$$
                    z_j=q_j/8+(7/48)\sum_{l\ne j,-j}q_l .
$$
In a longitudinal direction this is $(1+7c)/8>0$. On the twelve transverse incident coarse links the real and imaginary parts are
$$
                        (14+34c)/48,\qquad \pm s n/8 .
$$
All other links except $e$ have average one.

On $e$ the first signed direction of each nonzero offset is also the final direction read outward from the other end. The path product is $q^a_j(q^b_j)^{-1}=(c\pm s n)^2$. Averaging the signs and including the straight path gives
$$
                M_e=\tfrac18+\tfrac78(2c^2-1)=(7c^2-3)/4 .
$$
It is strictly negative when $0<c<\sqrt{3/7}$. Then $B_e=-1$ matches the target exactly, and
$$
       P=12\left(1-\frac{14+34c}{\sqrt{(14+34c)^2+36(1-c^2)}}\right). \tag{3}
$$

For $c=3/5$ we have $M_e=-3/25$, $E=624/25$, $P=12(1-43/\sqrt{1885})$. Hence $\mathcal S_{18}<27.1$. For $c=13/20$ we have $M_e=-17/1600$, $E=1113/50$, and $P=12(1-361/\sqrt{132400})$. This gives $\mathcal S_{18}<24$. Both comparisons use squaring of positive rational expressions. In particular the second configuration beats $2\alpha$ at $\alpha=12$ and for **every larger penalty** since $P<2$. No rule for polar zeros is needed.

## 3. Consequence for the actual integral at a fixed volume

At $\alpha=18$ the second example has an open neighborhood of positive product Haar measure with action below $24$, by continuity. For any $\delta>0$ the normalized fine conditional law at this target satisfies
$$
    \Pr_{b_0}\{\mathcal S_{18}\ge24+\delta\}
                 \le C_{\rm box} e^{-b_0\delta}.
$$
This is obtained by restricting the denominator to that neighborhood. It also shows $\limsup_{b_0\to\infty}\mathbb E\Re B_e\le1/3$, since $\mathcal S_{18}\ge18(1+\Re B_e)$. The Haar-normalized pin has a constant normalizer independent of each unit mean. A choice of unit mean at zeros makes no difference to this argument.

The counterexample is independent of the box size, while the measure of the particular neighborhood can depend on it. The conclusion is a fixed-volume failure of an identity-saddle approximation in the weak-coupling limit. Neither the location of the global minimizers nor the asymptotic slope of the actual angular score follows from the local inverse Hessian. The competitor has $B_e=-1$ itself. Its existence alone does not prove nonzero limiting variance of the imaginary part of that particular link.

[Exact path replay](scripts/wilson_sym27_flip.py) · [Record](data/wilson_sym27_flip.json). The replay traverses every path and face for both examples on the coarse tori of sides three and four. The products use rational arithmetic in the basis $1,n\sqrt{1-c^2}$. The argument for general sizes is in §2.

## 4. An earlier change of the global minimum

The [integer Hessian certificate](WILSON_SYM27_FLIP_LOCAL.md) makes the discrepancy quantitative. At each of these fixed volumes there is a value
$$
                       0<\alpha_{\rm g}<12
$$
where the global minimizing value switches away from the identity, even though the identity is still a strict local minimum on a gauge slice through $\alpha=18.3$. We state this for essential minima, allowing a polar average to approach zero.

Let $\mathcal K$ be the support of the image of product Haar measure under $U\mapsto(U,B(U))$ in the compact product of the two configuration spaces. The zero sets of the polar means have measure zero since their squared norms are real analytic and not identically zero. The support includes every point of the ordinary graph with nonvanishing means. On $\mathcal K$ both $E$ and $P$ are continuous. Near flat fine fields all paths with a given offset are homotopic to the straight path and hence give the same transport at flatness. Thus the polar means are nonsingular there and a flat input gives flat $B$.

For flat $B$ take the six three-edge alternate sides of the plaquettes containing the exceptional link $e$. Their products give $B_e$ in the correct orientation. The six paths have disjoint edge sets for periods at least three. The chord triangle inequality followed by Cauchy-Schwarz gives
$$
             6(1-\Re B_e)\le3\sum_{f\ne e}(1-\Re B_f).
$$
Consequently $P\ge 2+\tfrac12\sum_{f\ne e}(1-\Re B_f)$, with equality to two requiring $B=1$. If $E=0$ and $B=1$, concatenating straight double edges gives trivial fine holonomies around all periods. The fine field is a pure gauge with constant gauge value on all retained vertices. It lies on the identity orbit for gauge transformations fixed at the retained sites.

Define
$$
        \alpha_{\rm g}=\inf_{\mathcal K,\ P<2}\frac{E}{2-P}.
$$
The second star example gives a value $<12$. By (1) of the Hessian certificate there is a neighborhood of the identity orbit where $E+18P\ge36$. In particular no minimizing sequence with ratios $<12$ can enter it. If $P$ approached two along such a sequence, then $E\to0$ and a compact limit would belong to that same orbit by the preceding paragraph. This is impossible. Compactness now gives an attained ratio at some $P<2$, and it must be positive by the flat-field bound. Here and throughout, attainment on $\mathcal K$ need not mean attainment with all polar means nonzero.

For $0<\alpha<\alpha_{\rm g}$ the unique minimizing orbit is the identity. At equality at least two distinct pin costs minimize, and for $\alpha>\alpha_{\rm g}$ the minimal action is strictly below $2\alpha$. In particular for **every** $12\le\alpha\le18.3$ the identity is locally stable and globally suboptimal. The downward jump of the slope of $\min_{\mathcal K}(E+\alpha P)$ at $\alpha_{\rm g}$ is strictly positive. This concerns the zero-temperature variational problem.

## 5. A susceptibility and a slow local dynamics

Two finite-volume consequences require no identification of the other minimizers.

**Fluctuation of the pin cost.** Let $p_*$ be the least $P$ among minimizers at $\alpha_{\rm g}$, and set $\delta=2-p_*>0$. All minimizers at $\alpha_{\rm g}$ with $P<2$ have $P\le2-\eta$ for some $\eta>0$, by the same compactness argument. Decrease $\eta$ to be at most $\delta$. For $\alpha>\alpha_{\rm g}$ every minimizer has $P\le p_*$ by comparison with a minimizer at $\alpha_{\rm g}$ of pin cost $p_*$. For a fixed coefficient $\alpha$ the Gibbs laws with weights $e^{-b_0(E+\alpha P)}$ concentrate on the minimizers in $\mathcal K$ as $b_0\to\infty$. This follows by the support definition and compactness, and holds along convergent sequences of coefficients with the limiting minimizing set.

For all sufficiently large $b_0$ choose $\alpha_{b_0}$ between $\alpha_{\rm g}/2$ and $12$ such that $\mathbb E P=2-\eta/2$, by continuity and the fixed-coefficient concentration on either side. Every subsequential limit of these coefficients is $\alpha_{\rm g}$. Any limiting law assigns probability one to $P=2$ or $P\le2-\eta$. It follows that
$$
 \liminf_{b_0\to\infty}\operatorname{Var}_{\alpha_{b_0}} P\ge\eta^2/4 .
$$
In the unnormalized integral $Z=\int e^{-b_0(E+\alpha P)}dU$ we have $\partial_\alpha^2\log Z=b_0^2\operatorname{Var}P$. This is a susceptibility in **penalty strength**. It is distinct from an angular Hessian in the target $V$.

**Poincaré obstruction at penalty 18.** Let $\lambda_{b_0}$ be the best constant in
$\lambda_{b_0}\operatorname{Var}(f)\le\mathbb E\sum_\ell|\nabla_\ell f|^2$
for the fine conditional law at the flipped target, with the usual round link metric. At this fixed volume there are $c,C>0$ with
$$
                          \lambda_{b_0}\le C e^{-c b_0}.
$$
Indeed on the forest gauge slice use two small nested balls about the identity, lifting by the smooth gauge fixing. The action is at least 36 there. On the closed annulus of a smooth cutoff it exceeds $36+2c$ for some $c>0$, by strict local minimality and compactness. Take a smaller open core where it is at most $36+c$ and the cutoff is one. The normalized mass outside the larger ball tends to one by §3. The variance, by the two-copy formula, is at least the core mass times the exterior mass. The Dirichlet integral is at most a fixed gradient bound times the annulus mass. Their ratio is $O(e^{-c b_0})$ by comparing the two integrals before normalization. This obstruction persists for tests invariant under gauge transformations fixed at the retained vertices. It does not assert smallness of the Wilson time-transfer gap, or exclude spatial mixing by an argument independent of the local Poincaré constant.
