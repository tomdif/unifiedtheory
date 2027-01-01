# A bounded gauge-invariant conditional energy for every fixed APE2 penalty

25 December 2026 AST · Proof for review · [Local defects](WILSON_APE2_DEFECTS.md) · [Previous one-defect estimate](WILSON_APE2_RESPONSE.md) · [Averaged conditional propagation](WILSON_PIN_INFORMATION.md)

## 1. Result and quantifiers

Use the four-dimensional $SU(2)$ Wilson measure at coefficient $b$ on a fine torus of even periods. From it draw the coarse links conditionally independently by the polar APE2 pin with weights $(4,1,1,1,1,1,1)/10$ and density proportional to $\exp(b\alpha\,\Re(V_f^{-1}B_f(U)))$ in $V_f$. Write $\nu_V$ for the conditional fine law. Define
$$
 \lambda_{\rm inv}(V)=\inf_f
    \frac{\mathbb E_{\nu_V}\sum_e|\nabla_e f|^2}
         {\operatorname{Var}_{\nu_V}(f)}
$$
over smooth functions invariant under **all fine vertex gauges and all flat center changes**, with nonzero variance. The metric is unit three-sphere per original fine link. This is a variational definition. The pinned generator need not preserve that subspace.

**Theorem.** For every fixed $\alpha>0$ there exist $C,K,b_0<\infty$ with the following properties. Let $b\ge b_0$ and $R=\lceil K\log b\rceil$. A pattern confined to a box of side $O(R)$ in coarse ticks, allowing an open neighborhood of its target values, forces
$$
                       \boxed{\lambda_{\rm inv}(V)\le C}             \tag{1}
$$
on every sufficiently large torus containing the box, with **arbitrary targets outside it**. The same conclusion holds for the unrestricted gap and for a log-Sobolev constant in the convention $\operatorname{Ent}(f^2)\le(2/\rho)\mathcal E(f)$, since a lower bound on $\rho$ implies the same Poincaré lower bound by expanding at constants.

For any such fixed $b$, the probability of (1) under the true coarse marginal tends to one as the number of disjoint boxes tends to infinity. There is also a joint-limit version. If $s_\alpha$ is the price $E+\alpha P$ of any local competitor in the [defect proof](WILSON_APE2_DEFECTS.md) strictly below its row threshold, then for any $\epsilon>0$ it suffices to have at least
$$
                        \exp((2s_\alpha+\epsilon)b)                  \tag{2}
$$
disjoint boxes with a fixed extra collar as $b\to\infty$. For example $2s_4<31.518$ is available. The result also holds for the conditional law given the exterior **red variables** of an enclosing tree-gauge box when the construction is strictly inside it, as described below for the variance. The gradient numerator of (1) is always taken in the ambient fine metric.

Consequently a lower bound $c b$ with fixed $c>0$ on these fiber gaps cannot hold uniformly in the targets or with high probability uniformly in arbitrarily large volumes. This statement does not rule out a smaller uniform positive lower bound at a fixed $b$. It concerns the gap of an auxiliary conditional measure. It neither bounds the Wilson transfer gap from above by zero nor disproves an estimate on an independently specified fine eigenfunction. A test function in (1) can be chosen after seeing the location of a pair of defects. The size condition (2) is much larger in some examples than the number of boxes in a fixed physical volume.

## 2. The two centers and a local estimate

In coarse coordinates use two centers $o=0$ and $o'=R\hat4$. For example take a cube of radius $4R$ about $o$ in a torus of minimum coarse period at least $10R$. Within it use $+1$ targets except for one copy of the prescribed reversals at each center. Start with exactly these targets. All action terms in the calculation, including the pins, have a bounded range independent of $b$.

Fix a tree in each fine cell $2z+\{0,1\}^4$ rooted at $2z$ and set the tree edges to identity by a gauge transformation fixed at each root. The remaining links, called red links, have product Haar as reference since the tree variables can be integrated by Haar invariance. All pin transports start and end at roots. Write $q_i=|U_i-1|^2$ on red links and use cell distance for their positions. We need only the following consequence of the positive-reference argument of [the response proof, §§2–3](WILSON_APE2_RESPONSE.md#2-local-gauge-fixing-and-a-positive-comparison). At any red link inside the cube,
$$
             \mathbb E_{\nu_V} q_i\le C/b+C e^{-c d_i},              \tag{3}
$$
where $d_i$ is distance to the two centers or to the outside of the cube, whichever is smallest. This local estimate allows arbitrary data outside.

Here are details for the truncation. In a region away from the defects use the positive prices $\psi$ from (1) of the local defect proof, including the factor $\alpha$ on the pins. Give every term a fixed finite enlargement of its support. For a set $I$ with all these terms in the positive region,
$$
    c_1\sum_{i\in I}q_i\le \sum_{\psi\text{ meeting }I}\psi
        \le C_1\sum_{i\in I\cup\partial I}q_i .                      \tag{4}
$$
One can include terms independent of $I$ in this sum. For the lower bound the path along the two cell trees through a red link is the link itself in tree gauge. It can be reduced by a bounded number of square moves, to the empty path within a cell or to a straight double between cells. The latter differs from the normalized pin transport by at most twice the weighted mean chord to its offset paths. Each offset costs two square moves. This uses $|B-S|\le2|M-S|$, also at a polar zero. Squaring and bounded overlap give the lower bound. The upper bound follows by telescoping the paths from identity. Here $\partial I$ is an exterior layer of fixed width.

Write $S_I=b\sum_I q_i$. The conditional density on $I$ and (4) give for $a=c_1/2$,
$$
         \mathbb E[\exp(a S_I-C_2 S_{\partial I})]\le C_3^{|I|}.
$$
Indeed the single-link Gaussian upper and lower integrals cost comparable $b^{-3/2}$ by the sphere volume element. Grow balls $I_0=\{i\},I_1,\ldots,I_J$ in fixed increments containing the preceding boundary, stopping while (4) still holds. For $d_i$ large take $J\asymp d_i$. Fix $\rho<1$ sufficiently close to one that $a\rho\ge C_2(1-\rho)$. Apply Hölder with weights $(1-\rho)\rho^l$ for $l<J$ and $\rho^J$ for the last ball. In the combined exponent the central coefficient is $a$, and all coefficients up to the last ball are nonnegative because a newly entered variable has been charged negatively at most once. The leftover boundary costs at most $C b(1+J)^4\rho^J$ since $q_i\le4$. As $\sum (1+l)^4\rho^l<\infty$, Jensen proves (3), enlarging constants for bounded $d_i$. The proof is uniform also with any fixed exterior red variables sufficiently far away, by using the boundary of that region in $d_i$.

## 3. Noncentral curvature with probability bounded below

Fix $s_\alpha<t<T$ using [the table](WILSON_APE2_DEFECTS.md#1-conclusion). At each center consider the fixed local cube and its plaquettes in (3) of that note. Then for some $\eta>0$ and all sufficiently large $b$,
$$
             \Pr\{\max_{p\text{ in local cube}}|\Im U_p|\ge\eta\}
                          \ge 9/10                                 \tag{5}
$$
at each center, uniformly over the allowed exterior.

To prove this take a much larger red box $I$ of radius $L$ about the same center, with $L$ large but **fixed before taking $b$ large**. Keep the total actual action of terms meeting $I$, including the local cube, and cancel all other terms in the conditional density. In tree gauge the local trial of cost $s_\alpha$ is still identity outside a fixed neighborhood. Reset the red variables to a small product neighborhood of that trial. Provided $\sum_{\partial I}q_i\le \delta$ for a sufficiently small fixed $\delta$, the cost after resetting is at most $(s_\alpha+t)/2$. Indeed terms in the fixed central region are continuous at the trial, which has no zero means. On the rest use the upper estimate in (4). The neighborhood can shrink with $L$ but has positive Haar probability independent of $b$. By (3) and Markov's inequality the probability of failing the boundary condition is bounded by $C(1+L)^4(1/b+e^{-cL})/\delta$, as the other center and the outer boundary are distant. Make this below $1/40$ by choosing $L$, then $b$. Integrating on the resetting neighborhood in the denominator now gives a bound $C_L e^{-b(t-s_\alpha)/2}$ on the remaining probability of local cost above $t$. All terms are nonnegative.

Apply [the noncentral alternative and its compactness proof](WILSON_APE2_DEFECTS.md#6-uniformity-near-central-configurations), including the exponentially small exception in the four-reversal case. This gives (5). A single-link variation in that argument is allowed in the original variables even when exterior red data are fixed because such data read only links and trees in distant cells. No claim that a perturbed tree link remains fixed on the gauge slice is needed.

## 4. Separate color rotations in the two inner boxes

Let $C_1,C_2$ now denote the red links assigned to cells of radius $R/10$ about the centers, rounding to integers. Their joint law is within $o(1)$ in total variation of a product of two measures, each invariant under **its own** simultaneous quaternion conjugation. The error is uniform over all exterior data. This statement concerns the tree coordinates.

Surround each box by a shell through radius $R/5$. The remaining variables are exterior. Let $W$ be one shell and $J_-,J_+$ its inner and outer boundary layers **outside** $W$ of the fixed interaction width. All these variables are at distance at least $c_0R$ from the centers and from the outside of the prescribed pattern. By (3) with sufficiently large $K$, with probability $1-o(1)$ the following restrictions hold for both shells:
$$
  |\log U_i|\le b^{-2/5}\ (i\in W),\qquad
  |\log U_i|\le b^{-9/20}\ (i\in J_-\cup J_+).                       \tag{6}
$$
Use the principal logarithm, $|\log U|\le(\pi/2)|U-1|$, and a union bound over $O(R^4)$ positions with $\mathbb E q_i=O(1/b)$. Conditioning on these restrictions changes the law in variation by $o(1)$.

All terms reading $W$ are positive-reference terms. On (6) they are smooth functions of log coordinates with uniformly bounded derivatives through third order, and no linear term at identity. Collect the shell variables in a real vector $x$ and the adjacent variables in $y=(y_-,y_+)$. Replacing the restricted shell integrand by its quadratic approximation against Lebesgue measure costs a uniform multiplicative factor $e^{o(1)}$. The error in the exponent is $O(b R^4 b^{-6/5})$ and the log Haar Jacobian apart from a constant is $O(R^4 b^{-4/5})$. Write the quadratic price as
$$
              x^t H x/2+x^t L y+y^t D y/2 .
$$
Here $D$ has no cross terms between the two layers, and $H$ is the restriction of the positive-reference Hessian. By (4) evaluated with all exterior variables zero and scaled down to the Hessian, $cI\le H\le C I$. Its range and the ranges of $D,L$ are bounded. In particular $H^{-1}$ has entries bounded by $C'e^{-c'\operatorname{dist}}$, by expanding in $I-H/C$ and starting at the minimum number of steps to reach each entry. Its absolute row sums are bounded by polynomial ball growth. This also proves that the Gaussian mean $-H^{-1}L y$ has maximum amplitude $O(b^{-9/20})$. Since the covariance is $b^{-1}H^{-1}$, removing the shell cutoff in this Gaussian integral changes it by a relative $o(1)$ uniformly, by the one-coordinate Gaussian tail and a union bound.

The integrated factor is therefore a constant times
$$
      \exp\big(-b\,y^t(D-L^t H^{-1}L)y/2+o(1)\big).
$$
The cross term between $y_-,y_+$ costs at most $C b R^8 e^{-c' R}$ in the exponent after adjusting $c'$, which tends to zero for our choice of $K$. Each remaining quadratic form is invariant under simultaneous conjugation of its own boundary variables, since the original positive-reference Hessian has that symmetry. This reasoning applies separately to both shells. All terms untouched by integration lie wholly on one of the three remaining regions. The inner regions have only central targets, and all cutoff events on their boundary layers are invariant. The restricted marginal, after removing one uniform factor $e^{o(1)}$, thus factorizes with the two independent symmetries asserted above. Normalization and removal of the high-probability restrictions prove the variation claim. No assertion on the number of exterior variables is necessary.

## 5. A gauge-invariant comparison with bounded gradient cost

By (5), in each of the two product factors of §4 there is a fixed choice of a fine plaquette $p$ or $p'$ near its respective center for which the expected squared imaginary length is at least $\delta>0$. Indeed sum the squares over the fixed local cube. The plaquette choices may vary with the box and $b$, but $\delta$ is uniform. We construct a function detecting their relative color, using a bounded-energy average of paths across the separating region.

Write $o,o'$ in fine coordinates for the moment, so $o'-o=2R\hat4$. Choose a large fixed integer $l$ and fixed paths of length $O(l+1)$ from the base of $p$ to $o+l\hat4$ and from $o'-l\hat4$ to the base of $p'$, lying in the respective inner regions. Write $H_1,H_2$ for their transports. Use paths $\Gamma$ between these inner ends as follows. Put $m=2R-2l$ and take $u,v$ independent uniform in $[0,1]$. At successive heights $k=0,\ldots,m$ the transverse displacements in directions 1 and 2 are
$$
   \big(\lfloor u\,d_k\rfloor,\lfloor v\,d_k\rfloor\big),
                       \qquad d_k=\min(k,m-k).
$$
Move to the next displacements at height $k$, in order of axis, then advance one in direction 4. Call the transport $H_\Gamma$. Take
$$
  f(U)=\mathbb E_\Gamma
      \big[\Im U_p\cdot\operatorname{Ad}_{H_1 H_\Gamma H_2}\Im U_{p'}\big].
                                                                         \tag{7}
$$
The expectation is a finite convex combination. Under vertex gauges the two vectors in the dot product rotate together. Flat center changes leave the two plaquettes unchanged and the adjoint transport unchanged. The function is smooth and bounded by one.

**Energy.** A derivative on an occurrence of an edge in a path or a plaquette costs at most two in operator norm for the quaternion expressions in (7). If $m_e$ counts occurrences averaged over paths, $\sum_e|\nabla_e f|^2\le4\sum_e m_e^2$. The two fixed ends have bounded total length. At height $k$ the middle part uses at most three edges. Any specified edge can occur only if the starting displacement at this height is within one in both coordinates of its transverse position. Its probability is at most $C/(1+d_k)^2$ by the independent uniforms. Hence the sum of squared probabilities at height $k$ is at most $3 C/(1+d_k)^2$, counting each advancing edge at its initial height. Sum over $k$. This gives a **constant** bound independent of $R$. Using a single long transport would cost order $R$ in this calculation.

**Variance.** In tree coordinates replace $H_\Gamma$ by identity to form the auxiliary variable
$$
       f_0=(\operatorname{Ad}_{H_1^{-1}}\Im U_p)
                         \cdot(\operatorname{Ad}_{H_2}\Im U_{p'}).
$$
Under the product law of §4 the two factors are independent isotropic vectors. Their means vanish and each second moment matrix is the identity times one third of its squared length expectation. Thus $\operatorname{Var}f_0\ge\delta^2/3$ there and $\operatorname{Var}_{\nu_V} f_0\ge\delta^2/3-o(1)$. We use the tree coordinates only for this comparison. The gradient bound was computed directly on (7).

A middle edge at height $k$ is at distance at least $c(l+d_k)-C$ in coarse units from the centers and outer boundary. For tree edges the chord is zero. For red edges apply (3) and Cauchy–Schwarz. The adjoint change from inserting each link is at most twice its chord to identity. Telescoping gives
$$
               \mathbb E_{\nu_V}|f-f_0|
                        \le C(R/\sqrt b+e^{-c l}).
$$
Here $C$ is independent of $l$. Since both variables are bounded by one, the difference in variances is at most four times the right side. Choose $l$ large once, then $b$ large, to obtain a fixed positive variance. This proves (1) for the exact pattern. With exterior red variables fixed well outside the experiment, all variance estimates hold for (7) on that conditional law too.

## 6. Positive probability and arbitrarily large boxes

Let $N\le C R^4$ count the prescribed coarse links. Allow each target to differ from its pattern by chord at most $r=(1+b\alpha N)^{-1}$. The conditional log weight changes by at most one uniformly in $U$, since pin centers have unit length. The density ratio after normalization is between $e^{-2}$ and $e^2$. Thus (7) still has variance bounded below by comparison of the infima of $\mathbb E(f-a)^2$ over constants $a$, with the same pointwise gradient bound. One may apply any coarse vertex gauge to the pattern, extending it arbitrarily to the fine lattice. Equivariance and the absence of restrictions outside the experiment give the same conclusion. All bounds on laws disregard the polar zero sets, which are null for the original Haar measure and its positive bounded tilts.

At fixed $b$ the probability that a specified such box succeeds, given **any** original fine field, is at least $(c r^3 e^{-2b\alpha})^N$ by the sphere cap volume and the normalized independent pins. These events in disjoint sets of coarse links are independent given that field. This proves the fixed-$b$ assertion, without a mixing assumption.

For (2) use a better bound on typical exterior data. Take disjoint fine boxes enclosing all reads of the prescribed records with at least a fixed extra collar. Separate the boxes so that no plaquette meets two sets of free links. Expose all fine links except those internal to each box. The remaining fillings are conditionally independent. Call an exterior good for a box if a choice of vertex frames makes **all fixed links of mixed plaquettes** within $b^{-1/6}$ of identity. This property depends only on the exposed links. Here mixed plaquettes have both free and fixed links.

The probability of a bad exterior tends to zero uniformly in the periods. To see this, the mean Wilson price per fine site is $O(\log b/b)$ at large $b$. Indeed the partition integral for $e^{-bE}$ is at least $e^{-C V_{\rm fine}\log b}$ by requiring every link within $b^{-1/2}$ of identity, and $b\mathbb E E\le-\log Z$ by nonnegative divergence from product Haar. Use translation invariance for the sum of the six faces. In an enlarged box of $O(R^4)$ fine sites all plaquette chords are at most $b^{-1/4}$ except with probability $O(R^4\log b/\sqrt b)$. In this event choose frames by fixed ordered coordinate paths in the box. Every elementary edge in that frame differs from identity by at most $C R^2 b^{-1/4}$ by commuting the paths through squares, which is below $b^{-1/6}$ eventually. This proves the claim about the exterior by existence of frames. They can be selected using the exposed data only, for example by a countable dense list with open tolerances.

On a good exterior, in those frames restrict the internal fine links to chord balls of radius $b^{-2}$ about two translated copies of the fixed trial and identity elsewhere. The Haar cost is at most $O(R^4\log b)=o(b)$ in negative log probability. All mixed plaquettes are well away from the trials and contribute $O(R^4 b^{-1/3})=o(1)$ to $E$. The internal plaquette sum and prescribed pin sum for targets within $r$ of the pattern have
$$
                     E_{\rm touched}+\alpha P_{\rm prescribed}
                           \le 2s_\alpha+o(1).
$$
Indeed the two fixed trials have nonvanishing means, and elsewhere use the path chord bound near identity. Normalization of each pin with the price convention (1) of the local note costs an integral at most one. The same is true of the fine conditional normalizer using only touched plaquettes. Integrating over the target caps costs another $O(R^4\log b)$ in negative log probability. The probability of success per good box, conditional on exposed fine links, is therefore at least $\exp[-(2s_\alpha+o(1))b]$. The dependence on the selected frames only rotates the admissible target sets.

By Markov's inequality at least half the boxes are good with probability tending to one. Conditional independence across fillings and fresh pin draws now proves (2). No independence of the exposed frames or of the good-exterior events was used.

## 7. Interpretation

This is an obstruction to a particular scale of lower bounds for a **single** conditional law. Taking the supremum over coarse targets or assuming their usual large-volume samples have gaps of order $b$ will not work with this kernel. Even at the same $b$, the conditional law can have a gap of order one while spatial transmission through its long middle remains very small. The proof uses that distinction to construct the comparison observable itself. The [two-ended criterion](WILSON_PIN_INFORMATION.md) still requires transmission estimates over long regions and a proof of decay of the terminal correlations. No failure of that criterion has been inferred.
