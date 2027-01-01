# Two uniform tests for the coarse score on a periodic lattice

23 December 2026 · Proofs for review · [Route D, Wave 22](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE22_PILLAR4_TWO_LEVEL_SCORE_HESSIAN_RG_CONTRACTION.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. Two bounds

Use one oriented variable per unoriented edge, probability Haar and the unit round metric on $SU(2)=S^3$. Let $\Phi$ be the negative log of any smooth strictly positive gauge invariant density. Write
$$
 g_e=\nabla_e\Phi,\qquad A_{ef}=\operatorname{Hess}_{ef}\Phi,\qquad
 S_e(V)=\sum_{f\ne e}\|A_{ef}(V)\|,\qquad
 S_e^*=\sum_{f\ne e}\sup_V\|A_{ef}(V)\|
$$
with operator norm. Thus the diagonal Bakry–Émery block in Wave 22 is $2I+A_{ee}$. The uniform one-link number is $\ell_e=\inf_{V_{\setminus e}}\lambda_1(e;V_{\setminus e})$ for the conditional weighted round Laplacian. The diagonal Bochner lower bound is always at most $\ell_e$ by integration against one-link eigenfunctions. Hence $\Lambda_e$ of Wave 22 equals $\ell_e$.

**Local bound.** On a simple graph, for an edge in no triangle, at *every* configuration,
$$
     S_e^*\ge S_e(V)\ge 3\max\{\|A_{ee}(V)\|,|g_e(V)|\}.               \tag{1}
$$
The 3 is sharp. On a simple graph allowing triangles the same conclusion holds with 2. For a hypercubic periodic lattice with all periods at least three it suffices that the period **in the direction of $e$** be at least four to use 3. The $3^4$ test in Wave 22 still has triangles. Period two can give parallel edges and requires separate counting.

**One-link bound.** On a rectangular periodic lattice of any dimension at least two with periods at least three, suppose in addition that the density has the transverse lattice reflections through $e$ and the center symmetries multiplying all links crossing any one coordinate cut by $-1$. Then
$$
              \exists\,V_{\setminus e}\quad
              \mathbb E(V_e\mid V_{\setminus e})=0\in\mathbb R^4,
              \qquad \ell_e\le 3 .                                     \tag{2}
$$
This includes even periods. It also applies on the $3^4$ test. No mixing, small-coupling assumption, or infinite-volume limit is used.

In particular for a uniform Wave 22 row ratio at most $\theta<1$ on boxes of minimum period four, we need
$$
       \sup_V\max\{\|A_{ee}(V)\|,|g_e(V)|\}\le\theta
                \qquad\text{for every }e.                               \tag{3}
$$
For the version with just the **uniform diagonal curvature** in the denominator, $\inf_V\lambda_{\min}(2I+A_{ee})\le2$ by integrating the trace of the link Hessian against Haar at fixed exterior. Hence the right hand side of (3) becomes $2\theta/3$. In particular a negative eigenvalue $-a$ of $A_{ee}$ at a frustrated link forces $3a\le\theta(2-a)$ for this version, so $a<1/2$. Even the pointwise comparison at a flat configuration with $A_{ee}=hI$, $h\ge0$, requires $3h<2+h$, hence $h<1$. These necessary conditions concern the chosen row test. Failure of that test gives no upper bound on the physical mass gap.

## 2. Current balance with the derivative of the gauge action

For a vertex $z$ let $K^z(\xi)$ be the infinitesimal gauge action at $z$, with generator $\xi$. On incident links the maps $T_f^z:\xi\mapsto K^z_f(\xi)$ are isometries and on other links they vanish. Differentiate the **first** Ward identity $\sum_f\langle g_f,K_f^z\rangle=0$ in just the $e$ variable in a unit direction $u$. Set $J_f=A_{fe}u$. Since a component of the gauge action depends only on its own link,
$$
       \sum_{f\ni z}\langle J_f,T_f^z\xi\rangle
                =-\langle g_e,\nabla_u K^z_e(\xi)\rangle .              \tag{4}
$$
This method keeps mixed directions and does not use stationarity.

Let $x,y$ be the initial and final vertices of $e$. At each separately identify $\xi$ by $T_e^z\xi=t$ in the tangent space of $e$. In left trivialization the source field is right invariant and the target field left invariant. Their covariant derivatives in direction $u$ are $-[u,t]/2$ and $[u,t]/2$ respectively, by the bi-invariant metric. In imaginary unit quaternions $[u,t]/2=u\times t$. Put $C u=g_e\times u$. Thus if $B_x,B_y$ are the respective sums of $|J_f|$ over the two incident stars with $e$ removed,
$$
 B_x\ge|A_{ee}u-Cu|,\qquad B_y\ge|A_{ee}u+Cu|,
 \qquad B_x+B_y\ge2\max\{|A_{ee}u|,|Cu|\}.                            \tag{5}
$$
The two stars are disjoint. This proves the factor two on taking the supremum over $u$, since $\|C\|=|g_e|$.

At every other vertex the right side of (4) vanishes. Suppose $e$ is in no triangle. The other endpoints of the edges counted in $B_x+B_y$ are all distinct. Each such endpoint must balance a current of magnitude $|J_f|$ by links outside those two stars and $e$. Summing these inequalities charges each remaining link at most twice. Thus
$$
       S_e(V)\ge\sum_{f\ne e}|J_f|\ge\tfrac32(B_x+B_y).
$$
This proves (1). For a single plaquette action $1-\operatorname{Re} V_p$ at the identity the three mixed blocks have norm one and the diagonal is $I$. At $\operatorname{Re}V_p=0$ the three mixed blocks still have norm one (two tangent three-planes in four dimensions intersect), and $|g_e|=1$. A length-three cycle gives the corresponding equalities with two. For the circle, $C=0$ and the diagonal Hessian part of this proof is unchanged.

## 3. One-link centering on both odd and even tori

The following argument uses only continuity for the mean. Write $e=(0,\mu)$. Suppose the mean never vanishes, so that normalizing it gives a continuous map
$$
           F:(S^3)^{E\setminus\{e\}}\longrightarrow S^3 .
$$
It transforms as a link under gauge transformations, reflections preserving that oriented link, and center cuts. All follow by a change of variables in the one-link integral. Let $d_f\in\mathbb Z$ be its degree as a function of $V_f$ with all other exterior links fixed. It is independent of the fixed links by path connectedness.

Take the coordinate cut of the $\mu$-links starting at $x_\mu=0$. Denote the other edges in that cut by $D$. Set $V_f=q$ for $f\in D$ and set all remaining exterior variables to 1. The resulting $S^3\to S^3$ map is odd by the cut symmetry at $e$. Its degree is odd. Its degree is also $\sum_{f\in D}d_f$, by pulling back the degree-three cohomology generator, since degree three on the product is freely generated by the individual factors. For the odd-degree assertion one may descend to $\mathbb{RP}^3$. The induced map fixes the nonzero degree-one mod-two class (a path from $q$ to $-q$ still has antipodal endpoints), hence also its nonzero cube. The integer degrees of the map and its quotient agree by the oriented double covering. We obtain
$$
                         \sum_{f\in D}d_f=1\pmod 2 .                   \tag{6}
$$

Under simultaneous transverse reflection the nonfixed edges of $D$ occur in pairs of equal degree. The fixed edges other than $e$ have at least one transverse coordinate $s=L/2$ of even period $L$. We show each such edge has **even** degree. This step avoids assuming all transverse periods odd.

Choose that transverse direction, fix all its positively oriented links at $a=\exp(i\pi/(2L))$ and all remaining exterior variables except $V_f=q$ at 1. Reflect just $s\mapsto-s$, multiply the transverse links crossing the seam from $L-1$ to 0 by $-1$, and perform the gauge transformation $r_s=a^{-2s}$, $0\le s<L$, acting by $V_{zw}\mapsto r_z V_{zw} r_w^{-1}$. The original transverse links are restored since
$$
       r_s a^{-1} r_{s+1}^{-1}=a\quad(s<L-1),\qquad
       -r_{L-1}a^{-1}r_0^{-1}=a .
$$
Here $a^{2L}=-1$. All other fixed exterior variables are restored, and $e$ is unchanged since $r_0=1$. At $f$, $r_{L/2}=-i$, so the resulting map $F_f$ satisfies
$$
                       F_f(q)=F_f(i q i^{-1}).
$$
The involution preserves orientation and fixes a circle. In the smooth case a regular value outside the image of that circle has paired preimages, hence even degree. For continuity alone one can approximate in $\mathbb R^4$, average over the involution and renormalize. The new map is homotopic to the old by uniform approximation. This proves the parity assertion. All contributions in (6) now sum to zero mod two, a contradiction.

At the resulting centered exterior use the four ambient coordinate functions in the Rayleigh inequality and sum. The total variance is 1 and the sum of their squared gradient norms is 3 pointwise. This proves (2). In fact equality in that particular comparison would force all coordinates to satisfy $-L q_j=3q_j$, so the density at that exterior would be uniform. For the circle version the same degree argument uses $S^1$ with commutative conjugation and the last parity step does **not** follow. We use (2) only for $SU(2)$.

The symmetries required here hold for Wilson input and the disjoint straight block with the normalized radial pins of Wave 22. A transverse reflection lifts to the fine lattice. A coarse center cut lifts to a fine center cut at a corresponding inner layer, which leaves every plaquette unchanged and negates exactly the crossing straight paths. The same argument works for reflection-equivariant path averages whose paths differ from those straight paths by contractible detours. A zero set of a polar projection may be ignored when it is a null set under the fine integral. The proof of (2) only needs the symmetries of the exact resulting density.

## 4. A sufficient bound using the row at a common background

On triangle-free simple graphs the local calculation also gives a positive result. It applies without the reflection and cut symmetries in (2).

**Proposition.** Suppose $S_e(V)\le 2.37$ for all $V$ at a link $e$ in no triangle. Then $\ell_e\ge 2.371$ with the same unit round normalization. In particular at the coarse level it suffices to have
$$
                  \sup_{e,V}\sum_{f\ne e}\|A_{ef}(V)\|\le 2.37         \tag{7}
$$
and a uniform exponential moment of these rows to get exponential decay, as proved in §5. The supremum in (7) is taken after summation. One may also retain the signs using (14) below.

**Proof.** Fix the exterior and denote the one-link potential by $\phi$. Write $A=\nabla^2\phi$, $g=\nabla\phi$, $Cu=g\times u$ in a left frame. In (5) one can take the operator norm at each star separately, since the sum of operator norms on its edges is fixed. The two endpoint operators are transposes. The bound on the other edges by half the sum on both stars still holds with operator norms, by (4) at every outer vertex, taking the norm of the one distinguished edge there. Hence
$$
       \|A+C\|=\|A-C\|\le a=0.79,\qquad
       |Au|^2+|Cu|^2\le a^2 |u|^2 .                                   \tag{8}
$$
In particular $v=|g|^2\le a^2$. With one axis along $g$ and the other two perpendicular, the three diagonal entries of $A$ have absolute values bounded by $a,\sqrt{a^2-v},\sqrt{a^2-v}$. By Cauchy–Schwarz,
$$
      V=-\tfrac12\Delta\phi,\qquad V^2\le B^2-\tfrac32 v,\quad B=3a/2. \tag{9}
$$
Here and just in this proof $V$ denotes a scalar potential.

Conjugate the weighted negative generator to Haar by multiplication by a constant times $e^{-\phi/2}$. Its quadratic form is that of $-\Delta+V+v/4$. To bound the second eigenvalue from below by $l=2.371$, by min-max it suffices to work on the codimension-one space orthogonal to the *Haar* constants. On this space $-\Delta\ge 8-5P$, where $P$ is the orthogonal projection onto degree-one spherical harmonics ($S^3$ eigenvalues $n(n+2)$). Set $D=8-l$, $\eta=0.37$ and $R=D+V+v/4>0$. The desired form inequality $R\ge5P$ follows from $5\|P R^{-1} P\|\le1$ by applying Cauchy–Schwarz with $R^{1/2}$, even when the latter norm is taken on the whole space.

We have the pointwise upper bound
$$
            R^{-1}\le\frac{D-V-\eta v}{D^2-B^2}.                       \tag{10}
$$
Indeed multiply through, use (9), and the surplus in the numerator product is at least
$v(3/2+(D-B)/4-\eta(D+B+a^2/4))\ge0$.

To evaluate (10) on any unit real first harmonic $Y$, take latitude $t\in[-\pi/2,\pi/2]$ with $Y=2\sin t$. The latitude law is $2\cos^2t\,dt/\pi$. For the two averages against $Y^2$ we may average $\phi$ over the rotations fixing that axis and also over $t\mapsto-t$. The $V$ average is preserved and the $v$ average can only decrease by Jensen. Let $p(t)$ be the derivative of the resulting even potential. It vanishes at $0,\pi/2$ and $|p'|\le a$ along the meridians by (8). Thus $|p(t)|\le a m(t)$ with $m(t)=\min(t,\pi/2-t)$ on the positive half. Integration by parts gives
$$
 \begin{aligned}
  \int(-V-\eta v)Y^2
   &\le \frac{16}{\pi}\int_0^{\pi/2}
       \big[-p(t)\sin t\cos^3t-\eta p(t)^2\sin^2t\cos^2t\big]\,dt\\
   &\le \frac{2a}{\pi}-\eta a^2\left(\frac{\pi^2}{48}+\frac18\right).
                                                                         \tag{11}
 \end{aligned}
$$
For the second line the integrand is maximized on the allowed interval at $p=-a m(t)$ because $2\eta a<1$ and $m(t)\le\pi/2-t\le\cot t$. The first integral with $m$ uses $(\cos^4t)'=-4\sin t\cos^3t$ and the second uses $\sin^2t\cos^2t=(1-\cos4t)/8$, splitting at $\pi/4$. The reality restriction on $Y$ is harmless for a real multiplication operator.

Finally
$$
        D^2-B^2-5\left[D+2a/\pi-\eta a^2(\pi^2/48+1/8)\right]
                                   >0.0019                              \tag{12}
$$
already with $\pi$ replaced throughout by $3.14$. Equations (10)–(12) prove the claim. The estimate uses the full pair of skew corrections in (8). The weaker direct comparison by $V\ge-B$ would give only $3-B$.

## 5. Weighted inverse for a signed matrix

Here is the precise exponential estimate used with (7). Let $d$ be a metric on links. Assume there are constants $R_0,r_0>0$ uniform in volume with
$$
      \sup_{V,e}\sum_{f\ne e}\|A_{ef}(V)\|e^{r_0d(e,f)}\le R_0.          \tag{13}
$$
Allow any measurable lower bound $l_e(V_{\setminus e})$ on the one-link spectral gap, constant in its own link. Suppose the following block matrix obeys
$$
     \mathcal M(V)=\operatorname{diag}(l_e(V_{\setminus e}) I)
                        +(A_{ef}(V))_{e\ne f}\ \succeq\ \delta I
             \qquad \text{uniformly in }V,\quad \delta>0 .               \tag{14}
$$
Here the second summand has zero diagonal. Under (7) one may take $\delta=0.001$ and $l_e=2.371$ by the preceding proposition and the symmetric row bound. More generally (14) keeps the signs and the shared background. Positive modes of the mixed part do not need an absolute-value estimate at zero weight.

Let $u$ solve $(-L)u=G-\mathbb E G$ for the smooth coarse Glauber diffusion with unit round principal part and stationary density $e^{-\Phi}$. On a finite connected compact product the centered solution exists. Write $X_e=\nabla_e u$ and $w_e>0$ for fixed numbers with $|\log w_e-\log w_f|\le r d(e,f)$. Pair the differentiated equation with $w_e^2 X_e$, integrate, and sum. The own-link term is $\int w_e^2(L_e u)^2\ge\int w_e^2 l_e |X_e|^2$ by disintegration. Each other link contributes a nonnegative mixed square plus $\int w_e^2\langle X_e,A_{ef}X_f\rangle$. In terms of $w_e X_e$, the symmetrized mixed matrix has precisely the multiplier $\cosh(\log w_e-\log w_f)$. Its difference from the original matrix has norm bounded by
$$
            \omega(r)=\sup_{V,e}\sum_{f\ne e}
              \|A_{ef}(V)\|(\cosh(r d(e,f))-1).
$$
For $0\le r\le r_0$ this is at most $r R_0/r_0$ by convexity. It follows that
$$
 \begin{aligned}
    \|w\nabla u\|_{L^2}&\le
                    \frac{\|w\nabla G\|_{L^2}}{\delta-\omega(r)},\\
    |\operatorname{Cov}(F,G)|&\le
           \frac{\|w^{-1}\nabla F\|_{L^2}\,\|w\nabla G\|_{L^2}}
                       {\delta-\omega(r)}                             \tag{15}
 \end{aligned}
$$
for $\omega(r)<\delta$. Use $w_e=\exp(r\,d(e,\operatorname{supp}G))$ for local coarse observables. No coarse reflection positivity is required.

For the two-level application, assume uniform conditional exponential decay as in Wave 22 with fixed local pin supports and bounded pin vectors. The score formulas there imply (13) for a smaller exponent, and exponentially decreasing link gradients for fine conditional expectations, away from the corresponding fine supports. In (15) use distance to the coarse image of the support of the second fine observable, decreasing $r$ strictly below the decay exponent in coarse units. The triangle inequality and polynomial growth of metric balls bound the two weighted norms by a constant times $e^{-r d(\text{supports})}$ in product, allowing constants depending on the finite supports. Add the fine conditional covariance by total covariance. For straight doubling in time the coarse separation is at least half the fine separation minus a fixed support correction. On each fixed spatial rectangle one may take all bounded slice observables, pass to infinite time and use the positive bare transfer spectral theorem. Support-dependent prefactors do not affect the exponential rate. The resulting lower gap in lattice ticks is uniform if the input rates and $\delta$ are uniform. This is a sufficient criterion. Establishing (7) or (14) and the fine conditional hypothesis along an appropriate trajectory is open.

## 6. What the split sign measures

The [Wave 22 code](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave22_score_hessian_rg.py) uses, for an estimated signed scalar entry in two halves, the quantity
$$
                 T=\tfrac12\{\operatorname{sgn}(X)Y+
                                  \operatorname{sgn}(Y)X\}.
$$
Even for independent identically distributed unbiased $X,Y$ with mean $h$, this has expectation $h\,\mathbb E\operatorname{sgn}(X)$, generally **below** $|h|$. With no ties it loses $2|h|$ times the probability of choosing the wrong sign. At a zero entry it removes the positive absolute-noise floor in this ideal model. For instance $X=3,-1$ with equal probabilities gives mean 1 but expected $T=0$. Sharing the empirical centering and using consecutive segments of one chain give additional dependencies. No variance estimate for the bias follows from the score identity.

In the [stored record](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave22_score_hessian_rg.json), at $b=1.50$ the 18-entry absolute shell is $0.43415$ whereas the split sign sum over all 323 neighbors is $0.35649$. At $1.75$ they are $1.14813$ and $0.92971$. An estimated absolute shell has its own upward noise bias. The true full norm must be at least the true absolute shell. The quoted $16.5$ ratio of two split sums is therefore a diagnostic with potentially different sign loss in the two models.

At the identity with cubic symmetry, write $h$ for the diagonal scalar action Hessian and $j$ for the scalar mixed entry at either axial continuation of $e$ in the same positive direction. Global conjugation makes each color block scalar. In period three two such edges go to the unique common neighbor. In (5) discard them and balance just the remaining stars. The cost of the other endpoint edges is at least $2|h-j|$, and those edges still have distinct outer vertices, supplying the factor $3/2$. Thus
$$
             S_e(I)\ge 2|j|+3|h-j|\ge 3h-j\quad (L=3).                 \tag{16}
$$
This formula explicitly subtracts the short wrapping current. It permits a high precision linear estimate on the actual small box.

## 7. Independent seeds and linear tests

[Replay program](scripts/wilson_score_replay.py) · [Chain data](data/wilson_score_replay.json)

These numerical checks reuse the straight-pair heat bath of Route D with new seeds. Each row uses 15 independent pseudorandom streams, cold starts, 300 warmup pairs of heat bath and overrelaxation and 1800 measurements spaced by two such pairs. The coupling of the pins is $4b$. Standard errors below are from between-chain variation, conditional on the training signs when used. This leaves finite warmup, pseudorandomness and implementation errors uncontrolled. The code stores the SHA-256 digest of the source it imported for provenance.

At each central background the imaginary means vanish exactly by global conjugation. I use zero, without estimating a sample mean. At the identity I average over translations and signed hypercubic orbits. I project the Fourier matrices on both sides onto the complement of the vector $1-e^{-ip_\mu}$ (identity at zero momentum), using the sign convention of the code. This preserves the exact Hessian by (4). The JSON includes estimates before the projection and their raw divergence residuals. In the column headed *held out*, signs are fixed by the first five chains and the resulting linear functional of the signed entries is measured on the ten others. At the population values any such choice measures at most the absolute row sum. The sample values themselves have no guaranteed inequality.

| Coarse side | $b$ | $h$ | Linear Ward lower test (16) or $3h$ | Held out |
|---:|---:|---:|---:|---:|
| 3 | 1.50 | $0.15096\pm0.00131$ | $0.45249\pm0.00358$ | $0.4702\pm0.0218$ |
| 3 | 1.75 | $0.40340\pm0.00082$ | $1.20427\pm0.00242$ | $1.3241\pm0.0227$ |
| 4 | 1.50 | $0.15165\pm0.00045$ | $0.45496\pm0.00134$ | $0.4462\pm0.0220$ |
| 4 | 1.75 | $0.40141\pm0.00065$ | $1.20424\pm0.00195$ | $1.3692\pm0.0189$ |
| 4 | 1.85 | $0.61594\pm0.00060$ | $1.84783\pm0.00181$ | $2.2248\pm0.0392$ |

For a single flipped link on the $4^4$ coarse lattice, denote its scalar action block by $-aI$. At $1.75$ the result is $a=0.4880\pm0.0290$, so the sign of $4a-2$ is unresolved. At $1.85$ it is $a=0.9935\pm0.0310$, giving $4a-2=1.9738\pm0.1241$. This is evidence against curvature diagonal dominance at the latter point by (1). It is close to the separate $a=1$ obstruction for the one-link version. The flat tests and the flip tests do not establish a global contraction range. They also do not establish a phase transition.

For a connected circle $2I$ in the diagonal curvature formula is replaced by 0. A zero action Hessian at a particular field can give a zero denominator, so one cannot infer a numeric ratio there. The full disconnected group $O(2)$ also needs treatment of jumps between components. Continuous round diffusion alone preserves the determinant sign.

### Verification scope

The [Lean file](UnifiedTheory/Audit/WilsonScoreWard.lean) and [axiom check](scripts/CheckWilsonScoreWard.lean) cover finite deductions, including the incidence count, parity contradiction given the degree data, coordinate test, scalar trace and inverse bounds and compression margin. The group geometry, centering argument supplying the degree data, spectral theory and integration remain mathematical arguments for review.

## 8. The two-site periods of Wave 23

[Wave 23, §2.3](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE23_PILLAR4_STR2_STR4_ANALYTIC_PROOF_AND_CROSSOVER.md) uses straight-four on $8^4\to2^4$. The two positive links in the same direction along a two-site circle are distinct variables on parallel edges. Even imposing gauge, reflection and center invariance, the factor in (1) can fall to 1. For example on $2^4$ take the sum over the length-two coordinate circles of
$$
             1-\big(\operatorname{Re}(V_e V_{\bar e})\big)^2 ,
$$
where $\bar e$ is the *other* positive link of the circle. At identity every diagonal action block is $2I$ and the only nonzero off-diagonal block in that row is $2I$ at the parallel partner. This counterexample is to a proposed geometric inequality for arbitrary actions. It does not identify the straight-four density.

Here are valid replacements on short periods. In (8) one always has $\|A+C\|\le S_e$ by a single endpoint in (4), provided the graph has no self-loops. On a simple graph the two endpoint stars give $\|A+C\|\le S_e/2$ even in the presence of triangles. Repeat (9)–(12) with the following entries. Each row gives a separate sufficient implication from the stated **uniform upper bound** $S$ to $\ell_e\ge l>S$.

| Geometry | $S$ | $a$ | $l$ | $\eta$ | Lower bound on surplus in (10) per $v$ | Lower bound on margin in (12) |
|---|---:|---:|---:|---:|---:|---:|
| Loopless, allowing parallel edges | 1.550 | 1.550 | 1.551 | 0.269 | 0.009 | 0.070 |
| Simple, allowing triangles | 2.100 | 1.050 | 2.101 | 0.330 | 0.023 | 0.079 |
| Simple and triangle-free | 2.370 | 0.790 | 2.371 | 0.370 | 0.032 | 0.0019 |

The entries follow by substitution with $D=8-l$, $B=3a/2$, $2\eta a<1$ and $\pi\ge3.14$. The stronger observation for any geometry is that a separate bound $\sup_V\|A+C\|\le0.79$ still gives $\ell_e\ge2.371$, so one may retain $2.37$ as a target for the row if that additional estimate can be proved. The parity proof in §3 also works with periods two if the reflection acts on the two positive bonds as separate variables, interchanging them and reversing orientation in a reflected direction. In particular the constant background $a$ there still goes to $a^{-1}$ on the reflected axis and the seam computation is unchanged.

A small $3h$ on a triangle-free box is a **lower** test, and on a two-site period even the lower test requires correction. A held-out sign functional at any volume also tests from below. The small values in Wave 23 give no certified upper margin such as a factor of eight, even at identity. At fixed coupling increasing the straight-path length can reduce the coarse response by leaving more of the problem with the fine conditional law. The latter must be estimated in the same construction.
