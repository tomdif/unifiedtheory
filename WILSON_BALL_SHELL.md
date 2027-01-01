# Small balls, gauge symmetry and conditional shell updates for Wilson diffusion

24 December 2026 AST · Proof for review · [First ball test](WILSON_BALL_GAP.md) · [Exact verifier](scripts/wilson_ball_shell.py) · [Integer trial profiles](data/wilson_shell_profiles.json) · [Checked constants](data/wilson_ball_shell.json)

## 1. What the proposed tests would establish

Consider the four-dimensional probability law proportional to $\exp(b\sum_p\operatorname{Re}U_{\partial p})$ relative to product Haar on unit quaternions, with real part equal to half the trace. We use the unit $S^3$ metric. Let $\Gamma$ denote the gap of the nonnegative reversible diffusion $L=\sum_i L_i$, $L_i=\nabla_i^*\nabla_i$, restricted to gauge-invariant scalars on a periodic four-torus. Write $\gamma$ for the physical transfer gap per tick. We sharpen the diffusion test in [the earlier ball argument](WILSON_BALL_GAP.md) in three ways.

* Keep the relative signs of the plaquette Hessians, and use two differentiated gauge identities to recover positive mixed derivatives.
* Use integer sites for centers and finite trial profiles. Every patch for a given radius then has the same shape. The smallest test below uses 160 variable links.
* Allow a shell diffusion for macroscopic stochastic time, or an exact conditional heat-bath sweep, using a spectral inequality with a multiplication potential.

Write $B_z$ for the links with midpoints at distance **strictly less** than $R$ from the lattice site $z$. Assume all periods exceed $4R+8$. Given an exterior, use the conditional Wilson measure on $B_z$, including all incident plaquettes. A local scalar test with value $\lambda$ means
$$
       \sum_{i\in B_z}\|\nabla_i F\|^2\ \ge\ \lambda\operatorname{Var}F.       \tag{1}
$$
Test all smooth real $F$ invariant under gauge transformations at vertices having every incident link in $B_z$. All local norms include the conditional probability. There is a second test (8) with value $\lambda^\#$, on the same class of functions, with a different quadratic form.

At $b=2.30$, a lower bound **strictly above** the indicated entry in **either** column at just **one** radius, for all exteriors, suffices for a volume-independent positive $\Gamma$ and $\gamma$.

| $R$ | Variable links | Scalar (1) | Weighted test (8) |
|---:|---:|---:|---:|
| 1.6 | 160 | 9.570967 | 8.486142 |
| 2.1 | 416 | 6.415806 | 5.503301 |
| 2.6 | 920 | 5.016149 | 4.074089 |
| 3.1 | 1,848 | 3.613993 | 2.904907 |
| 3.6 | 3,264 | 2.934870 | 2.272392 |
| 4 | 4,832 | 2.476493 | 1.893798 |
| 4.3 | 6,864 | 2.135149 | 1.607966 |
| 5 | 11,992 | 1.675486 | 1.239596 |
| 6 | 25,232 | 1.211849 | 0.872610 |

These are sufficient thresholds, rounded up. **None of the local hypotheses at 2.30 has been verified.** The first four radii use the geometry explored in [Gemini Route F Wave 38](mass_gap_swarm_20261221/route_f_formal_comp/WAVE38_PILLAR4_LEAN1907_BALL_GAP_AND_SHELL_HEALING_LAB.md). Radii 3.6 and 4.3 match the 3,264 and 6,864 links of [Wave 39](mass_gap_swarm_20261221/route_f_formal_comp/WAVE39_PILLAR4_LEAN1943_BALL36_AND_PINNED_FIBER_LAB.md). Decay fits for a few readings cannot give the needed lower bound on every mode. At 3.1 the reported rates also differ substantially between flat, thermal and frustrated exteriors. Section 6 gives conditional results allowing some exteriors to fail.

## 2. Localization

Write $x_i$ for the midpoint of link $i$, counting one orientation per link. Use numbers $a_{zi}$ depending on $x_i-z$ and its axis, positive inside the ball and zero outside. Require symmetry under signed coordinate permutations acting simultaneously on displacements and axes. Set
$$
 N=\sum_z{\bf1}_{i\in B_z},\quad B=\sum_z a_{zi},\quad D=\sum_z a_{zi}^2,\quad
 \sigma=\frac{B^2}{ND},\qquad
 \delta_{ij}=1-\frac1D\sum_z a_{zi}a_{zj}.
$$
The first three sums are independent of $i$ by translation and the symmetry of the finite stencil, even with unequal periods. In particular $|B_z|=4N$ in link count. The overlap loss $\delta_{ij}$ is nonnegative and is zero on the diagonal. Let $A$ be its value at two consecutive sides of a plaquette and $O$ at opposite sides. We require $0\le O\le 2A$, checked for both profiles below.

For smooth invariant $f$ put $v_i=\nabla_i f$, $Y_{ij}=\nabla_i\nabla_j f$ for $i\ne j$, $E=\sum_i\|v_i\|^2$, $L_z=\sum_i a_{zi}L_i$. Let $S$ be minus the log density. Integration by parts in the two distinct links gives the exact identity
$$
 \|Lf\|^2=\frac1D\sum_z\|L_z f\|^2+
    \sum_{i\ne j}\delta_{ij}\|Y_{ij}\|^2+
    \sum_{i\ne j}\delta_{ij}\mathbb E\langle v_i,(\operatorname{Hess}_{ij}S)v_j\rangle .   \tag{2}
$$
Both sums are **ordered**. In fact the last two summands come from expanding $\langle L_i f,L_j f\rangle$ and using that distinct link derivatives commute. A lower bound $\|Lf\|^2\ge c E$ for all such $f$ gives $\Gamma\ge c$ for $c>0$, by applying it to invariant eigenfunctions. The finite product is compact, the diffusion is elliptic and constants are the full kernel.

## 3. Signed plaquette estimate

The last term of (2) is bounded below by $-b(12A+2O) E$. The separate row bound would cost $b(12A+6O) E$.

To prove this, first take adjacent weight 1 and opposite weight 2. Write one oriented face product as $P=q_1q_2q_3q_4=\cos\theta+I\sin\theta$ where $I$ is a unit imaginary quaternion. A variation at $q_i$ is $h_i q_i$ with $h_i$ imaginary, including the change of variable for an inverse traversal. Put $u_i=\operatorname{Ad}_{q_1\cdots q_{i-1}}h_i$. Each frame change is an isometry. For $i<j$ the mixed entry divided by $b$ is
$$
 -\operatorname{Re}(u_i u_j P)
   = \cos\theta\, u_i\cdot u_j+\sin\theta\, I\cdot(u_i\times u_j).
$$
Add to the resulting **ordered** quadratic form the correction
$$
       C_p=2\left(\sum_{i=1}^3 u_i\cdot u_{i+1}
                          +u_4\cdot\operatorname{Ad}_{P}u_1\right).
$$
The corrected form is at least $-2\sum_{i=1}^4|u_i|^2$. Here are the two diagonalizations, with $k=0,1,2,3$.

* On the axis $I$ the eigenvalues are $2(1+\cos\theta)\cos(k\pi/2)+2\cos\theta(-1)^k$, all at least $-2$.
* On the orthogonal plane identify $I\times$ with multiplication by $\mathrm i$. The mixed entry is $\operatorname{Re}(\bar u_i e^{-\mathrm i\theta} u_j)$. Extend by $u_{i+4}=e^{2\mathrm i\theta}u_i$. This gives the conjugate coefficient at a wrap, including the opposite pair. The unitary shift has angles $\phi=\theta/2+k\pi/2$. On that mode the eigenvalue is
$$
        2\cos(\phi-\theta)+2\cos\phi+2(-1)^k
        =4\cos(\theta/2)\cos(k\pi/2)+2(-1)^k\ge-2 .
$$
For example the opposite block is twice the twisted two-step shift with factor $e^{-\mathrm i\theta}$. It is self-adjoint and already includes both orientations.

At a vertex $x$ write $r_i$ for the variations at its eight links in outward left-multiplication coordinates. At each corner the adjacent dot product in $C_p/2$ is $-r_i\cdot r_j$ since the incoming link is reversed. The term with $\operatorname{Ad}_{P}$ makes this true at the initial corner as well. Summing all corrections at this vertex gives
$$
   \sum_{\mu=1}^4|r_{+\mu}+r_{-\mu}|^2-\Big|\sum_{i\ni x}r_i\Big|^2
                       \ \le\ 2\sum_{i\ni x}|r_i|^2 .
$$
The four sides per face count each link six times over the lattice. The correction costs at most four times the squared norm per link, by the two endpoints. This proves a cost of $12+4=16$ at weights $(1,2)$. For weights $(1,0)$ the elementary norm bound costs 12. Combine with coefficients $O/2$ and $A-O/2$, respectively, and restore $b$. The argument uses the full collection of faces with equal $b$.

There is also an immediate improvement to the continuous-center, all-exterior diffusion test. For $a=(1-|x|^2/R^2)_+$ in four dimensions, [the translation bound](WILSON_BALL_GAP.md#3-averaging-the-balls) gives $A\le R^{-2}$ and $\sigma=2/3$. For orthogonal displacements $h,k$ of length $1/\sqrt2$, expand the squared norm of $(T_h-1)(T_k-1)a$, where $T$ is translation. Radial symmetry gives $4D(2A-O)\ge0$. Thus $\lambda>24b/R^2$ suffices with continuous centers, even before the next step.

## 4. A gain from the gauge identities

Suppose $d_{ij}\ge0$ of the coefficient of each $\|Y_{ij}\|^2$ remains available. The array can be ordered. Assume the same displacement and axis symmetries as for $\delta$. The following bound is useful for $d=\delta$ and for the coefficients left after paying for an exterior update.

Use a fixed orthonormal imaginary quaternion basis at vertex $x$. For each incident link $i$, let $X_i^a$ be infinitesimal left multiplication in outward orientation. Gauge invariance gives $\sum_{j\ni x}X_j^b f=0$. Differentiate by $X_i^a$. In these coordinates write $Z_{ij}$ for the skew part, in the color indices, of $Y_{ij}^{ab}=X_i^a X_j^b f$. The distinct-link derivatives commute, so $Z_{ji}=-Z_{ij}$. With $s_i=\sum_{j\ni x,j\ne i}Z_{ij}$ one has
$$
      s_i^{ab}=-[X_i^a,X_i^b]f/2,\qquad |s_i|^2=2|v_i|^2 .
$$
The bracket of two orthogonal frame fields is twice the third up to sign, on the unit sphere. Use Frobenius norms. Since $\sum s_i=0$, expanding the squared deviations from $(s_i-s_j)/8$ gives
$$
      \sum_{i\ne j\text{ at }x}|Y_{ij}|^2
      \ \ge\ \sum_{i\ne j\text{ at }x}|Z_{ij}|^2
      \ \ge\ \frac{2}{8}\sum_i |s_i|^2.
$$
Summing vertices counts each incident ordered pair once and each $|v_i|^2$ twice. Thus the incident terms alone give at least $E$ at unit price.

A second step uses some of the other terms. For fixed $i$ and an incident spoke $j\ne i$, let $y$ be the endpoint of $j$ away from $i$. Use an outward frame there, and any fixed invariant frame for $i$. The gauge identity at $y$ differentiated in $i$ gives $\sum_{\ell\ni y}Y_{i\ell}=0$ in these frames. The norm of $Y_{ij}$ is unchanged. The seven links $\ell\ne j$ here do not touch $i$. When collecting this estimate over the spokes around $i$, one such link may be shared by two endpoints exactly when it is the opposite side of a face containing $i$. Indeed the neighbors of the same endpoint of $i$ have the same parity, and the only unit-distance pairs between the two sets of neighbors have equal perpendicular displacement. Set $m_\ell=2$ for such a shared link, and 1 otherwise. Then
$$
 \sum_{\ell\ni y,\ell\ne j}\frac{d_{i\ell}}{m_\ell}|Y_{i\ell}|^2
    \ \ge\ H_{ij}|Y_{ij}|^2,\qquad
 H_{ij}=\left(\sum_{\ell\ni y,\ell\ne j}\frac{m_\ell}{d_{i\ell}}\right)^{-1}.  \tag{3}
$$
Use zero if any denominator vanishes. This is weighted Cauchy–Schwarz. There is no double use of an ordered resource. Therefore
$$
       \sum_{i\ne j}d_{ij}\|Y_{ij}\|^2\ge W(d) E,\qquad
       W(d)=\min_{i,j\text{ incident},\ i\ne j}(d_{ij}+H_{ij}).       \tag{4}
$$
Only two types occur in the minimum, perpendicular and collinear spokes.

For reference, take $i$ on axis 0. Encode another link by its axis 0 or 1 followed by the absolute doubled midpoint displacement, sorting unused axes. In the perpendicular case the sum in (3) has keys $(0;0002),(0;2002),(1;1300),(1;1102)$ with respective coefficients $2,1,1,4$. In the collinear case the keys are $(0;4000),(1;3100)$ with coefficients $1,6$. The collinear spoke itself has key $(0;2000)$, distinct from the opposite side of a face.

## 5. Two local inequalities

Let $g_z$ be the indicator that (1) holds at the specified $\lambda>0$. It is a function of the exterior through the shell $J_z$ of links with midpoint distance in $[R,R+1]$. Measurability follows by testing a countable dense set of smooth functions averaged over the interior gauge group. For $h\ge0$ put
$$
       c_{zi}={\bf1}_{i\in B_z}(2h a_{zi}-h^2).
$$
For every $z$ one has
$$
             \|L_z f\|^2\ge\lambda\sum_i c_{zi}\mathbb E[g_z |v_i|^2].               \tag{5}
$$
Indeed, subtract $\lambda h g_z(f-\mathbb E_{B_z} f)$ from $L_z f$ in a squared norm, with $\mathbb E_{B_z}$ averaging the ball given its exterior. The cross term uses conditional integration by parts. The subtracted vector's squared norm is bounded by $\lambda h^2\sum_{i\in B_z}\mathbb E[g_z|v_i|^2]$ by (1). The restriction of $f$ has precisely the required interior gauge invariance, or more.

When every boundary is good use $h=B/N$. Summing gives $(2hB-h^2N)/D=\sigma$. Put
$$
                       F_b=b(12A+2O).                                      \tag{6}
$$
Combining (2), (4), (5) gives
$$
                   \boxed{\Gamma\ge\sigma\lambda-F_b+W(\delta).}             \tag{7}
$$
At a nonpositive right-hand side we assert only the trivial bound.

Alternatively, the weighted test for a good exterior at value $\lambda^\#$ is
$$
 \|L_z F\|^2+\sum_{i<j,\ i,j\in B_z}(a_{zi}-a_{zj})^2\|Y_{ij}(F)\|^2
          \ \ge\ \lambda^\#\sum_{i\in B_z}a_{zi}^2\|\nabla_i F\|^2.           \tag{8}
$$
This is the conditional weighted Hodge Laplacian form on one-forms $w_i=a_{zi}\nabla_i F$. In fact $d^*w=L_z F$, the within-link exterior derivatives vanish, and each cross derivative in $dw$ is the displayed difference times $Y_{ij}$. It suffices to test that class of forms. The left side stays nonnegative at every bad exterior. Summing over $z$, the mixed squares used by (8) leave exactly
$$
            \frac1D\sum_z\sum_{i\in B_z,\ j\notin B_z} a_{zi}^2\|Y_{ij}\|^2      \tag{9}
$$
from (2), since $\sum_z(a_{zi}-a_{zj})^2=2D\delta_{ij}$. Consequently $\Gamma\ge\lambda^\#-F_b$ if every exterior passes (8). In this expression use the profile for (8). A scalar decay fit does not certify (8).

One can interpolate if on every ball (1) holds and the Hodge Laplacian on the orthogonal complement of exact forms in the interior-gauge-invariant one-forms has lower bound $\kappa\in[0,\lambda]$. On the invariant exact forms it has lower bound $\lambda$, by averaging the scalar primitive over the gauge group. For the exact projection of $w$, pairing against $dF$ and using Cauchy–Schwarz jointly over all balls and all configurations gives squared norm at least $B^2 E/N$ after summing. The total one-form squared norm is $DE$. This gives $\Gamma\ge\kappa+\sigma(\lambda-\kappa)-F_b$.

## 6. Shell estimates

Fix all links outside a set $J$. Write $L_J=\sum_{j\in J}L_j$ on that conditional space and $g$ for a good-event indicator there. All estimates below apply componentwise to real vector values.

**Diffusion.** Let $P=\exp(-T L_J)$ and $q>0$. There is a pointwise multiplication lower bound in quadratic-form order
$$
      L_J+qg\ \succeq\ m_T(q,Pg),\qquad
      m_T(q,p)=-\frac1T\log(1-p+p\, e^{-Tq}).                       \tag{10}
$$
To see this, set $w=e^{-Tqg}$. For the symmetric kernel measure, the inequality $2v(x)v(y)\le v(x)^2w(y)/w(x)+v(y)^2w(x)/w(y)$ gives $P\preceq (Pw)/w$ as multiplication on the right. Taking the operator logarithm preserves the order. In detail add $\epsilon I$ on both sides and integrate the reversed resolvent inequalities using $\log t=\int_0^\infty((1+s)^{-1}-(t+s)^{-1})\,ds$. Let $\epsilon\downarrow0$ on the form domain of $L_J$ by the spectral theorem. The right multiplier is bounded above and away from zero. Now $\log w=-Tqg$, proving (10). This reasoning works with any bounded potential $qg$ by keeping $Pw$ inside the log.

**Exact sweep.** Let $P$ now be one sweep of the single-link conditional heat baths on $J$ in a fixed order or its reverse with equal probability. A mixture of such pairs also works. Let $Q_j$ be identity minus the one-link conditional expectation. We have
$$
          I-P\preceq 2\sum_{j\in J}Q_j\preceq \tfrac23 L_J.
$$
For the first inequality set $u_0=v$ and successively apply the orthogonal projections $I-Q_j$ to get $u_k$ with final value $u_n$. Write $D_v=\langle v,v-u_n\rangle=\langle v,(I-P)v\rangle$ for real $v$ and this paired order. Telescope and apply Cauchy–Schwarz to the increments, each in the range of the corresponding $Q_j$. This gives
$$
 D_v^2\le\sum_j\|Q_j v\|^2\,(\|v\|^2-\|u_n\|^2)\le 2D_v\sum_j\|Q_j v\|^2.
$$
The second inequality uses [the tilted unit-sphere gap of 3](WILSON_STAPLE_WALL.md) for every conditional link. If $Pg\ge p$ almost everywhere, then
$$
 L_J+qg\succeq mI\quad\text{whenever}\quad
     0\le m<r=3/2,\qquad m(r+q-m)\le r q p.                        \tag{11}
$$
Use the same symmetric kernel inequality with $w=(r-m+qg)^{-1}$. The hypotheses give $rPw\le r[(1-p)/(r-m)+p/(r+q-m)]\le1$. Thus $rP\preceq1/w$ and (11) follows.

**Applying these inequalities.** Take $J=J_z$ with everything else frozen, including the ball. In the weighted test (8) let $g_z$ indicate its success. Keep only $j\in J_z$ in (9). Applying (10) or (11) in each exterior fiber to $v_i$ with $q=\lambda^\#$ gives
$$
                         \Gamma\ge m-F_b,                          \tag{12}
$$
where $m=m_T(q,p)$ or a value from (11) if $P_zg_z\ge p$ almost everywhere. For (10) it suffices that for each $i$ the weighted average $\sum_z a_{zi}^2 P_zg_z/D$ be at least $p$ almost everywhere. Indeed $m_T(q,p)$ is increasing and convex in $p$. The variable $U_i$ is fixed during each contributing update.

For the scalar test use $c_{zi}^{+}=\max(c_{zi},0)$ and $c_{zi}^-=\min(c_{zi},0)$ from (5). Put
$$
 C_\pm=\frac{\sum_z c_{zi}^\pm}{D},\qquad
 D_{ij}^{\rm shell}=\frac1D\sum_{z:j\in J_z}c_{zi}^{+}.
$$
Choose $K>0$ so that $d_{ij}=\delta_{ij}-D_{ij}^{\rm shell}/K\ge0$ for every ordered pair. In (5) bound the negative part by using $g_z\le1$. Spend $D_{ij}^{\rm shell}/K$ of the mixed derivative coefficient in (2) for the shell. The resulting positive part and shell energy are
$$
 \sum_{z,i:c_{zi}^+>0}\frac{c_{zi}^+}{DK}
       \langle v_i,(L_{J_z}+K\lambda g_z)v_i\rangle .
$$
Take $q=K\lambda$ in (10) or (11) and use (4) on the rest. This proves
$$
                  \boxed{\Gamma\ge\frac{C_+}{K}m+C_-\lambda-F_b+W(d).}          \tag{13}
$$
Here $g_z$ indicates success of (1). For diffusion with $C_+>0$ the weaker input
$$
               \sum_z c_{zi}^+ (P_zg_z)(U)\ge p D C_+\quad
               \text{for each }i\text{ and almost every }U                     \tag{14}
$$
suffices, by the same convexity. The sweep examples use a bound at every center and almost every initial configuration.

## 7. Numerical implications and how to replay them

The profiles in [the input](data/wilson_shell_profiles.json) are indexed by $10R$. Each row has the absolute doubled axial displacement and the three sorted absolute doubled transverse displacements of a midpoint from its center, followed by the integer weight for (1) and that for (8). These are trial vectors inspired by a discrete Poisson solve for (7) and a lowest Dirichlet mode for (8). The proof uses the integers directly and requires no claim of optimality. Use $h=105000$ in (13). In (7) keep $h=B/N$.

Run **python3 -B scripts/wilson_ball_shell.py** with NumPy. The verifier sums integer overlaps for every relative midpoint type up to distance $2R+1$ using both possible orientations of the second axis up to symmetry. Beyond that distance the shell charge vanishes. For $K$ it rounds the largest of $D_{ij}^{\rm shell}/\delta_{ij}$ up to the next $10^{-8}$ grid point, allowing equality, and checks nonnegativity of every remaining coefficient. All packed array indices and integer dot products have explicit size bounds. Division and comparisons use rational arithmetic. The output fields with suffixes 'up' and 'down' are in units of $10^{-8}$.

The following are separate sufficient examples at $b=2.30$. A diffusion step uses $T=1/2$ in (10), with no discretization. A sweep uses (11). The local entry is $\lambda$ for (1), or $\lambda^\#$ for (8). Each row gives a conditional implication under the indicated success bound $p$ in §6.

| $R$ | Test | Local | Shell | $p$ | $\Gamma$ at least | $\gamma$ at least |
|---:|:---:|---:|:---|---:|---:|---:|
| 3.1 | (1) | 4.5 | Diffusion | .95 | .27716 | .26233 |
| 3.6 | (1) | 4 | Diffusion | .90 | .26363 | .25626 |
| 4 | (1) | 3 | Diffusion | .90 | .02137 | .07696 |
| 4.3 | (1) | 3 | Diffusion | .90 | .30627 | .27483 |
| 5 | (1) | 2 | Diffusion | .90 | .03036 | .09134 |
| 5 | (1) | 2 | Sweep | .95 | .04945 | .11558 |
| 5 | (1) | 3 | Diffusion | .90 | .66576 | .39129 |
| 6 | (1) | 1.5 | Sweep | .90 | .02019 | .07485 |
| 3.1 | (8) | 4 | Diffusion | .90 | .10703 | .16771 |
| 4 | (8) | 3 | Diffusion | .90 | .50870 | .34671 |
| 6 | (8) | 1.5 | Sweep | .90 | .15304 | .19864 |

For (10), bound $e^{-x}$ above by the reciprocal of the degree 24 Taylor sum for $e^x$, then round $1-p+p e^{-x}$ up to $w$ on the grid. Bound $-\log w$ below by 25 terms of $2\operatorname{arctanh}((1-w)/(1+w))$. For (11) use a grid search on the increasing branch. For the transfer column apply [the scalar contour estimate on long rings](WILSON_BALL_GAP.md#2-a-local-operator-for-the-heat-bath) to a verified positive lower bound $G$ on $\Gamma$,
$$
             \gamma\ge\sqrt{\frac{G}{G+t}}\operatorname{arcosh}
                                    \left(1+\frac{t}{3b}\right),\qquad t>0 .
$$
Try $t=1,\ldots,9$ and bound the hyperbolic cosine from above by a Taylor sum and a geometric remainder. This proves the rates on each spatial torus with the given minimum periods and the corresponding exponential decay of fixed smooth invariant readings in periodic local limits. The [Lean file](UnifiedTheory/Audit/WilsonBallShell.lean) checks selected algebraic steps. The operator arguments and the geometric enumeration are separate from those checks.

## 8. Boundary caveat

[Route D Wave 44 §2.1](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE44_ECOVER_CLOSED_FORM_03220_AND_BALL_GAP.md) raises a relevant concern about a smooth shell near half-integer Chern–Simons number. A large barrier between interior configurations can be missed by fits to a few observables. There are also limits to the proposed obstruction. A smooth-field curvature calculation does not establish that the actual compact, constrained Wilson shell measure is a strictly convex Gaussian or give its gauge-invariant concentration. A path through a continuum instanton does not bound all lattice paths or the Gibbs conductance. And a low success probability at a single center does not contradict the average in (14). One would have to control a positive-measure set of initial configurations with many relevant centers failing. Conversely, a small Gibbs probability of bad exteriors alone leaves open concentration of $|v_i|^2$ there. The hypotheses above retain that distinction.

All statements here concern a fixed lattice spacing. A continuum solution still needs a nontrivial construction and lower bounds in physical units along a cutoff-removal trajectory.
