# Uniform variance control for overlapping plaquette readings

[One-face tails](WILSON_HOLONOMY_TAILS.md) · [Boundary comparison](WILSON_BOX_EXTENSION.md#5-fixing-the-outer-boundary-as-well) · [Squared Hellinger estimate](WILSON_BOX_SIGNALS.md#7-a-stronger-comparison-in-squared-hellinger-distance) · [Box sums](WILSON_DENSE_BOXES.md#7-sums-over-many-boxes) · [Polynomial rate](WILSON_POLYNOMIAL_BOXES.md#8-removing-the-linear-response-by-conjugation)

For an arbitrary sum of readings on individual Wilson plaquettes, a lower bound on the ordinary variance prevents cancellation from amplifying the fraction of low signed spectral weight. The plaquettes may be neighbors or share edges. At a cutoff with $n\theta=O(1)$ the low signed fraction tends to zero for sums on $o(b^{1/6})$ arbitrary faces. The proof uses a two-face action bound to handle arbitrarily concentrated readings and a mixed derivative on two opposite edges to isolate a single face.

For even periods $n\ge2b$ the [later color cancellation estimate (10)](WILSON_COLOR_CANCELLATION.md#5-overlapping-face-readings-and-separated-sums) raises the permitted count to $o(b^{4/5})$ under the stated local estimates and free gap conditions.

## 1. Result

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law on the cube of side $n\ge b$, for sufficiently large $b$. Use probability Haar, positive links with inverses on reversal, and one copy of each geometric plaquette. Write
$$
 t_f=\arccos\big(\tfrac12\operatorname{Tr} U_f\big),\qquad
 d(t)=1-\cos t,\qquad x_f=\sqrt b\,t_f .
$$
The action is $\sum_f b\,d(t_f)$. There is an absolute $c>0$ such that for **any** list of centered square-integrable real functions $u_f(x_f)$,
$$
 \boxed{\displaystyle
        \operatorname{Var}_n\!\left(\sum_f u_f(x_f)\right)
                           \ge c\sum_f\mathbb E_n|u_f(x_f)|^2.}     \tag{1}
$$
There is no restriction on the number or location of faces in (1). The functions may vary with the regulator. The proof gives existence of a uniform constant without a useful numerical value.

For the spectral application take $F=\sum_{f\in S}F_f$ in a common slab of width $w$ ticks, with positive ordinary variance. Each $F_f$ is any square-integrable reading on the four raw links of $f$. Merge terms on the same face. One may also attach trees to each individual square, as long as that summand's graph has the single square as its only independent cycle, and all used links fit in the slab. Different summands may overlap without restriction. Let $k=|S|$, $\theta\ge0$ and use the [touching reflected measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) with signed tick energy $E$. For every sufficiently large even integer $L$ with $2(4L)^{12}\le b$ and $n-2w\ge16L$, the [conjugation estimate for one box](WILSON_POLYNOMIAL_BOXES.md#8-removing-the-linear-response-by-conjugation) gives
$$
 \boxed{\displaystyle
  \frac{\nu_{F-\mathbb E_n F}(E\le\theta)}{\operatorname{Var}_n F}
                 \le \min\{1,\ C e^{8L\theta} k/L^2\}.}            \tag{13}
$$
Section 7 gives the deduction. The [refined chart](WILSON_REFINED_CHART.md) also gives (13) under $b\ge C_0(4L)^{10}$, improving the maximal-scale rate to $O(k b^{-1/5})$ at bounded $L\theta$. At maximal such $L$ with $L\theta=O(1)$ this gives $O(k b^{-1/6})$ with no spacing requirement among the faces. Only a one-box estimate enters the rate. The lower bound (1) is independent of the polynomial box comparison.

There is also a bound from the earlier fixed-box comparison. In this version take $1\ll L\le\lfloor (b/2)^{1/29}\rfloor$ integral, $n-2w\ge16L$ and $0<\alpha<1$ fixed. Then
$$
 \boxed{\displaystyle
 \frac{\nu_{F-\mathbb E_n F}(E\le\theta)}{\operatorname{Var}_n F}
     \le \min\{1,\ C_\alpha e^{8L\theta} k L^{-\alpha}\}.          \tag{2}
$$
In particular at this earlier maximal $L$ and $L\theta=O(1)$, any $k\le b^\gamma$ with fixed $0\le\gamma<1/29$ gives a variance fraction at most $b^{-1/29+\gamma+o(1)}$. These rates concern the finite ring and allow rare events normalized by their own standard deviations.

## 2. Strict room in the price of two distinct faces

Put
$$
  A(t)=d(t)+20d(t/5),\qquad B(t)=d(t)+20d(t/4),\qquad
  J(t)=d(t)+\tfrac{21}{2}d(t/5).
$$
The four elementary three-cubes containing a face have twenty distinct other faces. In each cube the sum of the angles on the five other faces is at least the angle $t$ on the target, by the [transported boundary identity](WILSON_HOLONOMY_TAILS.md#2-the-local-action-at-a-specified-angle). Their price sum is at least $5d(t/5)$. Indeed one can decrease angles to sum exactly $t$, then average pairs, since for $x+y\le\pi$ the sum $d(x)+d(y)$ cannot increase upon equalizing. In particular the price on the whole list is at least $A(t)$.

For two distinct faces $f,g$, let $\mathscr L$ be the union of their two lists, including the targets. We claim
$$
                \sum_{h\in\mathscr L}d(t_h)
                               \ge J(t_f)+J(t_g).                  \tag{3}
$$
Retain both target costs. Omit any cube containing both targets from the five-face estimates. Of the remaining five-face lists, charge each face used on both sides with weight $1/2$ on each side. All other weights are one. No face is counted twice on the same side.

If there is no common cube, each five-face list has at least one full weight. In fact two different elementary three-cubes meet in at most one square, and there are only four cubes on the opposite side. Decrease the five angles to have sum $t$, choose a full-weight angle $y$, and allow half weights on the other four angles. If $y\ge t/4$, half the unweighted bound and the remaining half of $d(y)$ give at least $3d(t/5)$. If $y\le t/4$, the cost is at least
$$
 d(y)+2d((t-y)/4)
 \ \ge\ \frac{91}{96}\,\frac{t^2}{18}
 \ \ge\ \frac{21}{8}d(t/5).
$$
Both arguments of $d$ are at most $\pi/4$, so $d(v)\ge (1-v^2/12)v^2/2\ge (91/96)v^2/2$. The weighted quadratic minimum uses $y^2+(t-y)^2/8\ge t^2/9$. Four lists suffice.

If a common cube exists it is unique. For opposite target faces, the other three cubes on each side lie in disjoint half-spaces across the separating coordinate, so all remaining weights are one. For adjacent targets use the common edge as axis 1 and take $f$ in directions $1,2$ and $g$ in directions $1,3$, both starting at zero after reflections. The remaining cubes for $f$ extend along $-3,+4,-4$, and those for $g$ along $-2,+4,-4$. The only shared squares between these lists are the two in directions $1,4$ with matching sign of the extension. Thus on either side one list has all full weights and the other two have at most one half weight.

For a list with one half weight, write $y$ for that angle after reducing the sum to $t$. The cost is at least $\tfrac12 d(y)+4d((t-y)/4)$. For $y\ge 3t/5$, the first term alone is at least $3d(t/5)$ since $\sin(3u)/\sin u=3-4\sin^2 u\ge 2.6$ for $0<u\le\pi/10$. For $y\le3t/5$, use $d(y)\ge(7/10)y^2/2$ and $d((t-y)/4)\ge(9/10)((t-y)/4)^2/2$. The quadratic lower bound is
$$
          \frac{t^2}{2(20/7+40/9)}\ge 3d(t/5).
$$
This gives at least $(5+3+3)d(t/5)$ on either side. It proves (3) in all cases, including $t=0$.

The margin we need, with $\epsilon=1/1000$, is
$$
           2(1-\epsilon)J(t)-(1+\epsilon)B(t)
                                 \ge \tfrac1{20} d(t/5).           \tag{4}
$$
Indeed $d(t/4)\le(25/16)d(t/5)$ by monotonicity of $\sin u/u$, and $d(t)\ge(52/5)d(t/5)$. The latter follows since $\sin(5u)/\sin u$ decreases up to $u=\pi/10$ by monotonicity of $v\cot v$ on $(0,\pi/2]$, and $1/\sin^2(\pi/10)=6+2\sqrt5>52/5$. Substitution gives a coefficient at least $(1-3\epsilon)52/5+21(1-\epsilon)-(1+\epsilon)125/4>1/20$.

## 3. Compactness for a reading on one face

Use $dm(x)=x^2 dx$ on $[0,\infty)$. Write $p_b$ and $p_{fg,b}$ for the single and two-face densities of the scaled angles with respect to $dm$ and its product. The dependence on $n$ is suppressed. Extend by zero outside $[0,\pi\sqrt b]$. The radial part of $b^{3/2}$ times probability Haar uses the multiplier
$$
       a_b(x)=(2/\pi)\left(\frac{\sin(x/\sqrt b)}{x/\sqrt b}\right)^2
$$
against $dm$ on that interval, with the continuous value at zero. With $t=x/\sqrt b$ and $v=y/\sqrt b$,
$$
 \begin{aligned}
 p_b(x)&\ge c\,a_b(x)e^{-(1+\epsilon)b B(t)},\\
 p_b(x)&\le C\,a_b(x)e^{-(1-\epsilon)b d(t)},\\
 p_{fg,b}(x,y)&\le C\,a_b(x)a_b(y)
                        e^{-(1-\epsilon)b[J(t)+J(v)]}\qquad (f\ne g).
 \end{aligned}                                                     \tag{5}
$$

For the first line use the [single-square lower integral](WILSON_HOLONOMY_TAILS.md#4-lower-density-for-all-group-elements) with $1+\epsilon$ in place of $33/32$. In brief, freeze the complement of four links. With exterior probability at least $1/2$ there is a completion of bounded scaled price on the target and its twenty incident neighbors by [the marked moment](WILSON_BOX_SIGNALS.md#3-upper-density). Distribute the prescribed product discrepancy in four equal angular steps. The target price is exact and the twenty other chord lengths are at most $2\sin(t/8)+O(b^{-1/2})$, also when varying three links in angular balls of radius $b^{-1/2}$ and solving for the fourth. Squaring with parameter $\epsilon$ costs at most $(1+\epsilon)bB(t)+C_\epsilon$ in total. Three ball volumes divided by the four-link normalizer upper bound $C b^{-6}$ give the required scale.

For the last line tilt by $\exp((1-\epsilon)b\sum_{h\in\mathscr L}d(t_h))$. Its expectation is uniformly bounded by the same marked moment since the list has bounded cardinality. Choose one edge of each target which does not belong to the other. At fixed remaining links the two loop products are separate Haar-preserving changes of these two edges. A single conditional edge density under the tilt is proportional to $e^{z\cdot U}$ with $|z|\le6b$. A cap at a maximum bounds the density by $C b^{3/2}$. Revealing the two edges in turn preserves this bound by conditioning, even if an interaction uses both edges. Undo the tilt using (3), then take radial densities. The single upper bound works the same way.

On every fixed compact interval or square these densities are uniformly Lipschitz for large $b$. In fact, keep the angular direction of a loop product fixed and differentiate its angle with respect to $x$. The private edge has speed $b^{-1/2}$. For the at most six incident faces of total scaled price $S_e$, the absolute action derivative is bounded by $\sqrt{12 S_e}$, since $\sin^2 t\le2d(t)$. In the density integral absorb this factor by $C\exp(S_e/2)$. The marked moment and the same conditional edge bound give a uniform derivative estimate before multiplying by $a_b$, which itself has uniformly bounded derivative on compact intervals. Haar changes to loop products have no further Jacobian. Differentiation here is at each fixed finite regulator under a smooth compact integral.

Consequently the kernels
$$
          K_{fg,b}(x,y)=
             \frac{p_{fg,b}(x,y)}{\sqrt{p_b(x)p_b(y)}}              \tag{6}
$$
are precompact in $L^2(dm\otimes dm)$ along any sequence with $b\to\infty$, using zero when a denominator vanishes. On compact squares the denominators are bounded below by (5), with a bound depending on the square, and the kernels are equicontinuous. Outside, (4)–(5) give $K_{fg,b}^2\le C e^{-c(x^2+y^2)}$, using $d(t/5)\ge 2t^2/(25\pi^2)$. This proves the claim by compact exhaustion. In particular if $u_b\sqrt{p_b}$ converges weakly to zero in $L^2(dm)$ and $v_b\sqrt{p_b}$ is bounded there, then
$$
              \mathbb E[u_b(x_f)v_b(x_g)]\longrightarrow0
                                         \qquad(f\ne g).           \tag{7}
$$
Indeed a compact family of kernels can be approximated uniformly in that norm by a finite list of finite sums of product functions.


## 4. Conditional compactness against a fixed exterior

Fix a sufficiently large but **constant** box $Q_M=[-M,M]^4$ centered at the base vertex of $f$. Freeze all links except its interior edges, meaning the edges whose three transverse coordinates are strictly interior. Denote this information by $\mathcal E$, the boundary values by $W$, and the full unscaled price in $Q_M$ by $H$, including boundary faces. Let $B_0(W)=\min H$ at this boundary. Take $\eta=1/100$ and use [the two-sided comparison (8)](WILSON_BOX_EXTENSION.md#5-fixing-the-outer-boundary-as-well) with this tolerance and a full core $Q_2$. The core tuple determines the target angle and all four three-cubes around the face fit in $Q_M$. Hence the free minimum at fixed tuple is at least $A(t_f)$, giving
$$
                   A(t_f)+B_0(W)\le(1+\eta)H.                     \tag{8}
$$
Only the fixed-size comparison is needed.

Let $p_{b,W}$ denote the conditional density of $x_f$ against $dm$, and set $Y=\exp(4\eta b B_0(W))$. Uniformly in $b,n$ we have
$$
 \begin{aligned}
 p_{b,W}(x)&\le C Y a_b(x)e^{-\lambda bA(t)},
                         & \lambda&=(1-2\eta)/(1+\eta),\\
 \sup_{0\le x\le T}|\partial_x p_{b,W}(x)|&\le C_T Y,
                         &\mathbb E Y^2&\le C .
 \end{aligned}                                                     \tag{9}
$$
For the last bound use $B_0(W)\le H$ on the actual field and the marked moment on the fixed box. For the density and its derivative use the single edge calculation of §3 in the conditional integral. A derivative contributes at most $\sqrt{12b H}$, bounded by $C_\eta e^{\eta bH}$. Detach $e^{-\eta b H}$ for integration. By (8), the remaining factor is bounded by $C_\eta e^{-\lambda b[A(t)+B_0(W)]}$. The normalized conditional product density at coefficient $\eta b$ is bounded by $C$ against scaled Haar by the edge cap argument. The ratio of the normalizers at $\eta b$ and $b$ is at most $C e^{(1+\eta)b B_0(W)}$ by [the Dirichlet bounds (15)](WILSON_BOX_SIGNALS.md#8-conditional-laws-and-separation-on-both-sides). This uses the same number of free links in both integrals. Since $1+\eta-\lambda\le4\eta$, radial integration proves (9).

The functions
$$
               \frac{p_{b,W}(x)}{Y\sqrt{p_b(x)}}
$$
are precompact in $L^2(dm)$ as $b\to\infty$, uniformly in boundary choices. Use the same compact exhaustion as in §3. The squared tail is bounded by $Ce^{-c x^2}$ since $2\lambda A(t)-(1+\epsilon)B(t)\ge c t^2$ by the coefficients in §2. Thus whenever $u_b\sqrt{p_b}\rightharpoonup0$ in $L^2(dm)$,
$$
             \|\mathbb E[u_b(x_f)\mid\mathcal E]\|_2\to0 .          \tag{10}
$$
Pair the weakly vanishing sequence with this precompact family, then use $\mathbb E Y^2\le C$. This step controls the possibility that a rare face value might become predictable from an equally rare exterior.

## 5. Local variance cannot collapse at a dominant face

Let $\mathscr G_f$ be all plaquettes containing an interior edge of the box used in §4. For a fixed finite $K\ge1$ we claim there exists $c_K>0$ such that, for all sufficiently large $b$ and $n\ge b$,
$$
 \begin{gathered}
 G=\sum_{g\in\mathscr G_f}u_g(x_g),\qquad
 \mathbb E u_g=0,\qquad
 \|u_f\|_2=1,\qquad \sum_{g\in\mathscr G_f}\|u_g\|_2^2\le K
 \\[2pt]\Longrightarrow\qquad
             \mathbb E\operatorname{Var}(G\mid\mathcal E)\ge c_K .
                                                                    \tag{11}
 \end{gathered}
$$
All norms of readings here use the ordinary law. The threshold in $b$ may depend on $K$. The number of faces in this argument is fixed because $M$ is fixed.

Suppose otherwise along a sequence with $b\to\infty$. By translations and permutations fix the base and orientation of the target. Pass to a subsequence such that $p_b$ converges uniformly on compact intervals to $p_\infty$, a positive probability density against $dm$ by (5) and the tail bound. By the lower bound in (5) the target profiles $u_f=u_b$ are bounded in $L^2(dm)$ on every compact interval, so after further extraction they converge weakly there to a common profile $u$.

### A mixed derivative isolates the target

Since $\mathbb E[b B_0(W)]$ is bounded, there is a sequence of boundary values with $b B_0(W)\le C$ and conditional variance of $G$ tending to zero. Indeed the first condition has probability at least half for a suitable $C$. Each such boundary can be gauged so every boundary link has distance $O_M(b^{-1/2})$ from identity. To see this, take a completion with $b H\le C$ and gauge by coordinate paths from a corner in the whole box. Each gauged edge loop contracts using a bounded number of square swaps, each with chord $O(b^{-1/2})$. The restriction to the boundary is the desired gauge. Changing boundary frame preserves the conditional law of the face readings by change of variables in the interior.

Choose opposite edges $e_1,e_2$ of $f$. Use an interior spanning forest rooted at the box boundary, avoiding both of these edges. This is possible since each removed link can be bypassed in a perpendicular direction outside the plane of $f$ by a three-edge detour within the deep interior. Wire the boundary, take a spanning tree of the remaining graph and undo the wiring. Set the forest to identity with boundary fixed. Denote the free edges by $e$ and write $U_e=\exp(v_e/\sqrt b)$, with $v_e\in\mathbb R^3$ in imaginary quaternion coordinates.

On **each fixed compact set** in these free variables, the normalized conditional density against product Lebesgue measure is bounded below by a positive constant for all sufficiently large $b$. The boundary is within $O_M(b^{-1/2})$ of identity, the scaled action on the compact set is bounded, and the free Haar Jacobians are at least $c b^{-3/2}$ per edge. The matching upper bound on the normalizer is [the triangular integral (6)](WILSON_BOX_SIGNALS.md#4-lower-density). Gauge invariance of the face readings allows this forest chart. Thus, denoting the conditional mean by $a_b^*$, we have
$$
                       G(v)-a_b^*\longrightarrow0
                         \quad\text{in }L^2_{\mathrm{loc}}(dv).
$$

Test against $\partial_{v_{e_1,i}}\partial_{v_{e_2,j}}\phi(v)$ for an arbitrary smooth compactly supported $\phi$ and arbitrary color coordinates $i,j$. Constants disappear. Every other face lacks at least one of the two opposite edges, so its contribution vanishes exactly by integration in the missing variable. This uses the unweighted Lebesgue integral just obtained. Individual terms are locally integrable by the same density lower bound and finite conditional second moments, choosing the boundaries on the corresponding full-measure set.

In the target contribution put $y_b(v)=\sqrt b\,\log U_f$ with the principal logarithm near identity. On compact sets it converges smoothly to $y(v)=\sum_{e\in f}\pm v_e$, omitting forest edges. In particular the coefficients at $e_1,e_2$ are signs. Replacing $v_{e_1}$ by $y_b$ is a smooth change of variables on the support of the test for large $b$, with inverses and absolute Jacobians converging uniformly there and on every fixed larger compact set in the new coordinates. Explicitly, solve for the one group factor from $U_f=\exp(y_b/\sqrt b)$ by left and right multiplication and possible inversion, then take the scaled principal log. All factors remain uniformly near identity. The images of the test supports stay in one compact set. Consequently
$$
                     u_b(|y_b(v)|)\longrightarrow u(|y(v)|)
                              \quad\text{in distributions}.
$$
Indeed in the new variables the test functions converge in $L^2$ on a fixed compact set, and the radial profiles converge weakly in $L^2$ on each three-ball by polar integration against $x^2 dx$.

The mixed derivatives of $u(|y(v)|)$ therefore vanish. Since both edge coefficients are signs, after the linear change to $y$ this says that **all** second derivatives of $y\mapsto u(|y|)$ on $\mathbb R^3$ vanish in distributions. Such a function is affine, as one sees by mollification on balls. Radial symmetry makes it constant. The constant is zero by centering. On each compact interval pass to the limit against $p_b$, and bound the omitted first moment by the square root of the tail probability from (5), using the unit norm.

### Excluding escape of variance

It follows that $u_b\sqrt{p_b}\rightharpoonup0$ in $L^2(dm)$ by local weak convergence, local uniform convergence of $\sqrt{p_b}$ and the unit norm. Thus (7) gives
$$
                           \mathbb E[u_b(x_f) G]\longrightarrow1
$$
since all other summands have bounded norms and their number is fixed. On the other hand (10) gives $\mathbb E[u_b(x_f)\mathbb E(G\mid\mathcal E)]\to0$, because $\|G\|_2$ is bounded. This contradicts $\|G-\mathbb E(G\mid\mathcal E)\|_2\to0$ by Cauchy–Schwarz. It proves (11).

## 6. All locations and the signed band

Extend the list by zero on unobserved faces. Write $w_f=\|u_f\|_2^2$ and $V_*=\sum w_f$. Each face belongs to at most a fixed $J_0$ of the neighborhoods $\mathscr G_f$, by bounded radius and degree. At least $V_*/2$ of the weight is on faces with $w_f>0$ and
$$
                       \sum_{g\in\mathscr G_f}w_g\le 2J_0 w_f .
$$
Otherwise summation on the complement of these good faces would exceed the multiplicity bound. For each good face (11) gives the conditional variance lower bound $c_{2J_0} w_f$ after expectation.

Color the good faces with a fixed number of colors so that the boxes for each color are at pairwise vertex sup distance at least three. Greedy coloring works by the fixed radius. Take a color carrying at least a fixed fraction of $V_*$. Freeze all links except the interiors of this color's boxes. Conditional on the frozen data the interiors are independent, every variable face contributes in precisely one of the chosen neighborhoods and all other terms are fixed. Each local conditional variance has the same expectation as when freezing the complement of just its own box, since its law depends only on the frozen boundary links. Total variance now gives (1).

For the spectral application center $F$ in §1 and average over vertex gauges. This is an orthogonal projection in the ordinary Wilson law, so the variance can only decrease. Each individual summand becomes a centered function $u_f(x_f)$ after subtracting its own mean. Indeed tree coordinates integrate away and conjugacy classes in $SU(2)$ are determined by the trace. In any ordinary reflected covariance at a positive free gap, the two supports are vertex-disjoint. The vertex gauges can be averaged independently on the two copies, so the covariance is unchanged by this projection.

To state the rate independently of any particular local estimate, write $C_j$ for the reflected covariance form at a free gap $j\ge1$ with other gap $n-2w-j\ge1$. Suppose each projected single-face summand satisfies $C_j(u_f)\le\delta_f w_f$. The form is positive on readings in the common slab. Its square root satisfies the triangle inequality by [the transfer formula](WILSON_BOX_SIGNALS.md#5-from-densities-to-signed-energy). Thus
$$
 C_j(F-\mathbb E_nF)
    \le \left(\sum_{f\in S}\sqrt{\delta_f w_f}\right)^2
    \le V_*\sum_{f\in S}\delta_f .
$$
The variance of the original reading is at least $c V_*$ by (1). The covariance is the integral of $e^{-jE}$ against the original centered signed-energy measure. Null rows contribute only at contact. Hence
$$
 \frac{\nu_{F-\mathbb E_n F}(E\le\theta)}{\operatorname{Var}_n F}
         \le \min\left\{1,\ c^{-1}e^{j\theta}\sum_{f\in S}\delta_f\right\}.
                                                                    \tag{12}
$$
This includes $V_*=0$, when the covariance vanishes. With $j=8L$, [the one-box estimate (19)](WILSON_BOX_SIGNALS.md#8-conditional-laws-and-separation-on-both-sides) and its separated-copy proof give $\delta_f=C_\alpha L^{-\alpha}$ by taking $\beta=\alpha/4$ and a fixed unit-radius core. Increase the constant for bounded $L$ too small for that fixed enlargement. This proves (2).

## 7. The squared rate for overlapping readings

Use the larger scale of (13). For each target $f$ take a unit-radius core containing the entire square, and reflect that core across $8L$ free ticks. The two core records are at distance at least $8L-4$. Freeze all links outside their two $L$-neighborhoods. The interiors are conditionally independent, and this exterior qualifies for [the polynomial comparison (15)](WILSON_POLYNOMIAL_BOXES.md#8-removing-the-linear-response-by-conjugation) on either single core. Indeed the one-core quantity $D_2=(1+1)^8=256$ is eventually below the required $c_0 L^2$. The conjugation argument there cancels the term linear in the Gaussian displacement before estimating the squared likelihood.

On either side the mean square of the conditional expectation of the centered reading is therefore at most $C w_f/L^2$, by Cauchy–Schwarz against the conditional likelihood minus one. Conditional independence and a second Cauchy–Schwarz give $C_{8L}(u_f)\le C w_f/L^2$. In particular no joint estimate is needed on neighboring target faces. Substituting $\delta_f=C/L^2$ in (12) proves (13).

If $V_*>0$, the same proof replaces $k$ in (13) by
$$
                    \frac{(\sum_{f\in S}\sqrt{w_f})^2}{V_*}
                      \le k
$$
by retaining the first bound on $C_j$ in §6. This allows arbitrarily many terms when their individual projected standard deviations have sufficiently small sum relative to the square root of $V_*$. The variance statement (1) itself is uniform in the number of plaquettes. The band estimates leave open dense sums with many comparable terms and arbitrary joint functions of the plaquettes.
