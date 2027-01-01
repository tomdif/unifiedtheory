# Persistent stars and a local way to bypass sparse rough regions

23 December 2026 · Research proof for review · [Route D, Wave 20 §2](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE20_SELF_CONTAINED_UV_FLOW_AND_MASK_REENTRY.md) · [Pin energy](WILSON_SYM27_NOISE.md) · [Mask construction](WILSON_SYM27_MASKED.md) · [Regular one-loop flow](WILSON_SYM27_ONE_LOOP.md)

## 1. The distinction between a large loop and a block

A single nonzero plaquette in a two-dimensional square can account for the holonomy of its perimeter with no area factor. By itself this does not construct a persistent defect in a four-dimensional history of sym27 polar means. The 27-offset rule averages paths that can leave the square. In four dimensions the other plaquette orientations and the cube identities also matter.

Below we give an exact persistent example for the genuine rule, and a restriction on persistent small-price examples. We then change an **auxiliary** part of the blocking prescription solely on rough inputs. For the new rule we prove an estimate of the following kind with any fixed $0<\epsilon<1$. Call a site marked if a based face chord exceeds a chosen threshold $\tau>0$. With one sufficiently large but fixed group size $L=2^a$ there is a finite $C_L$ such that
$$
       |D(V)|\le \epsilon |D(U)|+
          \frac{C_L}{\tau^2}\left(
                \sum_{p:\ {\rm base}(p)\notin D(U)} |U_p-1|^2
                          +\sum_{\rm group\ pins}|Z_e-1|^2\right).     \tag{1}
$$
Here $U$ is the fine input, $V$ the final output, $Z_e$ the pin error using the new prescription, and **only neighborhoods of selected output marks** are needed on the right. The full statement below includes subsets, a counting estimate for repeated steps, and an estimate on sparse histories that are continued purely by noise. All statements before this change use the original rule.

The change leaves the action of the underlying Wilson measure untouched because the output kernels are normalized. It also leaves the regular stationary recursions and their Taylor coefficients unchanged whenever the shifts are zero on the regular input neighborhood. It may change the actual distribution of the blocked fields, the rough-sector stationary minimizers, and the treatment of large deviations. No invariance of those quantities under the change is assumed.

## 2. What happens to one star

Use the infinite lattice or a torus large enough to avoid wrapping within the example, with center at the origin, which is a retained vertex at every step. All links except the eight incident to that vertex are identity. Write $q_a$ for each incident link oriented **outward** in a signed coordinate direction $a$, $q_{\bar a}$ for its opposite, and
$$
  m=\tfrac18\sum_a q_a,\qquad
  x_i=(q_{+i}+q_{-i})/2,\qquad y_i=(q_{+i}-q_{-i})/2 .
$$
These are ordinary four-dimensional real vectors, with $x_i\cdot y_i=0$ and $|x_i|^2+|y_i|^2=1$.

Every nonincident coarse path avoids the origin. Indeed each transverse displacement is at most one and the undisplaced transverse coordinates are even. To hit zero all the latter must be zero. In the longitudinal coordinate a path between successive even sites can meet zero only if an endpoint coordinate is zero. An incident path directed outward encounters exactly one star link at its start. With probability $1/8$ there is no offset and that link is $q_a$. In every other case the first offset is uniform among the six transverse directions by sign and axis symmetry. This also describes the reversed paths for the negative incident directions. Hence the exact unnormalized averages are
$$
      z_a=\tfrac18 q_a+\tfrac7{48}\sum_{b\ne a,\bar a}q_b,\qquad
      z_{\pm i}=(7m-x_i)/6\ \pm y_i/8.                               \tag{2}
$$
The output is again a star, with $q'_a=z_a/|z_a|$ when nonzero. The prescribed convention at a zero is the straight path.

If $q_{-i}=-q_{+i}$ for each $i$ then $m=x_i=0$ and $z_a=q_a/8$. Thus the star is a fixed point, with no singular polar normalization. These choices include four arbitrary, possibly noncommuting, unit quaternions for the positive directions. Another family has $q_{+i}=q_{-i}$ with $\sum_i q_{+i}=0$, in which case $z_a=-q_a/6$ and the flip of all eight signs is a gauge transformation. These are genuine four-dimensional stationary histories of the deterministic **blocking map**. We make no claim of stationarity for the full variational action.

The only affected plaquettes correspond to the 24 pairs of nonopposite directions. Their total Wilson price in units of $b$ is
$$
      S_{\rm star}=\sum_{\{a,b\},\ b\ne\bar a}(1-q_a\cdot q_b)
          =32(1-|m|^2)-\sum_i(1-q_{+i}\cdot q_{-i})
          \ge24-32|m|^2 .                                            \tag{3}
$$
In particular the first family has price 24 and the second 32, independent of the number of successive noiseless steps. For a depth $j$ periodic example take fine sides $2^j$ times fixed final sides at least six.

There is a uniform escape test. Since $|z_a-7m/6|\le1/6$, if $t=|m|>1/7$ every output direction makes angle at most $\arcsin(1/(7t))$ to $m$. Hence
$$
             |m'|\ge \sqrt{1-(7t)^{-2}} .
$$
Let $t_*=\sqrt{(1-\sqrt{1-4/49})/2}$. The right side is strictly bigger than $t$ for $t_*<t\le1/2$, and iteration from any such $t$ reaches $1/2$ in finite time. On $t\ge1/2$ use the variance identity. The symmetric linear averaging matrix of (2) has eigenvalues $1,1/8,-1/6$, respectively on constants, opposite-odd vectors, and opposite-even vectors of zero sum. Thus
$$
 \begin{aligned}
  1-|m'|^2
   &\le\tfrac18\sum_a |q'_a-m/t|^2
       \le\tfrac4{8t^2}\sum_a|z_a-m|^2\\
   &\le (1-|m|^2)/(9t^2)\le \tfrac49(1-|m|^2).
 \end{aligned}
$$
It follows that such stars become flat in curvature. Any noiseless star retaining curvature bounded away from zero for arbitrarily many steps must stay at $|m|\le t_*$ throughout. Its price at every step is at least $24-32t_*^2>23$. This conclusion concerns exact isolated stars. It does not assign this price to a larger configuration whose averages form a star later.

### 2.1 Linear instability and small noise

At a fixed star of the first family put $u_i=q_{+i}=-q_{-i}$. Perturb both directions of each pair by the same tangent $h_i\perp u_i$. Let $P_i=I-u_i u_i^\top$ and $\bar h=\frac14\sum_i h_i$. Differentiation of (2) and its normalization at length $1/8$ gives the symmetric-pair derivative
$$
                  h'_i=\tfrac{28}3 P_i\bar h-\tfrac43 h_i .
$$
The subspace $\bar h=0$ has dimension at least eight and is expanded by $4/3$ in norm. In particular the exact examples need not be attracting under noise. At a finite pin strength absolute continuity gives probability zero to these exact opposite constraints at any one step when the output links are sampled with the indicated independent conditional pins. Neither fact yields a quantitative upper bound on the probability of persistence in a neighborhood through a long history.

### 2.2 A restriction on histories of small energy

For the original rule on the nested cubes of [the all-depth pin estimate](WILSON_SYM27_NOISE.md#1-a-bound-independent-of-the-number-of-steps), let $\eta=E_0+\kappa\sum W_i\le\eta_*$ with $\kappa>18$. Write $M_i$ for the largest squared chord in the selected cube at step $i$. Then
$$
                            \sum_{i=0}^j M_i\le C\eta .                \tag{4}
$$
Indeed the cube estimate in [the nonlinear proof, §4](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step) gives $M_i\le C(H_i+L_i^{-2}E_i)$ by bounding the maximum by the fourth norm of the face amplitudes. Sum using the gradient saving, the uniform bound on $E_i$ for every prefix, and $\sum_{i<j}L_i^{-2}\le1/3$. The last maximum is at most $2E_j$. Thus $r$ visits with chord greater than $\tau$ require $\eta\ge c r\tau^2$ in this regime. There is no such conclusion from a two-dimensional perimeter holonomy. Equation (4) stops at the small total energy threshold. Equation (3) shows why a statement with the same right side without that threshold would fail for the original deterministic map.

## 3. Modifying the auxiliary rule at the beginning of a group

For §§3–7 use the symmetric convention that $x\in D(U)$ if **any plaquette incident to $x$** has chord greater than $\tau$. Thus a marked face makes all four vertices marked. This only enlarges the count by a bounded factor relative to testing positive bases. Fix an integer $H\ge1$ and $R=H+5$. Work first on the cover. Distances in this part are in the maximum norm. There is a gauge-covariant link replacement $U\mapsto U^*$ of finite range with the following properties.

1. In the absence of marks within distance $R+1$ of a link it leaves that link unchanged.
2. For every face $p$ incident to $x$, if $|D(U)\cap B_{R+2}(x)|\le H$ then
$$
             |U^*_p-1|^2
              \le C_H\!\!\sum_{\substack{q:\ {\rm base}(q)\in B_{H+3}(x)\\
                                      {\rm base}(q)\notin D(U)}} |U_q-1|^2 .
                                                                         \tag{5}
$$
Only positive faces need be included on the right. Thus **none of the marked prices** is used for the bound on the new curvature in a sparse region.
3. Unconditionally $|U^*_e-U_e|$ is at most a fixed multiple of the sum of **all** original plaquette chords within distance $H+3$ of the initial vertex. No threshold-dependent constant is needed.

At a vertex $x$ with at most $H$ marks in $B_R(x)$ choose an anchor $x^*$. For each coordinate $i$ independently take the first value in $x_i,x_i+1,\ldots,x_i+H$ differing from every $i$th coordinate of a mark in $B_R(x)$. There is a choice by counting. If there are more than $H$ marks put $x^*=x$. Let $P_x$ be the original link transport from $x$ to $x^*$ along a coordinate-order shortest path. For a positive edge $xy$ take the same kind of transport $C_{xy}$ from $x^*$ to $y^*$, and on the reversed edge use the inverse. Define
$$
                           U^*_{xy}=P_x C_{xy} P_y^{-1}.              \tag{6}
$$
All choices depend only on incidences and plaquette prices, so (6) has the correct link transformation law. The rule is translation covariant. A fixed coordinate order is sufficient. If exact invariance of the probability kernel under signed permutations is desired one can average the transformed normalized kernels. The estimates hold for every such choice separately. They also hold on periodic fields by lifting the neighborhoods before the choices, with periods large enough for the fixed boxes used here.

Property 1 follows from the first-choice convention. For property 3 compare the two paths from $x$ to $y$ by sorting steps and canceling backtracks, or by filling within the coordinate box of the closed path. Its length is bounded in terms of $H$. A contraction to a coordinate corner by successively projecting the loop along each coordinate uses only plaquettes in that box. Every elementary move costs the corresponding chord in the original field, by the triangle inequality and unitarity. This proves the bound without any smoothness of the chosen paths as functions of $U$.

For (5), all four vertex choices at the corners of $p$ obey the sparse test. Let $D_0=D(U)\cap B_{H+3}(x)$. Every coordinate of **each** of these four anchors avoids the corresponding coordinates of all marks of $D_0$, since the four $R$-neighborhoods include this smaller box. After canceling the $P$'s the plaquette is conjugate to the loop of the four $C$ paths. Each segment of this loop, in its changing coordinate, has all other coordinates safe in the sense just described. Project the loop along coordinate 1 to the hyperplane with first coordinate $x_1^*$. For a segment changing along a different coordinate, the swept strip has two untouched safe coordinates in dimension four. Hence none of its plaquette bases can be in $D_0$. For a segment parallel to coordinate 1 the strip is degenerate. The projected loop is now in a hyperplane all of whose vertices in the box are safe because of its first coordinate. Contract it within this hyperplane by the remaining coordinate projections. All moves take place inside $B_{H+3}(x)$, since all four anchors are within $H+1$ of $x$. The number of elementary moves including multiplicity is bounded by a function of $H$. The triangle inequality and Cauchy–Schwarz prove (5). This is a local construction on links. It requires neither an extension of arbitrary boundary data over a continuum ball nor a topological assumption on the entire torus.

## 4. The modified group and counting descendants

Fix $L=2^a\ge4(H+9)$ and use one group of $a$ ordinary sym27 steps **starting at $U^*$**. Equivalently use $B(U^*)$ as the center of the first pin, and the original centers for all subsequent pins. The incoming Wilson action and the incoming field are unchanged. For a link $e$ at group level $j=1,\ldots,a$ write $Z^j_e=U^j_e\mathcal B_e^{-1}$ where $\mathcal B_e$ is its prescribed center. Set $V=U^a$. Assume the output periods are at least six, so the following neighborhoods can be lifted without multiple copies of a fine mark.

For each output site $x$ take the fine box
$$
            D_x=B_{2L+H+7}(Lx),\qquad m_x=|D(U)\cap D_x|.
$$
Let $P_x$ in this section denote the price
$$
 P_x=
      \sum_{\substack{q:\ {\rm base}(q)\in D_x\\
                              {\rm base}(q)\notin D(U)}} |U_q-1|^2
      +\sum_{j=1}^a\sum_{e:\ 2^j{\rm base}(e)\in D_x}|Z^j_e-1|^2 .
$$
These are the same boxes for all histories of this fixed group. Then
$$
    \boxed{\quad
        m_x\le H\quad\Longrightarrow\quad
                \max_{p\ni x}|V_p-1|^2\le C_L P_x .\quad}             \tag{7}
$$
To check the support explicitly, start with an output plaquette. Replacing a link by any of its paths doubles the endpoints and enlarges their coordinate box by at most one in each direction. A path and the straight link pair can be compared by a filling within this same box. The distance from a polar center to the straight product is at most twice the distance of the path average from the straight product, including a possible zero average. First compare to the straight coarse plaquette and its four subfaces. Now continue with the fine plaquettes in this bound. Thus the first-step face and pin comparisons needed by this expansion have fine coordinates within $L+(1+2+\cdots+2^{a-1})=2L-1$ of $Lx$. At intermediate levels the same bound holds in fine units, with the pin on a link counted at its positive base. Apply (5) to every required finest face. Its test lies within $D_x$ when $m_x\le H$. Squaring the finite inequalities proves (7). Constants may depend arbitrarily on the fixed $L$.

Use (7) on any subset $X\subset D(V)$ and let $X_s=\{x\in X:m_x\le H\}$. Since the radius of $D_x$ is less than $5L/2$, any fine site lies in at most $5^4$ such boxes. Hence
$$
       \boxed{\displaystyle
          |X|\le \frac{5^4}{H+1}
                       |D(U)\cap\bigcup_{x\in X}D_x|
                         +\frac{C_L}{\tau^2}\sum_{x\in X_s}P_x .}      \tag{8}
$$
Indeed each of the other output marks requires at least $H+1$ distinct prior marks in its box. Each sparse output mark costs at least $\tau^2/C_L$ in (7). With $H$ sufficiently large (8) proves (1), using the same bounded overlap for the unmarked and pin prices. The initial ratio $5^4/(H+1)$ can be made arbitrarily small **before** choosing $L$. One does not pay a factor $L^4$ in it. No numerical smallness is asserted for the other constant.

For different source and target thresholds the construction uses the source threshold, and $\tau^2$ in (8) is replaced by the square of the target threshold. The same proof works for any number of disjoint choices of histories, provided their overlaps in the counted terms are recorded.

## 5. What repeated counting controls

Apply (8) at successive group boundaries. Denote the marks at boundary $j$ by $D_j$, the sparse output marks at step $j\to j+1$ by $S_{j+1}$ and the rest by $B_{j+1}$. Put $\rho=5^4/(H+1)<1$. Deterministically
$$
            |B_{j+1}|\le \rho |D_j| .
$$
For any nonincreasing nonnegative sequence $w_j$, every depth $k$ therefore satisfies
$$
      \boxed{\displaystyle
        (1-\rho)\sum_{j=0}^k w_j|D_j|
           \le w_0 |D_0|+\sum_{j=1}^k w_j |S_j| .}                   \tag{9}
$$
In particular it holds with $w_j=\log(2+b_j)$ for any nonincreasing sequence of coefficients. The proof is summation, using $w_{j+1}|B_{j+1}|\le \rho w_j|D_j|$. Thus a cost proportional to $\log(2+b_j)$ per active marked site on every successive scale can be assigned to the original marks and the **new sparse events** at a bounded total multiplicative loss, for this modified map. The same charge applies to any collar of bounded radius in the current group lattice by bounded overlap. For subfamilies follow all the previous marks in the boxes of the retained dense events, as in (8). The count is over distinct sites at a given time, so shared ancestors are counted once before multiplying by their maximum box multiplicity.

The unmarked term in (7) is crucial. In a smooth field coherent fine flux can build up to a large coarse angle. One cannot charge every such event directly to the noise. If at a specified set $X\subseteq S_{j+1}$ the unmarked terms of each $P_x$ are at most $\tau^2/(2C_L)$, then one does have the conditional estimate
$$
   \mathbb P\left(\text{these sparse marks}\mid U\right)
                       \le \exp\{(C_L'-c_L b\tau^2)|X|\}.             \tag{10}
$$
Here the pin strengths within the group are at least $b\ge1$. Indeed the $Z^j_e$ are independent radial noises conditional on $U$, by generating the successive outputs by left multiplication of the centers. By (7) and overlap their total squared chord over the union of the boxes must be at least $\tau^2|X|/(2\cdot5^4 C_L)$. There are at most $C_L''|X|$ factors. For a pin of strength $t\ge b$, $\mathbb E e^{b|Z-1|^2/4}\le w(t/2)/w(t)\le 2^{3/2}$ where $w(t)=\int e^{-t |Z-1|^2/2}dZ$. To check the last inequality write $u=1-\operatorname{Re}Z$ with Haar density proportional to $u^{1/2}(2-u)_+^{1/2}$. Substitution $v=tu$ shows $t^{3/2} w(t)$ is nondecreasing. Exponential Markov gives (10).

## 6. Normalization, regular fields and the remaining issue

The pushforward step with strength $t$ has kernel $w(t)^{-1}e^{-t|\mathcal B_e-V_e|^2/2}$ on each output link. Its integral in that link is exactly one for every center. Equation (6) changes only these centers. Consequently inserting any finite stack of these probability kernels leaves the original partition function and every expectation of original-link observables unchanged. At inputs with a strict margin below the marking threshold the replacement is locally the identity, even as a function of complex link variations when using the unchanged analytic expression on that branch. For fixed positive thresholds the uniformly small stationary histories of [the classical construction](WILSON_SYM27_CLASSICAL.md) are on this branch at sufficiently small prescribed curvature. Thus the regular Hessian, all stationary Taylor coefficients there and the [one-loop comparison](WILSON_SYM27_BETA.md) remain available. In particular a map at exceptional large curvature is a choice in a normalized integral, even if it breaks some symmetry before averaging.

The classical global comparison against all histories with modified centers needs a separate check. The two-sided **finite group** recovery of [the mask proof, (5)](WILSON_SYM27_MASKED.md#2-two-local-recovery-inequalities) persists with enlarged fixed neighborhoods. The change of the first pin is bounded by local face chords by property 3 and the comparison with the common straight transport. The converse estimate uses the same chords at the original input, already controlled by the link displacements and output face chords in the reverse direction. Centered real Taylor estimates for the modified pin outside its differentiable region follow by boundedness and the fact that some face of the first input has crossed $\tau$, so a fixed link displacement is necessary at a center with face chords $\le\tau/2$. The cost constant may depend on the fixed threshold. These observations give a fixed-group comparison with a sufficiently small regular center. A global comparison at all depths cannot simply copy an application of the original smooth small-step estimate once the path rule has changed.

For the integral, (8)–(9) prevent an isolated mark with no other price from persisting indefinitely **in this rule**. They do not yet prove suppression of sparse events arising from unmarked input curvature. The latter term in (7) must be integrated with its actual conditional law and background. Absorbing it at every step by direct pullback to the original volume would incur precisely the large-volume problem identified in [Route D, Wave 20](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE20_SELF_CONTAINED_UV_FLOW_AND_MASK_REENTRY.md). The size of $H,L$ here is existential, and these bounds give no numerical weak-coupling threshold or continuum gap.
