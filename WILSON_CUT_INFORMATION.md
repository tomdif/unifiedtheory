# An upper bound on the information in two Wilson cuts

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditional moment definition](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) · [Arithmetic and finite tests](scripts/wilson_cut_information.py) · [Record](data/wilson_cut_information.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonCutInformation.lean)

## 1. Results and conventions

Here are analytic arguments for review for the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law with all electric sectors and action coefficient $b$ multiplying the real unit quaternion part of each plaquette in the log weight. Space has side $n$, volume $V=n^3$ and time period $2s$. Use probability Haar and natural logarithms. Write $X,Y$ for the full spatial cuts at times $0,s$, $P$ for their ordinary joint law and $I_P=I_P(X;Y)$. For the transfer $K$ in Perron units write $z(j)=\operatorname{Tr}K^j$, $A=K^s$ and
$$
               \Pi=\frac{z(4s)}{z(2s)^2}.
$$
Use $G$ for the symmetric nonnegative kernel of a [restricted slab](WILSON_SLAB_TRUNCATION.md#31-two-periodic-integrals-that-bound-the-retained-spectrum), or any symmetric kernel satisfying
$$
     0\le G\le A\ \text{pointwise},\qquad
     \|A-G\|_2\le\epsilon\|A\|_2,\quad 0\le\epsilon<1/\sqrt2 ,
$$
where the norms are Hilbert–Schmidt. $Q$ is the law of the two cuts when both halves are restricted. Its density is proportional to $G(x,y)^2$, just as the original density is proportional to $A(x,y)^2$. One may take $G=A$ and $\epsilon=0$.

Use the [one-link sum $F_d$](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) in law $Q$ with its prescribed degree for approximation error $\zeta$. This adds the decreases in fitted entropy of each link when $Y$ is supplied in addition to the already observed links of $X$. All estimates hold for any fixed order. Put $d_\epsilon=-\log(1-2\epsilon^2)$.

* **Any coefficient.** At $n=4s$ and $\epsilon\le0.005$, the sufficient upper bound on $F_d+\zeta$ increases from $0.0207$ to **$0.03248936$**. It implies $\Pi\ge0.9369$ by (1). The improvement comes from charging the change in the law of the two cuts, which is quadratic in the transfer error. The bound uses the original kernel for the final comparison.
* **Using the trace directly.** The [aspect ratio argument](WILSON_ASPECT_SEED.md) uses the first line of (1) for all $v=n/(2s)\ge2$ and even $n\ge1522$. With $\epsilon\le0.005$, $F_d+\zeta\le0.032971564$ suffices at $v=2$ and $0.044655008$ suffices at $v=2.2$ for a gap of at least $1/(25n)$ on all spatial rectangles of sides at least $n$. These ceilings target the gap directly. The smaller $0.03248936$ above still ensures the stated purity.
* **A range where the upper bound holds.** For $b\le0.422$, $n=4s\ge2528$, $\epsilon\le0.005$ and $0<\zeta\le10^{-4}$, the [star comparison](WILSON_STAR_GAP.md) implies **$F_d+\zeta\le0.020227302$**, including the margin for restriction. The proof handles blocks that meet the pinned cut. Section 6 gives the separate consequences conditional on Gemini's Wave 11 estimates.
* **With the additional 0.820 inputs.** The [sector replay](WILSON_820_REPLAY.md) and the bounds in §§9–10 give $F_d+\zeta<0.03236$ from $n=4s\ge104$ and $F_d+\zeta<0.010673$ from $n=4s\ge720$ under the same tolerances. This uses the saved path estimates and their analytic and numerical assumptions.
* **The physical limit.** For sufficiently large $s$, the [one-size theorem](WILSON_ENTROPY_SEED.md#1-results) then gives a gap of at least $1/(120s)$ per tick on all spatial cubes of side at least $4s$ at that coefficient. In the fixed interval a stronger fixed-coupling gap was already known. The new information bound in that interval gives no estimate at $b\to\infty$. At physical scale one still has to control the information along refinement at bounded physical size and meet the field and reconstruction hypotheses.

## 2. A quadratic penalty on the actual cut distribution

Write $D=D(Q\Vert P)$, $D_X=D(Q_X\Vert P_X)$, $D_Y=D(Q_Y\Vert P_Y)$, and $I_Q=I_Q(X;Y)$. We claim
$$
 \boxed{\begin{aligned}
        D &\le d_\epsilon ,\\
 \log z(2s)&\le I_Q+D\le F_d+\zeta+2d_\epsilon,\\
        \Pi&\ge e^{-2(F_d+\zeta)}(1-2\epsilon^2)^4 .
 \end{aligned}}                                                     \tag{1}
$$

In fact let $r=G/A$ and $p=\mathbb E_P r^2$. Then $dQ/dP=r^2/p$, $\mathbb E_P(1-r)^2\le\epsilon^2$ and $p\ge(1-\epsilon)^2$ by the triangle inequality. For $0\le r\le1$,
$$
         r^2\log r^2-r^2+1\le2(1-r)^2 .
$$
The left side minus the right side is zero at one and has derivative $4(r\log r-r+1)\ge0$. Use continuity at zero. Averaging gives $p(D+\log p)-p+1\le2\epsilon^2$, so
$$
      D\le 1-\frac{1-2\epsilon^2}{p}-\log p
              \le-\log(1-2\epsilon^2)
$$
by $\log u\le u-1$. In particular, a nearly constant suppression of all paths need not incur a first-order penalty.

The two conditional entropy errors in the proof of [the one-link approximation](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) sum separately to at most $D_X+\zeta$ and $D-D_Y+\zeta$. These are exactly the relative entropy chain rules for the cut variables, before any enlargement to paths. In particular
$$
      I_Q-D+D_Y-\zeta\le F_d\le I_Q+D_X+\zeta .                      \tag{2}
$$
These inequalities apply to an arbitrary dominated $G$ because the reference one-link log densities being approximated are those of $P$.

Test $A/\|A\|_2$ on the unit square roots of $Q_X,Q_Y$. Its matrix element is the affinity of $P$ with $Q_X\otimes Q_Y$, bounded above by $1/\sqrt{z(2s)}$. On the support of $Q$ write that affinity integral as the expectation under $Q$ of $\sqrt{(dP/dQ)(d(Q_X\otimes Q_Y)/dQ)}$, with ratios of densities there. Dropping any other contribution and using Jensen bounds it below by $\exp[-(D+I_Q)/2]$. This proves the trace inequality in (1), and $z(4s)\ge1$ gives the purity bound. No lower bound on the restricted purity enters.

The exact ceiling at $\epsilon=1/200$ is
$$
        -\tfrac12\log(0.9369)+2\log(1-2/200^2)
                  =0.0324893605124\ldots .
$$
The two penalties together cost at most $0.000100002501$. At zero error the ceiling is $0.0325893630124\ldots$.

## 3. An upper bound in terms of the ordinary mutual information

See also the [calculation with periodic labels](WILSON_THERMAL_INFORMATION.md#5-hard-restrictions-and-the-fitted-one-link-information) for this upper comparison. For any upper bound $I_P\le B$,
$$
 \boxed{\displaystyle
       F_d+\zeta\le d_\epsilon+2\zeta+
             \frac{B+2\epsilon\sqrt{2B}}{(1-\epsilon)^2}.}           \tag{3}
$$
This controls all retained prefixes, including ones unlikely before imposing the slab restrictions. It requires no extra moment of the positive tail of the information density.

Indeed let $i=\log[dP/d(P_X\otimes P_Y)]$. Expand
$$
         I_Q+D_X+D_Y=D+\mathbb E_Q i .
$$
Hence (2) bounds $F_d+\zeta$ by $D+2\zeta+\mathbb E_Q i$. For $t_-=\max(-t,0)$ one has $t_-^2\le2(e^{-t}-1+t)$ by the exponential series on $t\le0$ and convexity elsewhere. Thus $\mathbb E_P i_-^2\le2 I_P$ since $\mathbb E_P e^{-i}=1$. Using $0\le1-r^2\le2(1-r)$ gives
$$
 p\mathbb E_Q i= I_P-\mathbb E_P[(1-r^2)i]
            \le I_P+2\epsilon\sqrt{2 I_P}.
$$
Substituting the lower bound on $p$ proves (3). The sign of $1-r^2$ is essential here.

There is also an upper bound using an earlier time. For $0<a<1$ with finite earlier trace, the [information density estimate](WILSON_BULK_TRACE.md#5-energy-counts-and-information-on-the-two-complete-cuts) and the entropy inequality give
$$
 F_d+\zeta\le (1+1/a)d_\epsilon+2\zeta+
        \frac{\log z((1-a)2s)-(1-a)\log z(2s)}a .
$$
This estimate alone gives no smallness at physical time. The [periodic wall comparison](WILSON_THERMAL_INFORMATION.md), [four strips](WILSON_WALL_INFORMATION.md) and [spatial displacement calculation](WILSON_MOMENTUM_INFORMATION.md) describe additional parts of the information that can be bounded without assuming the gap.

## 4. Bounding the forcing from a fixed cut

Here is the comparison used to prove smallness at fixed coupling. It avoids discarding a width $k+2$ from the separation when a length-$k$ update meets a pin. Use a torus with every side at least $k+3$. A tube consists of every link incident on a line of $k$ consecutive sites. Write $c_i(f)$ for the chord Lipschitz constant of $f$ when only link $i$ is varied. Let $T_B$ resample a tube $B$ from its Gibbs law at fixed exterior. Let $T_B^S$ do the same with the spatial links at times in $S$ fixed to any prescribed values. Evaluate the two updates at the same configuration consistent with the pins. Let $t_i$ denote midpoint time and $d(t,S)$ circular distance. If $g=b/4$ and $6g e^\alpha<1$, then
$$
 \boxed{\displaystyle
       |(T_B^S-T_B)f|\le 2 e^{\alpha/2}
           \sum_{i\in B}e^{-\alpha d(t_i,S)}c_i(f).}              \tag{4}
$$
If no fixed links are in the block the difference is zero. For a spatial tube that meets the pins all its links are within half a tick of a pinned slice. The diameter two of the unit sphere proves (4).

### A temporal tube

First suppose the tube meets just one pinned slice. The six transverse legs incident on the pinned vertex are fixed. Gauge the internal axial links to identity using the pinned vertex as the root, making no change of frame there. These transformations act only at the other tube vertices. The change from internal axial links to frames preserves product Haar by successively multiplying or inverting one variable at a time. The frames are independent Haar under either law. They are independent of the remaining leg variables because all incident plaquettes are invariant. This is the [tube reduction](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior) with a vertex as root.

Average the test over these common frames. Its chord constants in the remaining variables are at most the original ones by isometry. The internal axial links need no term. Condition the unrestricted block law on its own values of the six legs, and compare two sets of values. The [reduced leg graph](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior) has degree at most six. A free leg given the other legs has a linear tilt on the quaternion sphere. For a unit chord-Lipschitz reading of that leg the change in expectation from varying a neighbor is at most $g$ times the neighbor's displacement by [the field comparison](WILSON_LINK_DIAMETER.md#1-one-flux-suffices-for-the-chordal-estimate). Adjacent leg midpoints differ in time by at most one.

Assign $H_i=2e^{-\alpha d(t_i,S)}$ to transverse and outward legs. This pays the full diameter at fixed legs. At a free leg
$$
                     g\sum_{j\sim i}H_j\le6g e^\alpha H_i<H_i .
$$
For precision, couple two free-leg systems with their different fixed values by random single-site updates. At a selected free site the optimal mean chord displacement is bounded by the indicated sum using the actual current neighbor distances. This follows by the Lipschitz dual formula for transport on a compact space. One may use measurable couplings accurate to any $\delta>0$, obtained by passing to finite partitions of diameter below $\delta/4$ and using a measurable optimal finite coupling. Start with the two equilibrium marginals. If the largest ratio of a mean distance to $H_i$ is $D$, then after one random update over $m$ free sites it is at most
$$
       \max\{1,\,(1-(1-6g e^\alpha)/m)D+\delta/(m\min_i H_i)\}.
$$
Iterate, then send $\delta$ to zero. If $m=0$ use only the fixed diameters. Summing coordinate changes of the test gives (4).

For multiple pinned levels delete one internal axial edge immediately before each pinned level except the first, in the ordering along the tube. Each remaining component is a tree with one pinned root. Gauge these trees as before and condition on the omitted axial variables in the new coordinates. Each omitted variable is within half a tick of a pin. Its only effect on the free leg conditionals is an orthogonal rotation in a face with a **fixed** transverse leg at that pin. Even if this rotation differs in the two laws the two rotated fixed legs have distance at most two. Thus the same majorant applies. The direct cost of each omitted axial variable in the test is at most twice its original constant, paid by the factor $e^{\alpha/2}$. Integrate over both sets of conditioned values. This proves (4) without assumed independence between separated pinned slices.

## 5. A finite Wilson estimate using the star contraction

Take $n=4s$, $2s\ge k+3$. Let $\rho<1$ bound both of the exponential sums in [the star calculation, §5](WILSON_STAR_GAP.md#5-certifying-the-actual-exponential-time-weights) for either sign and rate $\alpha$. Also assume $6g e^\alpha<1$. Then
$$
 \boxed{\displaystyle I_P\le
     \frac{24 b V\,e^{-\alpha(s-1/2)}}{(1-\rho)(1-e^{-2\alpha s})}.} \tag{5}
$$

Let $T$ be the average of all $J$ tube updates and $a=(7k+1)/J$ the fraction touching any given link. Set
$$
            w(t)=\sum_{\ell\in\mathbb Z}e^{-\alpha|t-s+2s\ell|},
          \qquad N(f)=\sum_i w(t_i)c_i(f).
$$
For any unwrapped row of the local comparison matrix and any image in this sum, the ratio of the weight at the exterior link to that at the target is bounded by one of the two pure exponentials in their signed time difference. Choose the sign from the target's displacement from the image. For that target fix a common lift when summing all blocks touching it. This is possible block by block even when a block wraps around the torus. The direction sums of the star comparison apply to each image separately. Consequently
$$
                      N(Tf)\le [1-a(1-\rho)]N(f).
$$
No core restriction is needed on a complete torus. For $\mu_y$ the ring law pinned at $Y=y$ and $\mu$ the ordinary law, invariance of the first under its pinned updates and (4) give
$$
          |\mu_y(f-Tf)|\le 2e^{\alpha/2} a N(f).
$$
Take the supremum of $|(\mu_y-\mu)f|$ over $N(f)\le1$, which is finite by compactness and positive minimum weight. Using $\mu T=\mu$ bounds this supremum by $2e^{\alpha/2}/(1-\rho)$.

Write $p_y(x)$ for the ordinary conditional density of $X$ given $Y=y$. Remove the common spatial action on $X$ by setting
$$
     f_y(x)=\log p_y(x)-b\sum_{p\subset X}\operatorname{Re} U_p(x).
$$
Only two temporal plaquettes at each spatial link can now change. Holding all other integration variables fixed, each real part changes by at most the chord distance. Bounding the ratio of the two positive integrands and integrating proves $c_i(f_y)\le2b$ for the $3V$ links of $X$. The spatial action cancels on averaging, so
$$
 \int(\mu_y-\mu) f_y\,dP_Y(y)
       =I_P+D(P_X\otimes P_Y\Vert P)\ge I_P .
$$
The same equality follows by subtracting $\log p_X$ in place of the spatial action. Thus (5) follows from $w(0)=2e^{-\alpha s}/(1-e^{-2\alpha s})$. This step uses the full log likelihood and controls contributions outside any list of moments.

### Values at and above each stated side

Use the saved [star coefficients](data/wilson_star_gap.json). Each row applies to $0\le b\le B$, $n=4s$ at least the listed side, $\epsilon\le0.005$ and $0<\zeta\le10^{-4}$. All rows satisfy the earlier ceiling $0.0207$. The rows use different blocks, so the upper bounds need not be ordered across rows.

| $B$ | $k$ | $\alpha$ | Minimum $n$ | Upper bound on $I_P$ | Upper bound on $F_d+\zeta$ |
|---:|---:|---:|---:|---:|---:|
| 0.413 | 100 | 0.350 | 328 | 0.015351694 | 0.017526264 |
| 0.4177 | 100 | 0.300 | 452 | 0.016271353 | 0.018507432 |
| 0.420 | 256 | 0.220 | 624 | 0.017551676 | 0.019870986 |
| 0.421 | 512 | 0.165 | 1032 | 0.000034152 | 0.000367976 |
| 0.4215 | 512 | 0.120 | 1216 | 0.018196016 | 0.020556242 |
| 0.422 | 1024 | 0.065 | 2528 | 0.017886645 | 0.020227302 |

The right side of (5) decreases once $\alpha s>3$. In this interval the specific [price cap with $H=11,C=9$](WILSON_SLAB_TRUNCATION.md#1-a-bound-on-the-part-of-the-transfer-that-can-carry-a-low-energy-signal) is vacuous because each price is at most two. The last column also covers any nontrivial restriction meeting the stated relative error.

## 6. Consequence of Gemini's dual estimate

The [Wave 11 dual calculation](mass_gap_swarm_20261221/route_b_affinity/WAVE11_BEYOND_0422_AND_BUFFER_GAP.md), §3.2, uses a **maximum** over coordinate constants in place of the sum in §5. The following implication is conditional on its two one-update inequalities. In particular no identification of its two dual sums with the two sums of §5 is made.

Use a much longer time ring of length $2R$ and pin the cuts at **both** $-s$ and $s$ to $y$. For $R>s$ the conditional law at zero is precisely $p_y$ from the original time-$2s$ ring. The exterior integrals are constant given these endpoints. This allows any $s\ge1$ and $n\ge k+3$ without requiring $2s\ge k+3$. Denote the resulting law by $\nu_y$. Use the core $|t|<R-k-2$, weights $w_i=e^{-\alpha |t_i|}$ and the average $T$ of the $J$ admissible blocks of the open slab $|t|<R$. As before let $a=(7k+1)/J$. For every core test with $c_i(f)\le w_i$, assume
$$
   c_i(Tf)\le
   \begin{cases}
       (1-a(1-\rho))w_i & i\ \text{in the core},\\
       a\rho w_i & i\ \text{outside the core}
   \end{cases}
   \qquad\text{for some }\rho<1.
$$
These are the inequalities used in the proof of Gemini's (1.14). Require also $6g e^\alpha<1$ for (4). Then
$$
         \boxed{\displaystyle
            I_P\le \frac{64 b V(s+1+1/\alpha)}{1-\rho}
                       e^{-\alpha(s-1/2)} .}                     \tag{6}
$$

To prove this take $D_R$ to be the supremum of $|(\nu_y-\nu_{y'})f|$ over the above tests and both pins. Estimate $(\nu_y-\nu_{y'})Tf$ by taking a supremum of $Tf$ over the noncore variables as in [the common-slab argument](WILSON_LINK_DIAMETER.md#4-comparing-two-laws-on-a-common-slab). The resulting test costs at most $(1-a(1-\rho))D_R$. A nonsmooth supremum is allowed by smoothing on each sphere with rotations tending to identity, preserving the chord constants. The residual costs at most $2a\rho\sum_{\rm noncore}w_i$. For the two errors from applying $T$ instead of the pinned updates use (4). Each link belongs to at most $7k+1$ admissible blocks. Rearranging gives
$$
  (1-\rho)D_R\le 2\rho\sum_{\rm noncore}w_i
     +4e^{\alpha/2}\sum_i w_i e^{-\alpha d(t_i,\{-s,s\})}.
$$
The first term tends to zero for fixed $s,k,n$ as $R\to\infty$. The second sum converges by domination by the summable $w_i$ on the infinite time lattice. Bound the maximum over the two pins by their sum. On integer or half-integer times and for one pin,
$$
        \sum_t e^{-\alpha|t|-\alpha|t-s|}
             \le e^{-\alpha s}(s+1+1/\alpha).
$$
For integers the bracket is $s+1+2/(e^{2\alpha}-1)$ and for half-integers it is $s+1/\sinh\alpha$. There are three spatial link lists and one temporal list, each of multiplicity $V$, and two pins. Applying the bound on $D_R$ to $f_y/(2b)$ from §5 and averaging $y,y'$ independently proves (6). At $b=0$ the two cuts are independent.

Under the **reported** $\rho\le0.99999$ and the printed $(k,\alpha)$ in [Gemini's verification program](mass_gap_swarm_20261221/route_b_affinity/verify_wave11.py), these implications hold at $n=4s$:

| $B$ | $k$ | $\alpha$ | Minimum $n$ | Upper bound on $I_P$ |
|---:|---:|---:|---:|---:|
| 0.4220 | 2048 | 0.175 | 2052 | $10^{-9}$ |
| 0.4225 | 2560 | 0.145 | 2564 | $10^{-9}$ |
| 0.4230 | 4096 | 0.110 | 4100 | $10^{-9}$ |
| 0.4235 | 6144 | 0.065 | 6148 | $10^{-9}$ |
| 0.4238 | 16384 | 0.025 | 16388 | $10^{-9}$ |

All five imply $F_d+\zeta\le0.000250016$ for $\epsilon\le0.005,\ 0<\zeta\le10^{-4}$ using the finer internal bounds. The right side of (6) decreases at $\alpha s>4$. The arithmetic checks propagate the stated inputs. They do not independently certify the dual star construction.

## 7. Checks and limits

The [script](scripts/wilson_cut_information.py) bounds the logarithms using the odd series for twice the inverse hyperbolic tangent with a geometric remainder. It bounds $e^{-\alpha(s-1/2)}$ from above by the reciprocal of a positive Taylor sum through degree 144. The check $6g<1-\alpha$ suffices for $6g e^\alpha<1$ for the recorded rows. All table ceilings use rational arithmetic, rounding the information bound upwards before (3). Separately, 96 finite positive transfer examples check the entropy comparison, marginal cancellation and negative-tail step. They include a restriction with zeros. They are checks of the formulas, not measurements of the Wilson law.

The [Lean file](UnifiedTheory/Audit/WilsonCutInformation.lean) addresses scalar inequalities including the quadratic penalty, the negative tail and the contraction with forcing. The continuous entropy identities, tube gauge changes and physical interpretation are analytic arguments. The [earlier finite approximation](WILSON_LINK_REVEAL.md) is still required for $F_d$.

The [growing patch estimate](WILSON_PATCH_INFORMATION.md) and [color cancellation](WILSON_COLOR_CANCELLATION.md) bound an initial part of the sum at large $b$. The [conditional link calculation](WILSON_CONDITIONAL_LINK.md) bounds individual interior steps and [a joint estimate](WILSON_SAME_CUT.md) controls many last steps under an earlier trace assumption. The estimates at small $b$ do not resolve the large-$b$ theory. Even the within-tube sufficient condition $6g e^\alpha<1$ fails for $b\ge2/3$ with every positive $\alpha$. More accurate arithmetic on that inequality cannot close the gap along refinement. The quadratic penalty in (1) remains valid independently of the star estimates.

## 8. Dropping a set of observations from the fitted test

Use the same ordinary cut law $P$, restricted cut law $Q$ and link order as above. Let $S$ be **any fixed subset of positions** in the order and $K$ its complement. Keep all earlier links in the conditioning history, including the ones in $S$. Write $B_S$ for the sum over $S$ of the actual conditional mutual informations under $P$, and $F_K$ for the sum of the fitted entropy differences under $Q$ over $K$. Then
$$
 \boxed{
 \log z(2s)\le F_K+\frac{|K|}M\zeta +2d_\epsilon+
           \frac{B_S+2\epsilon\sqrt{2B_S}}{(1-\epsilon)^2}.}       \tag{7}
$$
Here $M$ is the total number of links. Thus an arbitrary union of early, intermediate and final terms can use ordinary Wilson bounds. The total restriction penalty is unchanged from (1). The observations in $S$ are still available for later predictions. The result concerns which **summands** have to be estimated using the restricted law.

To see this, let $X_j$ be the next link and $H_j=X_{<j}$. Write $p_j^Y,p_j^0$ for its ordinary conditional densities given $(H_j,Y)$ or just $H_j$, evaluated at $X_j$. Put
$$
 i_S=\sum_{j\in S}\log(p_j^Y/p_j^0),\qquad
 \mathbb E_P i_S=B_S,\qquad
 \mathbb E_P e^{-i_S}=1.
$$
The last identity replaces $p_j^Y$ by $p_j^0$ exactly on $S$ in the sequential conditional density of $X$ given $Y$, which still integrates to one. Thus $\mathbb E_P(i_S^-)^2\le2B_S$ by the scalar negative-tail inequality of §3. As $1-r^2\le2(1-r)$, Cauchy–Schwarz gives
$$
               \mathbb E_Q i_S\le
                     (B_S+2\epsilon\sqrt{2B_S})/p .
$$

Let $A_S^Y,A_S^0$ be the sums under $Q$ of the corresponding conditional relative entropies from the restricted to the ordinary densities, with and without $Y$. Define $A_K^Y,A_K^0$ similarly. The true restricted information contributed by $K$ is $\mathbb E_Q i_K+A_K^Y-A_K^0$. In a fitted sum each of the two entropy errors lies between zero and its own $A_K$ plus $|K|\zeta/M$ by [the polynomial calculation](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs). Consequently
$$
   -A_K^0-|K|\zeta/M\le F_K-\mathbb E_Q i_K
                                  \le A_K^Y+|K|\zeta/M .           \tag{8}
$$
Adding the true information of $S$ and using $A_K^Y+A_S^Y=D-D_Y$ gives $I_Q\le F_K+|K|\zeta/M+\mathbb E_Q i_S+D-D_Y-A_S^0$. Now apply (1). In particular no new copy of $d_\epsilon$ is needed for each discarded interval.

### Stability of all the contributions together

If $z(s)\le B$, the entire list of fitted contributions under the restriction is close in sum of absolute differences to the list of ordinary conditional informations. In symbols,
$$
  \sum_{j=1}^M |F_{\{j\}}-B_{\{j\}}|
    \le 2(d_\epsilon+\zeta)+
             \frac{4\epsilon}{(1-\epsilon)^2}
              \sqrt{\,4\log B+18 B^{2/3}\,}.                     \tag{9}
$$
Indeed $i=i_S+i_K$ is the complete ordinary information density, and [the trace tail](WILSON_THERMAL_INFORMATION.md#3-a-uniform-information-tail) gives $\mathbb E_P e^{i/2}\le B$. Hölder applied to $e^{i_S/3}=e^{i/3}e^{-i_K/3}$ gives $\mathbb E_P e^{i_S/3}\le B^{2/3}$ for **every** subset. Also $B_S\le\mathbb E_P i\le2\log B$. Since $(x_+)^2\le18e^{x/3}$, it follows that $\mathbb E_P i_S^2\le4\log B+18B^{2/3}$. The squared norm of $r^2-p$ is at most $\mathbb E_P(1-r^2)^2\le4\epsilon^2$. Apply Cauchy–Schwarz and (8) to the subset of positive differences and its complement. There is no factor depending on the number of links in (9).

### One compatible order

Suppose $n=4s$, $b\asymp\log n$, $z(s)\le B$, and use the analytic inputs of the linked estimates. Select a final set of $J=\lfloor n^{1/2}\rfloor^3$ links by [the same-cut estimate (2)](WILSON_SAME_CUT.md#1-what-the-estimate-removes), fixing positions whose cost is at most the stated mean bound. Choose $o(b^{4/5})$ bounded spatial patches with disjoint enclosing boxes of side comparable to $b^{1/10}$, avoiding the final links. Read them first. Sweep the rest in the order of [the conditional link estimate](WILSON_CONDITIONAL_LINK.md), skipping the final set until the end. Include in $S$ the initial and final positions, together with any $o(b^\eta)$ intermediate positions at distance greater than $4R+4$ from the patches, final set and seams of that estimate. The local pin geometry at those positions is unchanged. For the incoming 1-link the isolated vertex is still fresh. There are order $n^3$ such positions available since the excluded neighborhoods occupy $o(n^3)$ sites.

The initial contribution is $o(1)$ by [the single-core bound and chain rule](WILSON_COLOR_CANCELLATION.md#1-a-variance-bound-for-rare-readings), the middle selection costs $o(1)$ by the individual conditional bounds, and the final contribution is at most $n^{-1+o(1)}$. Therefore $B_S=o(1)$. At vanishing $\epsilon,\zeta$ it would suffice for the one-size purity conclusion to bound the upper limit of **the remaining** $F_K$ strictly below $-\tfrac12\log(0.9369)$. The order makes the three separate estimates compatible. Almost all positions still belong to $K$ and the required bound on their sum is open.

## 9. An information consequence of the 0.820 clock calculation

Assume $U(4;5,5,5)\le0.003063$ in the normalization of [the integer-clock implication](WILSON_SWARM_820.md#3-propagation-and-rounding). The [sector replay](WILSON_820_REPLAY.md) supplies a smaller number from Gemini's saved input **under its additional path, feature and numerical assumptions** through $b=0.820$. We obtain for $n=4s\ge720$, $\epsilon\le0.005$, $\zeta\le10^{-4}$, in any order,
$$
             I_P\le0.008978737754,\qquad
             F_d+\zeta\le0.010672761088<0.03248936 .              \tag{10}
$$
Only the original, weaker seed is needed here. The strong-coupling rate already implies a gap directly and the cut comparison adds information about the restricted measurements.

To see the saving in the starting size, put $t=2s-1\ge359$. Use the clock estimate **after** increasing the three spatial sides from $2t$ to $2t+2$ and **before** increasing time. The parameter at entry is at least $0.021t+3.06t/(t-1)$ by the [tail induction](WILSON_SWARM_820.md). At the same clock all three changes together spend at most $3.06/t$. The parameter remaining is at least $0.021t+3.06$. The binary comparison hence gives
$$
                 \log z(t)\le U(t;2t+2,2t+2,2t+2)
                                  \le e^{-0.021t-3.06} .
$$
The spatial sides are now exactly $4s$. Write $Y(u)=\log z(u)$ on this cube. The [entropy bound](WILSON_THERMAL_INFORMATION.md#6-what-the-earlier-pressures-do-control) and a unit convex secant give
$$
 I_P\le Y(t+1)-(t+1)Y'(t+1)
       \le (t+1)Y(t)-tY(t+1)
       \le (t+1)e^{-0.021t-3.06}.
$$
The last expression decreases for $t\ge359$. Apply (3). The [rational arithmetic](scripts/wilson_cut_information.py) lower bounds the positive exponential at $359$ through Taylor degree 99 and rounds the other terms outwards. The [subset checks](scripts/wilson_conditional_link.py) separately exercise §8 on all 16 subsets of positions for each of eight finite transfer laws.

## 10. A smaller starting size from the extended clock

Assume $U(4;5,5,5)\le0.00300221$. This input is [conditional through $b=0.820$](WILSON_820_REPLAY.md#1-what-is-checked). For $n=4s\ge104$, $\epsilon\le0.005$ and $\zeta\le10^{-4}$ we have in any fixed order
$$
 \boxed{I_P\le0.029614,\qquad F_d+\zeta\le0.032359429638<0.03248936.}       \tag{11}
$$
The stronger upper bound (10) still applies for $n\ge720$ even with its weaker trace input.

Set $T=2s$ and take the spatial sides to be $2T$. For $T=52,54,\ldots,158$ use $t=T-7$. From the main state at clock $t$, enlarge the three spatial sides to $2T$ by the plain comparison while retaining the old clock. Write $z_*$ for the resulting lower binary parameter, so $U(t;2T,2T,2T)\le e^{-z_*}$. For an excited energy $E$, put $q=T/t$ and $v=tE$. Applying $1+u\le e^u$ at $u=(q-1)v-1/q$ gives
$$
 (1+qv)e^{-(q-1)v}\le\frac q{q-1}e^{-1/q}.
$$
With $Y(u)=\log z(u)$ on the enlarged cube, use $\log(1+U)\le U$, $z(T)\ge1$ and the [thermal entropy bound](WILSON_THERMAL_INFORMATION.md#6-what-the-earlier-pressures-do-control). This gives
$$
 I_P\le Y(T)-TY'(T)
 \le \sum_{E>0}(1+TE)e^{-TE}
 \le (T/7)e^{-z_*-t/T}.
$$
The sum includes multiplicity. The [interval calculation](scripts/wilson_820_replay.py) bounds the maximum of these 54 values by $0.02961311$. For even $T\ge160$, the [extended clock](WILSON_820_REPLAY.md#5-reaching-every-clock-from-four) covers these sides at $t=T-1$. The unit secant of §9 gives $I_P\le T Y(T-1)\le T e^{-(T-1)/16}\le160e^{-159/16}<0.029614$.

To keep the restriction error small, center the ordinary information density $i$ from §3 at $I_P$. Since $\mathbb E_P e^{I_P-i}=e^{I_P}$, the negative-tail inequality gives
$$
 \mathbb E_P\big[(i-I_P)_-^2\big]\le2(e^{I_P}-1).
$$
In particular
$$
 p(\mathbb E_Q i-I_P)
     =-\mathbb E_P[(1-r^2)(i-I_P)]
     \le2\epsilon\sqrt{2(e^{I_P}-1)}.
$$
Only this error needs division by $p$. For $I_P\le B=0.029614$ use $e^B-1\le B/(1-B)$ and (2) to obtain
$$
 F_d+\zeta\le d_\epsilon+2\zeta+B+
       \frac{2\epsilon}{(1-\epsilon)^2}\sqrt{\frac{2B}{1-B}}.
$$
The [rational check](scripts/wilson_cut_information.py) rounds this expression up at the largest allowed errors. The [Lean entropy weight](UnifiedTheory/Audit/Wilson820Replay.lean) verifies the one-energy inequality. Neither the threshold nor the choice of earlier time assumes that such a trace bound holds along continuum refinement.
