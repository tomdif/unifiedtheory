# A covariance bound that would exclude low Wilson energies

30 December 2026 (New York) · Proof for review · [Binary observations](WILSON_BINARY_POSTERIOR.md) · [Heat propagation](WILSON_GUARD_PROPAGATION.md) · [Lean](UnifiedTheory/Audit/WilsonNoisyBands.lean) · [Finite tests](scripts/check_wilson_noisy_bands.py) · [Record](data/wilson_noisy_bands.json)

**Follow-up on 30 December.** The [balanced patch proof](WILSON_BALANCED_PATCH.md) rules out the raw version of (8) when $b\asymp\log r$, and of (1) in the indicated sufficiently weak sampled regime. The implications below remain valid. The [three-link construction](WILSON_STAPLE_SIGN.md) rules out even the full-orbit version of (8) at $b\asymp\log r$. A [bound on entire histories](WILSON_PROBE_PATHS.md) can exclude these particular designs. [Shorter patches](WILSON_TYPICAL_ORBIT.md) survive on typical histories. The [earlier endpoint](WILSON_PAIRED_PROBE_DECAY.md) instead uses the distant predictor. The [local loop argument](WILSON_ORBIT_PATCH.md) also rules out the orbit version of (1) at sufficiently large fixed level coefficient with the hypotheses stated there. The [new variance bound](WILSON_RARE_PROBES.md#6-the-remaining-interval) raises the sufficient coefficient to six, the [dense estimate](WILSON_DENSE_PROBE_TAILS.md) shortens the bare experiment, and the [two-band argument](WILSON_REMOTE_PROBES.md) charges only prediction from distant bands.

**Further qualification on the bare test.** See the constraints on [the power saving](WILSON_PROBE_SCALE.md) and [the fixed margin](WILSON_GAUGE_PROBE_COST.md). The [proposed gauge calculation](WILSON_GAUGE_PROBE_DECAY.md) concerns an earlier comparison on wider cuts.

## 1. What remains to be bounded

Take the actual sampled $SU(2)$ field $Y=U_h$ at one fixed level $h\ge1$ on the auxiliary physical four-cube of side $P$. Write $r=P D_h$, $d=16r^4$. Use the [hypotheses for the sampled density and binary experiment](WILSON_BINARY_POSTERIOR.md#5-the-exact-sampled-marginal-at-a-fixed-level). Sample independent random coordinate indices with replacement and a separate sign of mean half the selected coordinate at each trial, using the same $Y$ throughout. Let $L_j$ be the first $j$ such trials. Use
$$
             j_0=\lfloor r^3/4\rfloor,\qquad M=\lceil T_b d\rceil .
$$
The variance matrix below is real. Its entries are ordinary two-coordinate conditional covariances of the sampled links,
$$
          \Sigma_j=\operatorname{Cov}(Y,Y\mid L_j).
$$
For a nonnegative statistic $X$ write $U_\theta(X)$ for its **average on the largest probability mass $\theta$**, splitting ties, $0<\theta\le1$. Both the random coordinates and the reported signs are included. Define
$$
     \mathcal C_\theta(r)=\frac1d\sum_{j=j_0}^{M-1}
                            U_\theta(\|\Sigma_j\|_{\rm op}).
$$
For the physical implication use the common tuning, fine-cut transfer, rectangular pressure, sampling and selection assumptions in §5. Here is a sufficient estimate for one sufficiently large admissible physical size and its fine meshes, with any fixed $0<\zeta<11/2$,
$$
       \boxed{\displaystyle
        \mathcal C_{r^{-132}}(r)\ \le\ (11/2-\zeta)\log r .}        \tag{1}
$$
Sufficiently large can depend on $\zeta$, $h$ and the fixed data. One can omit the entire part of $\Sigma_j$ at distances up to $o((\log r)^{1/4})$ and still use this test, as explained in §6. A version for several sizes uses the much larger probability mass $r^{-2}$. The same calculation also gives a finite estimate directly on the **bare** Wilson integral at every coefficient with no sampling assumptions, using $M=\lceil 2^{22}(1+b)d\rceil$.

**The orbit version of (1) also fails in the regime above.** The terminal part has an exponential upper bound proved by the two-copy argument. The variance calculation below addresses precisely the information in the earlier observations. It does not assume that observing a further bit decreases every conditional covariance.

## 2. An exact variance calculation for one trial

Let $f$ be real, $|f|\le1$, a gauge-invariant function of the field. Put $v_j=\mathbb E\operatorname{Var}(f\mid L_j)$, $m=\mathbb E[Y\mid L_j]$, $c=\operatorname{Cov}(Y,f\mid L_j)$ and $D_j=\operatorname{diag}(4-m_a^2)$. The next trial, conditional on its chosen index $a$ and its sign, changes the mean of $f$ by $c_a/(2+m_a)$ or $-c_a/(2-m_a)$ with respective probabilities $(2+m_a)/4,(2-m_a)/4$. Therefore
$$
 \boxed{\displaystyle
              v_j-v_{j+1}=\frac1d\mathbb E[c^t D_j^{-1}c].}         \tag{2}
$$
For any $f$ this conditional quadratic is at most $\lambda_j\operatorname{Var}(f\mid L_j)$ with
$$
     \lambda_j=\|D_j^{-1/2}\Sigma_j D_j^{-1/2}\|_{\rm op}
                       \le \|\Sigma_j\|_{\rm op}/3\le d/12 .
$$
Use Cauchy–Schwarz with every linear functional of $D_j^{-1/2}Y$. The last bound uses $\operatorname{tr}\Sigma_j\le |Y|^2=d/4$.

There is a smaller matrix for the invariant space. Replace $Y$ in the covariance matrix by $\bar Y=\mathbb E[Y\mid L_j,[Y]]$, with $[Y]$ the orbit under vertex gauge transformations. Keep $m,D_j$ unchanged. This preserves $c$ and decreases the matrix in the positive semidefinite order by total covariance. Either version may be used, consistently in the operator test and the proof. In particular the experiment does not require fixing a gauge to handle an orbit-invariant reading.

The gauge-averaged vector has a direct description. At fixed orbit integrate over the product vertex Haar gauges with likelihood proportional to $\prod_{\nu\le j}(1+S_\nu Y_{a_\nu}/2)$ in that gauge. If the endpoints of a link are disconnected in the graph of queried links, a simultaneous central minus sign on one component gives zero conditional mean for this link. For an edge belonging to a tree component the mean depends only on the queried data. Indeed the distinct tree links have independent Haar values given the orbit, by successive integration at leaves. The likelihood factors on disjoint components use disjoint gauges. Such rows and columns in the smaller covariance are zero. An unqueried link closing a cycle can still contribute.

In particular, if the distinct queried links form a forest, conditioning on all signs leaves the orbit law intact, even with repeated probes on those links. At $j_0$ the probability of any cycle is at most
$$
       \sum_{l\ge4} r^4\,8^l(4j_0/d)^l
           \le r^4\sum_{l\ge4}(1/(2r))^l\le1/8 .
$$
Count oriented walks for a simple cycle and assign distinct trials to its distinct links. The graph is simple and has no triangle for $r\ge4$. Since the index list is independent of the field, we have proved
$$
                    v_{j_0}\ge(7/8)\operatorname{Var}f.            \tag{3}
$$
One may also begin at zero with factor one, using every trial and dropping gauge invariance.

## 3. Allowing exceptional transcripts

For any $a\ge0$ and $0\le w\le1$ one has $\mathbb E[wX]\le a\,\mathbb Ew+\mathbb E(X-a)_+$. In particular
$$
     U_\theta(X)=\inf_{a\ge0}\{a+\theta^{-1}\mathbb E(X-a)_+\},
       \qquad
     \mathbb E[wX]\le U_\theta(X)\,\mathbb Ew
                              \quad\text{if }\mathbb Ew\ge\theta .
$$
For equality in the first formula take a threshold with $\Pr(X>a)\le\theta\le\Pr(X\ge a)$ and fill out the mass at equality. These are finite laws of transcripts.

Use $w=\operatorname{Var}(f\mid L_j)\le1$. Set
$$
     l_j=U_\theta(\lambda_j)/d,\qquad
     \gamma=\frac78\prod_{j=j_0}^{M-1}(1-l_j).
$$
For $v_j\ge\theta$, (2) gives $v_{j+1}\ge(1-l_j)v_j$. If the variance falls below $\theta$, the product through that point times the initial variance bound is at most $\theta$, and every remaining factor is at most one. Consequently
$$
 \boxed{\displaystyle
    \gamma\operatorname{Var}f\le\max(v_M,\theta),\qquad
    \gamma\ge\frac78\exp[-(4/11)\mathcal C_\theta(r)] .}            \tag{4}
$$
For the second assertion use $l_j\le1/12$ and $-\log(1-l_j)\le(12/11)l_j$. The allowance $\theta$ is paid once. There is no union bound on the exceptional outcomes at all $M$ times. The product itself can be used whenever it is stronger.

## 4. From many noisy measurements to the unobserved band law

Take a multiple $k$ of eight and $k$ disjoint time bands $B_i$ of complete spatial extent. Locations are indexed in circular order. Write $B$ for the joint list. For a bounded real $f$ of $B$ let
$$
          \mathcal E(f)=\sum_i
                \mathbb E\operatorname{Var}(f\mid B_{\ne i}).
$$
This uses the **original** band marginal and integrates out all links between the bands. Let $\epsilon_T$ bound the mean TV between the posterior law of the $k$ bands given $L_M$ and the product of its individual posterior marginals. Then
$$
           v_M\le\mathcal E(f)+4(k+1)\epsilon_T .                 \tag{5}
$$
To prove this, fix the transcript. Under a product law the variance is bounded by the sum of the individual conditional variances. Indeed in the orthogonal product expansion a nonconstant component indexed by a subset of coordinates occurs once for each index in that subset. Changing back to the true posterior costs at most four times TV for the variance and each averaged conditional variance. Each is an infimum of integrals of $(f-a)^2\in[0,4]$ over constants or functions of the conditioning list bounded by one. Average over the transcript and remove it from the conditioning in each term on the right, which can only increase the mean conditional variance. This proves (5) with a single $\epsilon_T$ for the entire product comparison.

For $u\ge1$ impose
$$
       k\ge16u,\qquad
       \gamma\ge 256u^2/k^2,\qquad
       \epsilon_G\le k^{-8}e^{-12u}.
$$
Here $\epsilon_G$ bounds the mean conditional TV from independence for any band against the remaining unconditioned bands given a sublist containing both neighbors, under the original measure. For bounded gauge-invariant real readings $f,g$ of modulus at most one on index sets at circular distance at least $k/4$, we obtain
$$
 \boxed{\displaystyle
       |\operatorname{Cov}(f,g)|
          \le 10e^{-u}+\frac{\theta+4(k+1)\epsilon_T}{\gamma}.}     \tag{6}
$$
Indeed (4)–(5) give the rate-$\gamma$ inequality directly for $\mathcal E$, with the indicated additive allowance. Apply the [single-band form of heat propagation](WILSON_GUARD_PROPAGATION.md#3-propagation-and-relaxation-at-one-time). The orthogonal projections used there preserve the invariant subspace, since they condition on whole lists of links carried to themselves by the gauge action. Thus the variance estimate is needed only on this subspace. The marginal need not factor exactly along time. The comparison in (5) concerns the posterior at the terminal trial, whereas $\epsilon_G$ concerns the original law with two neighboring bands available.

**An unconditional bare version.** On the ordinary Wilson cube take $k$ equally indexed spatial cuts at $\lfloor ir/k\rfloor$, $k\le r$, and use the bare $M$ in §1. Here $\epsilon_G=0$ by the cyclic product of the transfer kernels, including Gauss projection. The unobserved connectors are integrated separately in each time interval. By [the exponential estimate (5)](WILSON_BINARY_POSTERIOR.md#4-from-the-graph-to-the-conditional-law) take
$$
                 \epsilon_T=4 k r^3\,2^{-\lfloor r/k\rfloor}.
$$
Inequality (6) now has only posterior two-coordinate statistics of the bare Wilson measure on the right, through (4). It holds at all $b\ge0$ when the displayed size and rate requirements hold, with no continuum hypothesis.

## 5. Two routes back to the physical test

Use the [quarter-turn theorem and its physical hypotheses](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests), in particular its rough trace bound, information budget and the field assumptions in the [one-cube implication](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). All coefficients on auxiliary shapes must be those of the large reference at each cutoff. The selected physical theory and extraction are the same throughout. The tests may be applied on a common refining subsequence at the fixed size, with uniformity over extractions when required there.

**Fixed resolution.** Use $16\mid r$, fine side $s=P D_N$, $h$ fixed as in §1. Take $u=140\log P$, $w=\lceil C_h\log(2r)\rceil$ and
$$
       k=8\left\lfloor r/(128w)\right\rfloor .
$$
Keep all links with starting times within $w$ of $\lfloor ir/k\rfloor$ for each band. The intervening gaps have width at least $13w$ for large $P$. Take $C_h$ large enough, fixed independently of $P,N$. Then the following three errors can each be made at most $r^{-2000}$.

* For $\epsilon_T$ apply [the fixed-level binary comparison](WILSON_BINARY_POSTERIOR.md#5-the-exact-sampled-marginal-at-a-fixed-level), summed over the bands of total size at most $4r^4$.
* For $\epsilon_G$ use the two neighboring bands as complete separators in [the unobserved band estimate](WILSON_GUARD_INFORMATION.md#3-marginal-on-spaced-time-bands). This uses the multilevel posterior and factorization hypotheses of [separator recovery](WILSON_GUARD_RECOVERY.md).
* Require the four-target estimate V14 with the actual calendar and forward law above $h$. Simulate the four fine cuts at quarters by independent kernels from their respective bands. The joint TV error has this bound by [the four-cut comparison](WILSON_GUARD_GAP.md#2-proof-on-a-finite-cube). Use equivariant kernels, for example true local conditional marginals there, so invariant fine tests have invariant conditional expectations. This requires gauge covariance of the sampled joint law including the action on the two levels. The four quarter positions agree exactly with band centers.

Enlarge $C_h$ before choosing how large $P$ must be. With $\theta=r^{-132}$ and (1), (4) gives
$$
               \gamma\ge(7/8)r^{-2+4\zeta/11}.
$$
Since $k$ is of order $r/\log r$, this dominates $256u^2/k^2$ eventually. Also $r^{-2000}\le k^{-8} e^{-12u}$. Inequality (6) applies both to the two opposite arcs and to the two interlaced diameters, since each has support separation $k/4$. In each case the corresponding supremum on the fine cuts is bounded by
$$
          10P^{-140}
       +\frac{r^{-132}+4(k+1)r^{-2000}}{\gamma}
       +6r^{-2000}
             \ <\ P^{-128}                                       \tag{7}
$$
for sufficiently large $P$. The last TV term covers the joint expectation and the two means. The simulations are separate conditional on the actual sampled bands.

This proves both sufficient tests of the quarter-turn theorem on **one fixed** physical cube. Under all the assumptions just specified it gives selected mass at least $1/(60P)$. Consequently in a gapless selected theory satisfying the other assumptions the mesh lower limits of $\mathcal C_{r^{-132}}(r)/\log r$ must have lower limit at least $11/2$ along large such sizes. Strict slack in the coefficient permits taking the mesh lower limit in the sufficient test. The growth claim is a necessary condition. The [lower bound (2)](WILSON_ORBIT_PATCH.md#1-result-at-fixed-resolution) shows why this necessary condition alone cannot diagnose a gapless theory at fixed resolution.

**Bare lattice with larger tail probability.** At a single sufficiently large physical $P$ take $r=s$ the refining side itself, $u=140\log P$, and
$$
       k=8\left\lfloor\frac{r}{4096\log r}\right\rfloor,\qquad
       \theta=r^{-2}.
$$
Use no intermediate field. A sufficient bound is
$$
 \boxed{\displaystyle
   \limsup_{\rm mesh}\left(
       \mathcal C_{r^{-2}}(r)-\frac{11}{2}\log\frac r{\log r}
                         \right)
       <-\frac{11}{4}\log\!\left(\frac87\,256\cdot1024^2 u^2\right).} \tag{8}
$$
In fact $r/(1024\log r)\le k\le r/(512\log r)$ eventually. Thus the bare $\epsilon_T$ in §4 is at most $r^{-300}$ eventually. The lower bound (4) gives $\gamma\ge256\cdot1024^2u^2(\log r)^2/r^2$. In (6) the additive error after $10e^{-u}$ vanishes with the mesh. Since $P$ is fixed this again suffices for the quarter-turn test with slack. Here $M$ depends on the actual bare coefficient. This version has no sampled-density assumptions for the covariance comparison. The passage from the fine-cut tests to the selected theory retains its own assumptions.

**Another use of $r^{-2}$ at fixed resolution.** On the [specified sparse list of sizes](WILSON_SPARSE_CUBE_GRID.md#1-fixed-resolution-in-physical-units-suffices) use its $d_j$, starting entropy bound, grid requirements and analytic hypotheses. At each listed size use $\theta=r^{-2}$ and
$$
        u=\log(32/d_j^2),\quad
        \gamma\ge256u^2/k^2,\quad
        \theta+4(k+1)\epsilon_T\le\gamma d_j^2/4 .
$$
Use the $\epsilon_G$ requirement of §4 and four-cut simulation error $\le d_j^2/32$. Then (6) plus the simulation error times six gives the required arc bound $d_j^2$. At fixed $h$, (1) with $\theta=r^{-2}$ in place of $r^{-132}$ implies these numerical conditions on all sufficiently late doublings with the same band choices. In fact $u=O(\log(j+1))$ and $r$ grows exponentially in $j$. The earlier part of the list must also be covered. Its resolution and initial entropy bound depend on the starting size. This last inference does not authorize dropping an arbitrary number of tested sizes from that argument.

## 6. The distant part and the missing inequality

Write $N_j$ for $\Sigma_j$ with all blocks farther apart than $\rho$ set to zero, where blocks are the four coordinates of a link and distance is the maximum distance between starting sites. Each covariance block has operator norm at most one by Cauchy–Schwarz on bounded quaternions. This remains true for the gauge-averaged version. Thus
$$
        \|N_j\|_{\rm op}\le 4(2\lfloor\rho\rfloor+1)^4 .
$$
Use the row and column sums of block norms on vectors of block lengths. Since $M/d$ is bounded at fixed $h$, replacing $\|\Sigma_j\|_{\rm op}$ by $\|\Sigma_j-N_j\|_{\rm op}$ in $\mathcal C_\theta$ costs $o(\log r)$ whenever $\rho=o((\log r)^{1/4})$. This uses only the triangle inequality and translation by constants in the upper average. It does not assume positivity of the truncated matrix. The [local reading at fixed resolution](WILSON_ORBIT_PATCH.md) and [bare lower bound (16)](WILSON_STAPLE_SIGN.md#deleting-nearby-covariance-entries) survive such a deletion in their respective regimes.

There is a lower bound on the *probability* of a large eigenvalue if the physical implication fails. Write $J$ for an independent uniform index among $j_0,\ldots,M-1$, $T=(M-j_0)/d$ and $X=\|\Sigma_J-N_J\|_{\rm op}$. For any $a\ge0$,
$$
   \frac1d\sum_{j=j_0}^{M-1} U_\theta(\|\Sigma_j-N_j\|_{\rm op})
               \le T\left[a+\frac{d}{4\theta}\Pr(X>a)\right].       \tag{9}
$$
Indeed the Frobenius norm after dropping entries is bounded by the original Frobenius norm, at most the trace $d/4$ for the positive matrix. Apply the positive-part bound of §3. For example, at fixed resolution (1) and its contrapositive force $\Pr(X>(2/T)\log r)\ge 10\theta\log r/(Td)$ eventually in the gapless case, with $\theta=r^{-132}$, for sufficiently fine meshes at each sufficiently large size. Use a lower bound $4.5\log r$ on the left of (9) after the truncation and the small mesh slack. This is a very small necessary probability.

There is an obstacle to bounding the earlier trial counts by a trace argument alone. For each coordinate $i$, applying (2) to $f=Y_i$ gives
$$
      \frac{1}{d}\sum_{j<M}\mathbb E
             \sum_a\frac{(\Sigma_j)_{ia}^2}{4-m_a^2}
                   \le\operatorname{Var}Y_i .
$$
Here $m$ is evaluated at the current $j$. Summing yields $d^{-1}\sum_{j<M}\mathbb E\|\Sigma_j\|_F^2\le d$. This allows a large direction that changes with the observations. Even a fixed unit direction chosen before the observations misses the supremum in the operator norm. An upper estimate must control the directions selected **after** seeing the data and their probability tails. The [gauge-flip obstruction](WILSON_BALANCED_PATCH.md) shows why controlling those directions in the raw matrix can fail.

## 7. A gauge theory where the missing estimate fails

The [auxiliary gauge action](WILSON_GUARD_COUNTEREXAMPLE.md#2-a-smooth-periodic-action) gives a check on the size of the missing step. On its even $r$ cubes, let $f,g$ be the [spatially invariant signs](WILSON_GUARD_COUNTEREXAMPLE.md#4-spatially-invariant-bits) on opposite cuts. Its sign and contour estimates give $\operatorname{Var}f\to1$ and $\Pr(f\ne g)\le C e^{-cr}$. This action differs from the isotropic Wilson action.

For this example the terminal estimate holds with $M=\lceil T d\rceil$ for a sufficiently large constant $T$. Here is the justification. Its log interactions are finite in number per link, smooth with bounded second derivatives of fixed finite-support extensions, and of bounded range. In the indicated product of factors the logarithms are smooth even on the real unit balls, since each argument of the log is bounded below by $1-\lambda>0$. On a clean support the midpoint comparison as in [the binary proof](WILSON_BINARY_POSTERIOR.md#3-the-two-copy-cancellation) costs at most $C_0\delta^2$. At bad links include their stars of all incident supports. The number of choices per graph step, sizes of the stars and their diameters are bounded by fixed constants. First choose $\delta$ small and then $T$ large in (3) of that argument to put the step cost below $1/2$. This gives exponential terminal TV decay uniformly in $r$.

In particular $\mathbb E|\operatorname{Cov}(f,g\mid L_M)|$ is exponentially small, including the polynomial cost of the cut size. Consequently
$$
 \begin{aligned}
   v_M&=\mathbb E\operatorname{Cov}(f,g\mid L_M)
                +\mathbb E\operatorname{Cov}(f,f-g\mid L_M)\\
       &\le C'e^{-c'r}+4\Pr(f\ne g).
 \end{aligned}
$$
For the last term center the first factor only. For **any fixed** $a>0$ take $\theta=r^{-a}$. Eventually $v_M<\theta$. Combining (3) and (4), including their smaller orbit matrix version, gives
$$
          \mathcal C_{r^{-a}}(r)
             \ge \frac{11}{4}
                    \left[a\log r+\log\big((7/8)\operatorname{Var}f\big)\right].
                                                                    \tag{10}
$$
The growth persists after discarding matrix blocks at distances $o((\log r)^{1/4})$ by §6. Thus the upper bound being sought cannot follow just from exact local separation, gauge invariance, bounded positive smooth factors, positive time transfer and successful decay at the final observation. A proof needs more specific properties of the Wilson dynamics.

## 8. Checks and scope

* The [direct randomized measurement estimate](WILSON_DILUTE_INFORMATION.md) bounds the total information about the gauge orbit from both sides through $r^4/64$ probes on the original integral. The [sparse prediction proof](WILSON_FIRST_BINARY_LOOPS.md) uses the project's exterior prediction for a single weak-coupling plaquette to remove the first $o(r^3 b^{5/4})$ probes in the bare test in the stated growth regime.
* The [finite replay](scripts/check_wilson_noisy_bands.py) checks the pair-log oscillation using integer quaternion arithmetic in 6,400 exchange masks, and the conditional density swap in 24,352 positive pieces on two sign faces. It also verifies the isolated square amplitude on 1,280 combinations of labels and holonomies, using all $8^4$ vertex assignments from the quaternion group for each holonomy. This finite subgroup has the required second moments and conjugation average. The short-component ratio controls include repeated probes.
* Three finite central sign laws on a square use 8,361 grouped prefixes each through eight trials. Their variance recursions and upper-tail tests with a row bound are rational. The eigensystem comparisons are floating point checks. Among 512 binary band tests modulo sign, 34 violate the direct product variance inequality without the TV allowance. The [record](data/wilson_noisy_bands.json) contains counts and constants.
* The [Lean source](UnifiedTheory/Audit/WilsonNoisyBands.lean) and [axiom list](scripts/CheckWilsonNoisyBands.lean) check 39 finite deductions. These include the bit update, multiplicative iteration with one variance allowance, graph constants, square coefficient and the scalar prediction comparison. The graph exchanges, probabilistic and analytic estimates, prior Wilson inputs and continuum passage are outside the formalization. The examples do not measure (1) or (8).

Run from the project root.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_noisy_bands.py | diff -u data/wilson_noisy_bands.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_noisy_bands.py --lean
~~~
