# An exact extended representation through the weak-coupling steps

23 December 2026 AST · Conditional proof for review · [The main flow](WILSON_SYM27_MARKED_FLOW.md) · [Local errors](WILSON_SYM27_LOCAL_ERRORS.md) · [Rectangular expansion](WILSON_SYM27_RECTANGLES.md)

## 1. Statement

Assume the analytic and counting inputs of §§1–6 of the main flow, including the real compact estimates, extensions on the regular cover and action reserve. The argument here concerns **iteration of the errors**. The stationary and perturbative estimates on which the main flow depends remain proposals for review. Use the same $SU(2)$ Wilson measure, positive normalized transitions, compensated parameter $x_i=b_i+O(1)$ with $x_i-x_{i+1}\ge\sigma>0$, and runs
$$
              b_i\ge b_*,\qquad \min_\nu m_{i,\nu}\ge C_* b_i
                         \qquad(0\le i\le k).                         \tag{1}
$$
The periods divide exactly at every step. Enlarge both constants as necessary below.

For sufficiently large fixed $D$, there are constants $H,\lambda>0$ with $H\lambda=D$ and the following representation. Use (4) of the main flow with each label mass replaced by its record kernel of §1 of the local error calculation. Denote the resulting measure on links, compatible labels and records by $\widehat{\mathcal W}_i$. Its marks are the union of the prescribed marks in its labels. The marked Wilson marginal $\nu_i$ is exactly the projection onto links and marks of
$$
  d\widehat\nu_i=K_i \exp(U_i^{\rm err})\,d\widehat{\mathcal W}_i,
       \qquad U_i^{\rm err}=\sum_B u_{i,B},\qquad
                  {\cal E}_{b_i}(U_i^{\rm err})\le e^{-D x_i}.         \tag{2}
$$
Here $\mathcal E$ is (1) of the rectangular expansion, with deterministic envelopes, and $K_i$ is the scalar in (2) of the main flow at its chosen accuracy. Its logarithm is linear in volume. A support $B$ reads the physical links based in $B$ and the records and discrete descriptions found at those cells. A large object can be read at any one of its occupied cells, with the convention of §1 of the local error calculation. The support estimate is therefore on the extended variables. It is not a continuity assertion for the action obtained by eliminating every record.

The reverse step given the extended output is sampling from $\mathbb P$ of the local error calculation with tilt proportional to $e^\Delta$ in (1) there, followed by the stated reconstruction and restoration of the tree gauges. In particular (4) and the conditional occupancy bound of [the gas comparison](WILSON_SYM27_DECORATED_GAS.md#2-conditional-probabilities-in-the-discrete-sum) apply to its free entries. There are constants $s,B_1>0$ independent of level and of the fixed output such that, writing $t_C$ for the occupancy majorants,
$$
       \sup_v\sum_{C:\ v\in S_C}t_C e^{s b_i j_C}\le e^{-s b_i},
        \qquad \operatorname{diam} S_C\le B_1 b_i j_C .               \tag{3}
$$
Decrease $s$ from the activity estimate to cover the cost $e^{\rho|S_C|}$ there. The diameter here can use ordinary periodic maximum distance.

## 2. Order of choices

Let $C_0=4^4 256^8$ from (3) of the rectangular calculation. Take $D>1$ large enough that $e^{D\sigma}>128 C_0$. Use the main calculation at accuracy $10D+20$ with the choices of [the local error proof](WILSON_SYM27_LOCAL_ERRORS.md). This fixes finite collar multiples, the grades, the compact Hessian estimates and the grade suppression available in the free gas. Then take $\lambda$ sufficiently small and $H=D/\lambda$ sufficiently large that

* the rates $1.7\lambda,1.5\lambda$ are permitted in the [tilted compact comparison](WILSON_SYM27_TILTED_MIXING.md) and gas comparison, and (3)–(4) of the local error proof hold,
* projection of an earlier error needs an extra collar at most $H b_i/1024$ in output units, including rounding and the reading radius of the finite center,
* the additional dependence of an integration over $X$ on the background fits a collar of radius $H b_i/256$.

The last two choices are justified below. They do not require a collar proportional to the support width of the earlier error. Choose $C_*$ large compared to $H$ and the embedding requirements at all retained low grades. Finally take $b_*$ large. In particular the caps used in the rectangular calculation at the output are at least $10H b_i$.

## 3. Induction

At initialization use the last paragraph of the local error proof. Suppose (2) holds at the input. Expand exactly the nonnegative factors of the main calculation in the integrand. Condition on the output flags, on the retained family they yield, and on its records. All remaining choices and continuous variables, after using the independent component marginals and factoring out their masses, have law $\mathbb P$ before the correction. This is the component bijection of §4 of the main flow with the indicated vector marginals left unintegrated. In particular the compact complement is a **conditional probability**, so its normalization does not multiply the mass of a component. Formula (1) of the local error proof restores every factor prior to processing the free logarithm.

For a subset $X$ of output cells freeze all unpinned vectors outside $X$ at zero. The fixed retained records and their pins are kept everywhere. Permit free components only with $S_C\subset X$. Give each term of $\Delta$ its stated support and use only the terms with support inside $X$. For $U_i^{\rm err}$ project each support, padding by the fixed radius needed to read physical input links from $\bar U$ and the local vectors or exceptional links. Old labels and their records at those links are available at the projected cells. There is no need to follow a label to its other occupied cells to get these data. For the fresh terms use the balls and finite readings of §3 of the local error proof. Define
$$
              F(X)=\log\mathbb E_{\mathbb P_X} \exp\Delta_X .          \tag{4}
$$
The record measures and activities of any permitted free component remain those computed on its original enlarged set, even when part of that enlargement lies outside $X$.

By (6)–(7) of the rectangular calculation and (3) of the local error proof,
$$
 \begin{split}
    |F(X)|&\le |X|\,(16 e^{-D x_i}+e^{-3D b_i}),\\
    \sup_v\sum_{B\ni v}(1+|B|)e^{1.7\lambda d_B}
                                  \|\Delta_B\|_\infty
       &\le e^{-0.1D b_i}+e^{-3D b_i}.                               \tag{5}
 \end{split}
$$
The envelope for a sum inside $X$ in the first line uses allocation over the preimage of $X$, including the factor 16 just once. In particular the hidden tilt satisfies the compact hypothesis with some fixed $\eta>0$. Now (9) of the gas comparison proves the second bound of (2) of the rectangular calculation with rate $1.5\lambda$.

For the background dependence of (4), every varying term of the regular potential (6) of the [compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#4-a-reference-with-a-specified-output-mask) has finite data and interaction radius $C N$. All other terms cancel from a conditional probability. This includes contributions depending only on retained fixed values. The free components inside $X$ test the retained family up to the exclusion radius, and the integral for any one of them uses only its footprint plus the fixed data collar of §6.1 of the main flow. Its nested records have the same physical dependence because the readings of old kernels are already included in the footprint. All raw errors in $\Delta_X$ include their full data readings in their assigned supports. Thus the extra collar of $X$ costs only a fixed multiple of $b_i$ determined before $\lambda,H$. These observations justify both collar choices in §2.

Apply the rectangular expansion to $F$. At the full torus its exponential is precisely (2) of the local error calculation. The remaining free log and contact calculations give $K_{i+1}$, the new main measure and the extra $J_{\rm out}$ in §4 there. Set
$$
                   U_{i+1}^{\rm err}=F(\text{torus})+J_{\rm out}.
$$
Then
$$
 \begin{split}
  \mathcal E_{b_{i+1}}(U_{i+1}^{\rm err})
   &\le C_0(16e^{-D x_i}+e^{-3D b_i})
                       +e^{-1.2D b_i}+e^{-2D b_i}\\
   &\le e^{-D x_{i+1}}                                                \tag{6}
 \end{split}
$$
for all sufficiently large $b_i$. The new numerical majorants can be taken to be precisely those of the rectangular proof and the log tails. In particular no factor of $b_i^p$ is used on the first term at each step. For finite nonzero backgrounds the algebra gives equality of measures. At vanishing label weights use the unnormalized kernels and the common zero-support identities. This proves (2).

The same calculation disintegrates the original positive expansion at a pair of adjacent levels. The factors introduced after integrating out the free variables depend only on the retained output, so they cancel out of the conditional law of those variables. The reverse sampler described after (2) follows, and integrating it against $\widehat\nu_{i+1}$ recovers $\widehat\nu_i$ because the forward physical and mark transition has total mass one. This argument also allows one to compose a finite number of the reverse kernels without postulating a new stochastic dynamics for the Wilson field.

## 4. Matching arcs of different time periods

We record the locality property needed to cut and rejoin circles. It is stronger than using cover formulas just for bounded grades. Compare equal spatial tori and two time periods $t,2t$ at the current level, with all earlier lengths doubled accordingly. A translation in time at this level lifts to twice the translation one step earlier. Cuts will only be made across bands containing no occupied cells of retained footprints.

**Geometry of records.** There is a constant $A$ such that each footprint is connected by steps of length at most $A b_i$ and its fixed data collar and exclusion distance are at most $A b_i$. Choose the elementary reading sets of §4 of the main flow to be balls or the whole indicated neighborhoods of projected sets. This can include their interiors even at unneeded slots. Initial connected sets satisfy the assertion. Under projection an earlier step shrinks by two up to rounding, the extra neighborhoods can be connected to their centers, and joining components adds steps of at most $R$. Use $b_i/b_{i+1}\le11/10$ and increase $A$ once. The cover and diameter bounds in the main flow still apply. In addition all ancestor footprints of a label project into it, and the sum of their grades at any one earlier level is no greater than its grade. The latter follows by the definition of the new grade, since each old retained label is counted with at least its whole grade.

An isolated retained label on an unchanged arc with empty end bands of width much larger than $A b_i$ transports to the same arc on the other ring with identical kernel, including its numerical multiplier. One may cut through the bands and use the translated coordinates of the arc. To verify this, every discrete choice contributing to the label, including the earlier neighborhoods projected into it, is in the unchanged part. Connections and membership are tested over fixed ranges at their own levels. Earlier footprints sit inside the doubled arcs with doubled margins, up to bounded rounding. The margin needed for data at an earlier step is at most a fixed multiple of $b_j$ there. The geometric scaling of the margins covers these requirements since $b_j/b_{j+1}\le11/10$. In the integral on $D_C$ all varying terms and their data collars are unchanged. Constants from farther sites cancel. The multiplier from (9) of the gas proof tests only low-grade contact indices in fixed neighborhoods of the footprint, with the same numerical majorants on their lifts. Their sum is identical after transport. This proves the assertion by induction, even for grades too large to have cover formulas on a single small ball. The argument applies to free entries confined to the interior of a matching arc as well. Time coordinates are relabeled on all the ancestral records. No summation over fresh copies of those records is involved.

**Short supports.** Use the same envelope prescriptions for terms on both systems, and give projections of earlier errors at least a one-cell collar. A term of (2) on an interval in the time axis of length at most $\lfloor t/4\rfloor$ has the same formula on the two systems when the data and record readings there match, with coordinates relabeled. Here the term is indexed by the construction, including any endpoints in (5) of the rectangular argument. We give the details to address possible period dependence.

* The initial tails and the output tails in §4 of the local error proof use identical cutoffs and short readings. For a high-grade cluster assigned a ball, every contributing free component and its data are confined to that ball with the required local margins by using a sufficiently enlarged coefficient for its radius. The same catalog and incidence tests apply there. This includes clusters with repetitions.
* In the short time direction a packed term of (5) of the rectangular argument uses only ordinary intervals, with no upper cutoff active. Only the other axes can use closing functionals or clipped endpoints, and those periods coincide. For $F(X)$ on any such subinterval, compact conditioning, the activity and record integrals for $S_C\subset X$, the exclusion tests and the fresh terms of $\Delta_X$ use the data inside the stated enlarged support. If an action or marginal telescope terminates when its ball fills the torus, it can equally be continued with zero increments. All its increments actually reading the entire time circle have full time support. The priority averages on shorter readings only use the common local variables.
* An earlier projected support included in $X$ had time width at most twice that of $X$ in the input. This is at most the earlier cap for the shorter input period, since $2\lfloor t/4\rfloor\le\lfloor 2t/4\rfloor$. A promoted whole time axis could not enter. Thus the induction on short support formulas applies to every included earlier error. The readings of earlier labels are available on the matching records, with the same earlier choice of translations.

Use envelope and clipping rules on these short terms which do not involve the time period, for example the bounds in §3 of the rectangular argument with the actual widths of short axes and the common lengths of the other full axes. The proof of (6) used such bounds. When a fixed record extends beyond the comparison patch, its data are identified by transport of the entire label on its arc as above. Distances to its sites needed in local tests can be read in the stated collars. All these statements concern matching physical fields and records, with no smallness requirement on their values.

**A cut estimate.** Suppose two separate $t$-rings are joined into a $2t$-ring by the suffix exchange of [§6 of the switch argument](WILSON_SYM27_SWITCH.md#6-the-switch-and-its-inverse), at a position with empty bands of width $>10A b_i$ in both rings. Take $t\ge10H b_i$ and increase the empty width when necessary for the fixed contact collars. Transport the complete records. All label kernels, their numerical multipliers, admissibility of the discrete family and optional factors are preserved exactly. Indeed factors requiring contact vanish near the joins and all others have matching neighborhoods. The link invariant $I_i$ must be checked separately at the new adjacencies.

Writing $m^3$ for spatial volume at this level, the change of the **sum** of the error interactions satisfies
$$
          |\Delta_{\rm cut} U_i^{\rm err}|
                \le C m^3(1+H b_i+\lambda^{-1})e^{-D x_i}.            \tag{7}
$$
Allocate each term as in (1) of the rectangular proof. At a site at time distance $r$ from the nearest changed adjacency, all short time intervals containing the site with length at most $\min(r,\lfloor t/4\rfloor)$ have matching contributions. Other terms at this site have $d_B$ at least $\min(r,\lfloor t/4\rfloor)-1$. By (2) their allocated sum is bounded by $e^{-D x_i}$ times
$\exp[-\lambda(\min(r,\lfloor t/4\rfloor)-1-H b_i)_+]$. Sum over slices, allowing the two sides and both copies. The plateau contributes at most $C t\exp[-\lambda(\lfloor t/4\rfloor-1-H b_i)]$, bounded by $C(1+H b_i+\lambda^{-1})$ under the length assumption. This proves (7). The quantity on the right is independent of the length of the time cylinder.

The representation is exact at arbitrary finite periods satisfying (1), subject to the analytic inputs at the start. Obtaining small cut cost still requires finding suitable bands and controlling the ordinary action at the seam. Also (7) contains the spatial volume. It does not imply a uniform infinite-volume bound on its own.

## 5. Formal checks

[Twelve Lean lemmas](UnifiedTheory/Audit/WilsonExactFlow.lean) include the gas activation identity, the endpoint telescope with arbitrary window sizes, allocation of support weights, the two exponent comparisons, the finite induction and the variance estimate for independent flags in [the reverse sampling argument](WILSON_SYM27_QUIET_SLICES.md). The [axiom audit](scripts/CheckWilsonExactFlow.lean) reports only `propext`, `Classical.choice` and `Quot.sound`. These are checks of finite deductions. They do not establish the analytical bounds on the compact law, the projected actions or the Wilson measure.

[Finite arithmetic controls](scripts/wilson_sym27_exact_flow.py) test 153 circle closures, 204 full sums of packed intervals and 64,088 endpoint differences on arbitrary integer-valued set functions. The [saved run](data/wilson_sym27_exact_flow.json) also checks 384 orderings and pin assignments in a correlated binary model, 192 changes of integration domain with a gas of records and 1,022 independent flag patterns. All identities use integer or rational arithmetic. Rerun with `python3 -B scripts/wilson_sym27_exact_flow.py`.
