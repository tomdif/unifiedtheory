# Iterating the marked integration at prescribed exponential accuracy

23 December 2026 · Research proof for review · [One insertion](WILSON_SYM27_INSERTIONS.md) · [Gas estimates](WILSON_SYM27_GRADED_GAS.md) · [Linear transport](WILSON_SYM27_SMALL_SOURCES.md)

## 1. Statement and dependencies

Use a periodic four-dimensional $SU(2)$ Wilson lattice, probability Haar measure and bare action $B S_W$. Use the modified **normalized** auxiliary transitions of [the quiet test](WILSON_SYM27_QUIET_TEST.md) with fixed finite $\alpha\ge4$, prescribed $b_i$ of [the triangular recursion](WILSON_SYM27_FINITE_ORDER.md) starting at $b_0=B$, and pin strength $\alpha b_i$. Put $M_i=M_0/16^i$, $m_i=m_0/2^i$ for site count and shortest period. All periods must divide exactly under the indicated doublings. Write $\nu_i$ for the unnormalized pushforward density in the level-$i$ links and marks, relative to Haar and counting measure, including the deterministic initialization at level zero. Its total mass is the original Wilson integral.

The argument below depends on the stationary analytic construction, the compact response, the regional action comparison and the linked integral and counting estimates. It has not had a full independent proof check. We state the conclusion so the roles of the various exponents can be tested separately.

**Claim.** Fix $D>0$. For sufficiently high fixed perturbative order there exist finite $b_*,C_*$ and $c>0$ such that, along any run with
$$
                     b_i\ge b_*,\qquad m_i\ge C_* b_i,                 \tag{1}
$$
there are volume-independent real constants $d_i^g$ per output site, additional regular densities and a positive marked representation $\mathcal W_i$ defined below. For $0\le j\le k$,
$$
 \begin{split}
    e^{-\mathfrak E_j} K_j\mathcal W_j
         &\le \nu_j\le e^{\mathfrak E_j} K_j\mathcal W_j,\\
    \mathfrak E_j&\le C\sum_{i\le j}M_i e^{-D b_i},\\
    K_0&=1,\qquad
    K_{i+1}=K_i\mathcal N_{b_i}
       \exp[-M_{i+1}(c_i(b_i)+d_i^{\rm rem}+d_i^g)] .                 \tag{2}
 \end{split}
$$
$\mathcal N_b$ includes the appropriate volume as in [the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#1-a-partition-of-the-actual-haar-integral). For comparison with the previous steps use $L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum_y f_{i,y}^\#$ with the compact prescription, $I_i$ from the quiet test. The representation satisfies
$$
 \begin{split}
      \mathcal W_i(U,\Gamma)&\le I_i(U,\Gamma)
                                 \exp[-L_i(U,\Gamma)+C M_i e^{-c b_i}],\\
      \mathcal W_i(U,\varnothing)&= I_i(U,\varnothing)
                  \exp\left[-L_i(U,\varnothing)-\sum_{y,k}g_{i,k,y}^\#(U)\right],
       \qquad \sum_k\|g_{i,k}^\#\|_\infty\le C e^{-c b_i}.             \tag{3}
 \end{split}
$$
Here and below an empty product or family contributes one. The exponents in (2) and (3) have different meanings. $D$ can be taken larger than the rate of growth of volume under refinement. The much smaller $c$ controls the size of terms **retained** in $\mathcal W_i$. Replacing that representation by its upper bound at every step would lose the assertion about $D$.

## 2. Inductive data

Write $x_i$ for the compensated parameter, $x_i=b_i+O(1)$, $\sigma\le x_i-x_{i+1}\le2\kappa$ with $\sigma=\kappa/2>0$ for large $b_i$. Use the constants in [§2 of the gas proof](WILSON_SYM27_GRADED_GAS.md#2-numbers-for-one-decreasing-parameter-step) with its $c$ no greater than the per-event cost in (4) of the insertion proof and the initial per-center cost below. In particular $r_j=\delta(j+1)$ and the fixed grade cutoff $K_{\rm max}$, denoted by $K$ when no confusion with the normalization arises, satisfies $\delta K_{\rm max}>D+4$. Use accuracy $D+3$ at the local comparison stages, increasing it further if necessary to combine a fixed number of errors. The constants determining the action reserve and the chamber radii can be fixed before $D,\delta,K_{\rm max}$ and any large spatial radii. All spatial multiples of $b_i$ below are rounded up.

At a given level the representation is
$$
 \begin{split}
 \mathcal W_i(U,\Gamma)={}& I_i(U,\Gamma)
       \exp[-L_i(U,\Gamma)-\sum_{y,k\le K_{\rm max}}g_{i,k,y}^\#(U)]\\
       &\cdot\sum_{\mathcal P:\,\bigsqcup_{P\in\mathcal P}\Gamma_P=\Gamma}
           \left(\prod_{P\in\mathcal P} z_P(U)\right)
                       \prod_q(1+\psi_q(U,\mathcal P)).                \tag{4}
 \end{split}
$$
The sum is over compatible families. The following specifications include the support conventions needed for the induction.

* A retained label $P$ carries a nonempty mark set $\Gamma_P$ inside a footprint $C_P$ and has grade $j(P)\ge|\Gamma_P|$ without an upper cutoff. Distinct labels in a family must have footprints at distance greater than $R_i^{\rm old}$, bounded above and below by fixed positive multiples of $b_i$. The nonnegative gauge-invariant weight $z_P$ is a function of the physical links within $C_0 b_i$ of that footprint. It may vanish or be only measurable. Use constants $z_P^*\ge\sup z_P$ with
$$
                 \sup_u\sum_{P:\,u\in C_P,\ j(P)=j} z_P^*
                                           \le e^{-r_j x_i}.          \tag{5}
$$
Here $u$ denotes a cell. Each footprint can be covered by at most $j$ balls of radius $C_\infty b_i$ and has diameter at most $C_\infty j b_i$. We also keep sharper finite bounds for the first $K_{\rm max}$ grades, specified in §6.
* An optional factor $\psi_q$ is nonnegative, indexed by a grade $1\le k\le K_{\rm max}$ and a spatial anchor. It reads physical links and the intersection of retained footprints or their mark sets with a prescribed patch of radius $H_k b_i$. It can test which labels touch, including their count, and vanishes with no contact. Its suprema over compatible families at fixed anchor and grade sum to at most $e^{-(r_k-\delta/8)x_i}$. In particular it is enough to have a polynomial in $b_i$ times $e^{-r_k x_i}$. All dependence on other labels must be visible through these local tests.
* $g_{i,k}$ is defined by (2) of [the small-source proof](WILSON_SYM27_SMALL_SOURCES.md#1-the-two-spatial-estimates) on the regular cover, with $\beta=r_k$, and has the bounds (4) there. Its actual evaluation on arbitrary fields uses the largest allowed clamped cube capped at $G_k b_i$. It has absolute bound $a_{i,k}=e^{-r_k x_i}$. Its values can be discontinuous on this extension. The sizes of the new sources in its recursion will be verified below.
* Small labels, the optional factors and the smooth densities have common translation-covariant formulas on the cover. Each torus uses the same formulas on embedded patches. For grades above $K_{\rm max}$ one can simply keep the actual torus labels. These may wrap. Every label set at each finite stage can be taken finite on each torus. At a retained grade the list lengths in (3) of the gas proof are finite. Integration of the physical variables is already included in the label weights.

Equations (3) follow from these specifications. In fact the optional product costs at most $\exp(C M_i e^{-c b_i})$ and the sum over arbitrary subfamilies of all retained labels costs at most $\exp(\sum_P z_P^*)$ with $\sum_P z_P^*\le C M_i e^{-c b_i}$. The restriction to a particular $\Gamma$ can only decrease this upper bound. At no marks there is just the empty family, and all optional interactions vanish.

## 3. Initial state

At level zero use no $g$ or optional interactions. Impose $\Gamma=D_0^{\rm test}(U)$ by the exterior $I_0$ and checking the exact decisions inside the boxes of $\Gamma$, including at the centers. Use the finite-range taper in $\mathcal B_0$ at logarithmic cost $\le M_0 e^{-(D+1)b_0}$. On the allowed configurations
$$
                     S_W-\mathcal B_0^{N}\ge c_{\rm in}|\Gamma|
$$
with $c_{\rm in}>0$. This follows from the omitted face price at the witnessing site in §4 of [the quiet test](WILSON_SYM27_QUIET_TEST.md#4-the-energy-and-the-smooth-extension-of-a-free-event). Outside the boxes $\Phi\le E$ even where it is negative. Replacing a taper beyond its cutoff by zero therefore preserves the bound. Partition $\Gamma$ into connected components at a distance larger than twice the range of the tapers, decision collars and truncated neighbor penalties. Use this distance for $R_0^{\rm old}$. Each component is a label of grade its size, with footprint precisely its set of sites. The difference of actions and all interior decisions split over these components. Use their individual exponential factors and decisions for $z_P$, setting a weight to zero if its tests fail. The per-center bound then holds also for the individual factors. Each connected set through a site of size $j$ has a spanning tree with a depth-first walk of length $2(j-1)$ using steps among at most $C b_0^4$ displacements. This gives at most $(C b_0^4)^{2(j-1)}$ possibilities. With $c\le c_{\rm in}$, (5) follows for large $b_0$. The initial normalized comparison is (2).

## 4. One step, before the logarithm

Fix $V,\Gamma'$ at the output with $I_{i+1}=1$. For fixed incoming $\mathcal P$ the input marks are exactly their union. Expand the optional product, and expand each $e^{-g^\#}$ by (10) of the gas proof, taking out the constants $e^{-a_{i,k}}$. Use also the compact split on all free coordinates. The resulting labels for a summand are as follows, in output units.

| Choice | Grade | Reading set |
|---|---:|---|
| Each prescribed center of $\Gamma'$ | $1$ | A fixed multiple of $b_i$ about the center |
| Each designated link of $T$ | $1$ | A fixed multiple of $b_i$ about its cell |
| Old retained $P$ | $j(P)+|\Gamma_P|$ | Project its footprint enlarged by a fixed multiple of $b_i$ in input units |
| Selected smooth label at $y,k$ | $k$ | Project the clamping cube and include its cell |
| Selected optional $q$ of grade $k$ | $k$ | Project the full data and contact patch |

Enlarge all these sets by the fixed cell stencil where needed. With these choices require the sets to include **all** the physical input and vector readings in [§3 of the insertion proof](WILSON_SYM27_INSERTIONS.md#3-making-the-readings-local), including the dependence of a discrete decision on neighboring marks. For an old $P$ include the projections of the earlier exclusion collar and of the exceptional readings about $\Gamma_P$. For a prescribed output center include the data margin in that proof, so that a separated free term has exactly the quiet extension there, with cutoff one. These extra enlargements are fixed multiples of $b_i$ depending only on the model estimates and chosen separation accuracy. In particular they need no multiple of the grade-dependent $G_k,H_k$ in the enlargements of the newly charged sites.

Join labels when their sets $S$ are at distance at most $R=C'_D b_i$, with $C'_D$ as in the relative density comparison. Every compatibility test between old labels is internal to a component. The optional factor for a selected $q$ can be evaluated from this component alone, since every label it could read intersects its contact region. Reject an impossible component locally, including a selected optional factor with empty contact. Every interaction with prescribed output centers, including the local sum of normalization discrepancies, is included in the same component as the affected labels. A bit used by several decisions is integrated only once. The remaining indicator outside these regions is exactly the exterior $I_{i+1}$. This is the reason to keep it as a factor of (4).

Use the product of the independent local conditional integrals from §3 of the insertion proof. The error is at most $M_{i+1} e^{-(D+1)b_i}$ in logarithm, including the local action and normalization replacements. In the lower bound the same prescription works also at zero summands, by the two-sided density comparisons. For clarity, if a purported retained label is considered separately on a background where the required local upper amplitude conditions fail, give it weight zero there. This is a local test on its entire data collar, allowing for its own output marks. On an admissible family the test holds since marks from any separate component cannot enter the collar where their coverage matters. For a free component use the smooth cutoff extension, which agrees whenever it is compatible with this family. This makes the free weights independent of which remote retained labels are present.

A component containing one or more of the prescribed centers is a new retained label. Its new mark set is precisely the subset of $\Gamma'$ in it and its footprint is the union of its reading sets. Other components are free. Component grades are sums of the indicated grades. Compatibility is separation of the new footprints by more than $R$, which is $R_{i+1}^{\rm old}$ for the next step. The assignments give an exact bijection of the discrete choices, after inconsistent terms are assigned zero, with a compatible family partitioning $\Gamma'$ and a compatible collection of free components avoiding this family. Indeed the connected components of a chosen summand are unique. Conversely separated components have no shared token or untested contact and their unions reconstruct the summand. Continuous variables have been integrated in each component. There is no factorial in this bijection on sets of distinct labels.

The absolute activity of each component is bounded by the product of the majorants of §2 of the gas proof. This is (4) of the insertion proof with the old $z_P^*$, the optional bounds and $3a_{i,k}$ for the smooth labels. The exceptional cost there is for exactly $|\Gamma|+|\Gamma'|+|T|$. A component with no such choices uses its probability normalization alone. For bounded total grade the free integrals satisfy the same estimates through three external derivatives with a fixed polynomial cost by §5 of that proof. The derivative calculation does not require differentiability of any old $z_P$ or $\psi_q$. The geometry verified in §6 below makes the hypotheses (1) of the gas estimate valid after weighting. Consequently (7) there proves (5) on the new retained labels, even before the decreasing one-label multipliers below.

## 5. One step, after summing free components

Apply (8) of the gas calculation at fixed new retained family. The discarded log tail is at most $M_{i+1}e^{-(D+1)b_i}$ uniformly in the family. Keep the second sum there as contact corrections, with grade equal to the full cluster grade. In its first sum split only a single selected smooth label alone by (11) there, putting the quadratic part at twice its grade and discarding that part if the new grade exceeds $K_{\rm max}$. This last error is bounded by $C M_{i+1}\sum_{2k>K_{\rm max}} e^{-2r_k x_i}$.

Assign each remaining nonlinear term of grade $k$ to one anchor of its footprint by a translation-covariant rule on the cover, for instance its lexicographically least site. In an embedded patch first lift the whole connected support, which is unique up to translations by the periods. Define $v_{i,k}$ to be the **negative** sum of these log terms at the anchor. By (7) of [the gas calculation](WILSON_SYM27_GRADED_GAS.md#2-numbers-for-one-decreasing-parameter-step) and the differentiated bounds in §4, its derivatives and value are bounded by
$$
                         C b_i^p e^{-(r_k+\delta/4)x_i}.              \tag{6}
$$
For these assertions a derivative at any fixed slot can be summed with the rooted absolute bounds. There are at most polynomially many slots per small cluster. The source has finite support of radius $Q_k b_i$ as in §6. All its terms are gauge invariant. Even a free component with old marked labels contributes a smooth density here because of integration at fixed physical links. The signs are those of the logarithm in the Boltzmann weight.

Take
$$
 \begin{split}
         s_{i,k}&=\mathcal K_i g_{i,k}+v_{i,k},\\
         g_{i+1,k}&=s_{i,k}-s_{i,k}(I),\qquad
         d_i^g=\sum_{k=1}^{K_{\rm max}} s_{i,k}(I).                   \tag{7}
 \end{split}
$$
These expectations are with the high regular law in (1) of [the small-source proof](WILSON_SYM27_SMALL_SOURCES.md#1-the-two-spatial-estimates). The sources (6) imply the regular bounds (4) there. The elementary induction to use this conclusion with the input bounds provisionally assumed is given in §6.

To check (7) in the log density, let $l_{x,k}(V)$ be the actual local sum of the pure log terms of grade $k$ at an output cell $x$. Include the constant $-16a_{i,k}$ there and assign the linear singleton terms in (11) of the gas proof by their cell projection. Thus
$$
    l_{x,k}=-v_{i,k,x}-16a_{i,k}
        +\sum_{\pi y=x}\Theta_{y,k}\left(a_{i,k}
                                -\mathbb E_{y,k} g_{i,k,y}^\#\right), \tag{8}
$$
where the means are the respective local estimates. Cutoff and integration together are interpreted by the extension formula. Use $(s_{i,k})_x^\#$ at the outgoing cap $G_k b_{i+1}$. By §4 of the small-source proof,
$$
       |l_{x,k}+(s_{i,k})_x^\#|\le e^{-(D+1)b_i}
                 \quad\text{if } d(x,\Gamma')>L_k b_i                \tag{9}
$$
for a sufficiently large fixed $L_k$. There the quiet hypotheses hold, every cutoff is one, and the clamped source equals its actual local value. Elsewhere the difference is bounded by $C e^{-r_k x_i}$ by (6)–(8), the absolute singleton estimates and $|x_i-x_{i+1}|\le2\kappa$. Keep this difference exactly when the distance condition fails as an additional grade-$k$ interaction. It is read on a patch of fixed radius times $b_i$ and requires at least one marked site in that patch. The remaining error in (9) summed over sites and grades fits the one-step allowance.

The result in the log is therefore $-M_{i+1}d_i^g-\sum_{x,k}g_{i+1,k,x}^\#$ plus localized contacts and the small error. All contacts, both those in (8) of the gas proof and those just constructed, satisfy (9) of that proof. For each choose a numerical absolute majorant $d_q$ using the given bounds and absolute cluster coefficients, independent of fields and families. The single-label factor $\exp(-\sum_q d_q t_q(P))$ decreases the retained weight. The optional factor $\psi_q$ is nonnegative and vanishes without old-label contact at its next use. The sum of its suprema at an anchor and grade fits the allowance in (4) by (7) of the gas proof, (8)–(9) above and packing. In particular for a linear singleton correction its previous bound $C e^{-r_k x_i}$ has room for the polynomial counting costs at fixed $K_{\rm max}$. This finishes the algebraic production of (4) at the new level.

## 6. Geometry, uniform choices and closing the induction

Here are details ensuring that the counting and support hypotheses can be maintained. All enlargements mentioned before this section have a geometric size measured in current lattice cells. Metric rounding costs are bounded constants per projection. Take the threshold large enough that $b_i/b_{i+1}\le 11/10$ and its reciprocal also has this bound.

### 6.1 The fixed widths

The support of the conditional law needed to evaluate a component is its footprint enlarged by $R$ and by the finite data radius $C N$ of (6) of the compact reference. This includes the collars for the ordinary reference cutoffs, the activated tests, the exterior normalizer and truncations. The compulsory reading about an exceptional choice can be made larger, independently, to ensure all the incidences used in §4. More explicitly first fix the range of the regular potential and all its data, the range of terms in (1) and (3) of the insertion proof and the local normalization discrepancy. The conditional integral about a reading set $S$ uses $B_R(S)$ plus the regular potential data radius, including the fixed quiet margins. If the prescribed output center of another component has its own reading radius larger than this **additional** data radius and the fixed coverage collar, its separation from $S$ excludes it even from the conditional data requirements. No enlargement proportional to the diameter of $S$ is involved. A uniform $C_0 b_{i+1}$ therefore suffices for the dependencies of all new retained weights relative to their footprints. Their later single-label multiplier in (9) of the gas proof is a field-independent function of the footprint and marks. It adds no further link dependence.

The width needed around a projected old footprint in §4 to handle this $C_0$, the previous exclusion radius and all decisions is a fixed multiple of $b_i$. Denote a bound for it and the other fixed enlargements in that table by $B_0' b_i$. The widths in this paragraph can be fixed before the finite list of smooth and optional radii is chosen. In particular the marginal comparison uses the **regular** Hessian with $f_i$, whose rates are independent of this list.

### 6.2 Small grades without a circular choice

Determine the geometric bounds for grades $1,\ldots,K_{\rm max}$ in ascending order. All radii in the following instructions are finite constants times the appropriate running parameter. Include the initial connected sets of the corresponding sizes in the bounds.

At grade $k$, every old retained label entering the new component has old grade $<k$ since it pays for at least one input center. A newly retained component has a newly prescribed center, so any smooth or optional label in it has grade $<k$. A free logarithm term contributing to $v_{i,k}$ has only lower-grade smooth and optional labels, since an optional label alone is inadmissible, and the singleton of grade $k$ was separated in (11) of the gas proof. The regraded quadratic term uses only grade $k/2$. A newly charged link or center needs just its fixed radius. Thus all new retained footprints of grade $k$ and all the nonlinear source patches of that grade have bounds determined by earlier grades and the fixed widths. A connected list of total grade $k$ uses at most $k$ original labels including repetitions. A diameter bound is the sum of their diameter bounds plus $kR$, with the fixed enlargement for the integration data added for the source at its anchor. This gives a finite $Q_k$ including all such sources. For a connected list in (3) of the gas calculation the same estimate follows since successive incompatible components have a pair of reading sets within $R$.

Apply the small-source choices for (6) now. Choose $H_1$ there and $G_k$ sufficiently large for the tail, the source and the error in (9). The linear singleton of grade $k$ has an input radius $G_k b_i$ projected into one cell system, and after this choice its enlarged data patch has a fixed bound. Choose $L_k$ large enough for every comparison in (9) including the output cap. Finally choose $H_k$ to cover the optional contact patches of grade $k$. They use the support of a free cluster, including possibly a **single** smooth label of grade $k$, its data, its contact test enlarged by $R$, or the patch of (9) including the test for a nearby output mark. All these sizes are now fixed. They do not enter $Q_k$. The field-independent multipliers for a smaller retained label may involve contacts at higher grades. Their values only decrease its bound, and are determined on its fixed discrete geometry, so they need no increased input reading radius. This completes the finite choice procedure.

The order just specified concerns uniform **bounds**. Actual weights and constants are computed in increasing level order. When an input level is given, all new free clusters and all $s_{i,k}$ are computed using that input, the compact reference and the prescribed actions. Then the numerical contact majorants and the new single-label multipliers are assigned. No actual value requires solving an equation involving its own output.

### 6.3 Unbounded retained grades

Choose $C_\infty$ after these finite choices. Assume the covering and diameter bounds in §2 at input. For an old $P$ of grade $j$, its new reading set after enlargement and projection is covered by the same $j$ balls projected and enlarged, with radius at most
$$
               \tfrac12 C_\infty b_i+C' b_i
$$
and diameter at most $\tfrac12 C_\infty j b_i+C' b_i$. All the other original labels have one-ball coverings and diameter bounds $C' b_i$ after increasing $C'$ for the fixed finite list. For a joined component of grade $k$ the union is thus covered by at most $k$ such balls, and its diameter is at most
$$
                  \tfrac12 C_\infty k b_i+(C'b_i+R)k .
$$
Both bounds imply the next covering and diameter conditions for $C_\infty$ sufficiently large by the ratio $11/10$. This argument permits arbitrarily many previous projections, and applies to periodic maximum distance also across a wrapping footprint. The same union bounds apply to any free component or list, with the indicated grade sum. Thus $|B_R(S)|\le C b_i^4 j$ for one original label of grade $j$ and similarly for the unions. In particular a large object costs linearly in its grade in the tree sum, even though the volume of its enclosing diameter ball could be quartic in that grade.

For the per-site bounds of (1) of the gas proof, a reading containing a specified cell either comes from a bounded list of choices within a ball of radius $C b_i$ or from an old footprint meeting such a ball in the input lattice. In the latter case sum (5) over at most $C b_i^4$ cells, without summing over the whole diameter ball of $P$. For optional labels use their anchor allowance and the fixed $H_k$. For smooth labels use the analogous $G_k$ and the factor 16 for offsets. Newly charged sites and links have the same polynomial multiplicity. This verifies all counting assumptions with powers and constants uniform in the level. For packing of contacts note that one can take a witness in the retained footprint or a marked site inside it. Even labels of very high grade touching a bounded patch in this sense must have separate witnesses.

### 6.4 Cover formulas and the simultaneous bounds

Take $C_*$ in (1) much larger than every bound needed to embed the small patches through grade $K_{\rm max}$ and their fixed enlargements, including the contact ranges. A finite support of diameter $<m_i/10$ lies inside a ball of that radius about any one of its points, on which there is a unique lift after choosing the lift of that point. The convention includes all data collars. An edge joining parts of a small list can therefore be tested on the lift. For earlier small labels within a later one, use the corresponding projected or doubled lift of the local patch and the previously obtained cover formulas. Integer cell projection commutes with deck translations as long as the divisions of the periods are exact. One can choose the constant to give these margins simultaneously at each adjacent pair of levels, since a previously computed small weight is already a function on its current finite data patch. Only earlier grades $<k$ of retained labels occur inside a new grade-$k$ label. A wrapping label above the cutoff cannot enter a later small label or a retained log coefficient of grade at most $K_{\rm max}$.

In assigning the geometric multipliers of §5 use the same cover majorants for all small cluster terms, including terms that happen to vanish at a given background. A small retained set and every small cluster that can touch it embed jointly with their contact neighborhoods by increasing $C_*$ again. Hence the finite sum for the multiplier of a small label on a torus agrees with the one on the cover. In particular no hidden normalization depending on the period is inserted into a small label via these multipliers. Large labels can use the torus sum. This proves by level induction the common formulas required for (6) and (7). It also justifies uniform estimates for the sums at a cover anchor. They can be tested by choosing a torus with all the needed neighborhoods embedded, or by the same positive tree bounds on finite subsets. No limiting infinite product of activities is used.

To close the analytic induction assume the stated bounds through level $i$. Equations (5) for the next retained weights and the majorants for the new nonlinear sources use only these hypotheses. In (7) the new $s_{i,k}$ then give the next small-source bounds by applying §§2–3 of the small-source calculation through the current prefix. The constants of (6) do not depend on the length of the prefix. The induction in that proof starts at zero, with the geometric bound on the rescaled norm and a uniform prefix estimate. Thus its threshold is one fixed number for this entire finite list. With the new small-source bounds in hand the optional interaction estimates follow from (8)–(9) and the packing bound. One can take this final lower threshold after all radii, tuple-count constants, number of grades and norm parameters have been chosen. This is a simultaneous induction on level. There is no requirement that a polynomial factor be small uniformly before its degree has been chosen.

## 7. Combining the comparisons

For fixed output and fixed discrete choices the comparison of positive integrals in §4 is multiplicative. At fixed retained family the calculation of the free logarithm is absolutely convergent, and dropping its high grades gives another two-sided multiplicative comparison. Equations (8)–(9) incur a further such error uniformly in this family. All remaining changes of weights are identities including (9) of the gas argument. Therefore summing over the retained family preserves the comparison. If an output is inadmissible, the common indicator is zero. If a retained family has a zero factor, the construction preserves that zero. This proves that the pushforward of $\mathcal W_i$ is between
$$
  \exp(\pm C M_{i+1}e^{-D b_i})
     \mathcal N_{b_i}\exp[-M_{i+1}(c_i+d_i^{\rm rem}+d_i^g)]
                                             \mathcal W_{i+1}.
$$
The positive transition preserves the comparison from the earlier levels. Include the initial approximation of §3 and sum the log errors. The adjacent $b_i$ differ by a bounded constant, so this proves (2).

If $D\sigma>\log16$ then $b_i\ge b_j+\sigma(j-i)-O(1)$ for $i\le j$ implies
$$
                     \mathfrak E_j\le C_D M_j e^{-D b_j}.             \tag{10}
$$
The factor $M_j$ is now the **remaining** volume. Thus the construction aims to reach a fixed large terminal parameter with uniform precision on terminal tori of bounded size satisfying (1), even for bare volumes of order $\exp((12\pi^2/11)B+O(\log B))$. The unquantified constants and analytic dependencies in this proof are significant. This is a proposed reduction of a weak-coupling integral. In particular a small transfer-pressure ratio, a gap on long scales and a continuum construction do not follow from (10).
