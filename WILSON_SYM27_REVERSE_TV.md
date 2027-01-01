# Local sampling of the fine Wilson links from a blocked history

24 December 2026 AST · Conditional proof for review · [Exact reverse law](WILSON_SYM27_EXACT_FLOW.md) · [Removing the records](WILSON_SYM27_FINITE_READOUT.md)

## 1. A bound uniform in the depth

Use the extended representation and its analytic assumptions, including the compact and decorated comparisons below. At level $i$ write $\widehat V$ for the physical links, retained labels, marks and complete records. Use the convention of [the local error calculation, §1](WILSON_SYM27_LOCAL_ERRORS.md#1-which-variables-to-keep) putting a readable copy of the record at every cell of its footprint, with a single underlying variable. An observation of a set of cells includes the links based there. Subsequent removal of records from the statement needs an additional argument.

Assume $b_i$ in a fixed compact large-parameter interval and use the authorized minimum periods for all steps through $i$. For two sets of fine slots, let $A,B$ be the sets of their base cells projected to level $i$ and write $U_A,U_B$ for the indicated fine data. Distance and $A^{+r}$ use ordinary periodic maximum distance in level-$i$ units. If $d(A,B)>6r$ and $r\ge C_0$, there are Markov kernels $K_A,K_B$ reading just $\widehat V$ on $A^{+r},B^{+r}$ respectively such that
$$
 {\bf E}\left\|{\cal L}(U_A,U_B\mid\widehat V)-
        K_A(\widehat V_{A^{+r}})\otimes K_B(\widehat V_{B^{+r}})\right\|_{\rm TV}
       \le C(|A|+|B|)e^{-c r}.                                    \tag{1}
$$
Total variation is the supremum over events. In particular the fine sets may contain every link of the fine cells over $A$ and $B$. The constants are independent of the number of fine links per coarse cell. The assertion applies to a single set by leaving the other empty.

## 2. One reverse step

Take the step $j\to j-1$ with extended output fixed at $j$ and put $b=b_{j-1}$. We use three facts proved or assumed in the linked analytic construction.

1. The law of the hidden free entries and vectors is [the decorated law](WILSON_SYM27_DECORATED_GAS.md#1-a-finite-system) with tilt $\Delta$ as in [the extended flow (4)–(5)](WILSON_SYM27_EXACT_FLOW.md#3-induction). Use $X$ for the allowed cells. A free reading set $S_C$ must be contained in $X$, otherwise the entry is absent. Permanent pins keep their data. Remaining free vectors off $X$ are zero. The tilt retains only terms supported in $X$. At the full torus this is the actual conditional law. For fixed $X$ the computation reads only the extended output on $X^{+Cb}$. The compact potential before tilting has finite range $C b$ and activated terms use fixed local stencils. A change of an allowed set does not recompute the component kernels.
2. For the compact tilted law with a change of pins, data or a switch of terms at one cell $v$, [the compact estimate (6)](WILSON_SYM27_TILTED_MIXING.md#2-a-block-comparison-in-weighted-hamming-distance) bounds the change of expectation of a bounded test $f$ by
$$
              C b^p\sup_z e^{-a d_*(z,v)}\operatorname{osc}_z f
$$
plus the direct change of the test. The capped metric $d_*$ is bounded below by a fixed multiple of ordinary periodic distance. This comparison includes releasing or freezing a vector, and works under arbitrary other pins. For simultaneous changes over a list, telescope in the bounded local extensions used in [the local error comparison](WILSON_SYM27_LOCAL_ERRORS.md#34-extension-and-common-bounds).
3. For the free entries after integrating the tilted compact variables, enlarging $X$ by one site $y$ gives [decorated estimate (7)](WILSON_SYM27_DECORATED_GAS.md#3-summing-the-response-of-all-the-components) for any bounded test $g$ of the family with records,
$$
       |\pi_{X+y}g-\pi_X g|
         \le C\max_C\frac{\operatorname{osc}_C g}
           {|S_C|\max_{v\in S_C}\exp(a' d_*(v,y))} .               \tag{2}
$$
Here $a'>0$ can be decreased and the oscillation compares feasible states at that catalog entry. In particular no inverse of an activity, which could be zero, is used.

Let a test of size at most one read the hidden cells on $H$ with all their vector and record data. Integrate the compact variables first to get $g$ on the larger catalog. Changing an occupied entry $C$ to absent, or changing its record, changes the pins and data on $S_C$. This costs at most
$$
         C b^p\sum_{v\in S_C} e^{-a d_*(v,H)}
$$
in $g$ by item 2 including the direct test change. The change can first remove and then add at the same entry. If a site lies in $H$ the direct bound two suffices there. With $a'\le a$ the triangle inequality in (2) bounds the change from the entry law by $C b^p e^{-a'd_*(y,H)}$. On the smaller catalog the compact expectation itself changes by at most this bound up to a constant, since the extra cell releases vectors or turns on terms containing that cell. Thus the full hidden expectation has the same one-site sensitivity.

Summing this estimate over all deletions outside $H^{+q}$ bounds the marginal total variation error by
$$
                         C b^p |H| e^{-c q}.                     \tag{3}
$$
Indeed the bound holds for every event on $H$ and the number of sites in a distance shell per base is polynomial. Any intermediate deletion order is allowed. To reconstruct input links and earlier retained records with bases projecting into a set $A'$, use $H=(A')^{+Cb}$ to include the local center and cell tree. The physical large-displacement links and the nested retained records are read at their projected cells by the construction. Restoring the tree gauges uses Haar choices local to the cell. The maps are used only where data are consistent, and can be assigned arbitrary default values on the other local inputs.

### Separating two restricted computations

Take $X=H_1^{+q}\cup H_2^{+q}$ with the two parts more than $2q+C b$ apart. No free reading set contained in $X$ meets both parts, since each is connected with steps $\le C b$ by the footprint construction, including the free components. There is no exclusion between the two parts. The normalized conditional compact law is a product given the entries since its untilted potential has finite range and the exterior vectors are fixed. Permanent records are fixed data even when the same record is read on both sides. The only possible coupling is through terms of $\Delta_X$ meeting both sides. The weighted bound (5) of the extended flow bounds their total absolute value by $C |X| e^{-c q}$. Deleting these terms in a normalized probability costs at most $C' |X|e^{-c q}$ in total variation, by the likelihood ratio bound at errors below one and the trivial bound otherwise. We are left with the two separate restricted computations. Combining with (3) and absorbing powers of $q$ into a smaller exponent gives
$$
                 C b^{p'}(|A'_1|+|A'_2|) e^{-c' q}                \tag{4}
$$
as a one-step joint error. Each separate computation uses only the extended output in $(A'_j)^{+q+C'b}$ for a fixed larger $C'$.

## 3. Composing without paying for the fine volume

Number the steps downwards by $v=0,\ldots,i-1$ with output at $j=i-v$. Then $b_{j-1}\le C(1+v)$ with a constant for the fixed terminal parameter interval. Use
$$
                q_v=\lceil\delta r(1+v)^2\rceil
$$
for a sufficiently small fixed $\delta>0$. Build the sets of required cells from the finest level upwards. At each step project the required input cells and include the final collar $q_v+C' b_{j-1}+C'$ from §2 on that output. The sum of these radii in level-$i$ units, including rounding, is at most
$$
     \sum_{v\ge0}2^{-v}\big(q_v+C' b_{i-v-1}+C''\big)\le r/2
$$
using the linear bound for the finite list, extended linearly beyond it, then taking $r$ sufficiently large. Every required set at depth $v$ projects into $A^{+r/2}$ or $B^{+r/2}$. The separation of the projected sets at level $j$ is at least $2^v(5r-2)$ up to a rounding unit. This leaves room for the separation required in (4) by the same choice of $\delta$ and $r$. The cell counts before each step are bounded by $C 16^{v+1}(1+r)^4(|A|+|B|)$.

Now run the restricted kernels separately from the top down. The joint sampling error is at most the sum of (4) over these steps. One justification is to maximally couple the required cells to those of the true reverse sample until the first disagreement. On agreement, the restricted kernels use only the matching values and the comparison may always be made at the **actual** extended output. Thus it is harmless to define the restricted kernels arbitrarily on data with no global completion. All spaces are finite unions of standard Borel coordinates with finite measures. The sum is bounded by
$$
       C(|A|+|B|)(1+r)^4
         \sum_{v\ge0}16^v(1+v)^{p'}e^{-c'\delta r(1+v)^2}
                       \le C'(|A|+|B|)e^{-c''r}.
$$
This proves (1). In this proof the fine-cell count grows at most geometrically while the errors are summable with room at every fixed large separation. The result is conditional on the analytic comparisons in §2.

