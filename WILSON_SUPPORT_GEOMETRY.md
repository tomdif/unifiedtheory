# Counting occupied cells under four-dimensional reblocking

26 December 2026 · Proof for review · [Route A MH1Y §2.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1Y_QUANTUM_GROUP_PEIERLS_AND_REBLOCKING.md) · [Route D MH4M §3](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4M_CONTINUOUS_T4_HYPERCONTRACTIVE_BFBF_AND_MULTISTEP_TUBE.md)

## 1. The actual gain for connected sets

Partition $\mathbb Z^4$ into the cells of $\pi x=\lfloor x/L\rfloor$, $L\ge2$. Let $S$ be a finite nonempty nearest-neighbor connected set, $n=|S|$, $m=|\pi S|$. Say that a support is in a corner if its coarse sites are all among the $16$ cells incident to a single coarse vertex. On the cover this means its maximum-coordinate diameter is at most one. When working on a periodic grid use the incidence definition.

**Theorem.** Write $b(\pi S)$ for the minimum number of vertices of a connected coarse vertex set whose incident cells cover $\pi S$. Then
$$
 \boxed{\displaystyle
    n\ \ge\ m+(L-1)(b(\pi S)-1),\qquad
    b(\pi S)-1\ \ge\ \max(0,\lceil(m-16)/8\rceil).}                   \tag{1}
$$
In particular, outside a corner,
$$
                       \frac{n}{m}\ \ge\ 1+\frac{L-1}{24}.           \tag{2}
$$
This last constant is sharp for every $L$. On large supports the asymptotic factor is at least $1+(L-1)/8$.

For a sharp example, start with $\{L-1,L\}^4$. Attach the $L-1$ sites $(u,L,L,L)$ for $L<u<2L$, and then $\{2L\}\times\{L-1,L\}^3$. This is a connected set with
$$
                  n=24+(L-1),\qquad m=24,\qquad
              \pi S=\{0,1,2\}\times\{0,1\}^3.
$$
Thus at $L=2$ there can be just 25 fine sites for 24 touched cells including nonadjacent ones. The two ends of a long bridge must span its length. That fact does not give the factor $L$ on **all occupied cells** in Class 3 of MH1Y. Attaching more stages along the same axis adds eight cells at a cost $8+L-1$ each, attaining the asymptotic factor too.

### Proof of (1)

Take any spanning tree on $S$. At least $m-1$ of its edges cross cell boundaries. Let $I$ be the number of internal tree edges. Assign each fine site to a corner of its cell by the following threshold rule. In a coordinate with value $x_i=L y_i+r_i$, $0\le r_i<L$, set
$$
           c_i(x)=y_i+\mathbf1_{\{r_i\ge t_i\}},
                \qquad t_i\ \text{uniform on }\{1,\ldots,L-1\}.
$$
Use the same choices for all sites. A crossing edge has identical corner labels at its ends. An internal edge changes corner with probability exactly $1/(L-1)$, and if it does so the new corners are adjacent. The image is connected, and its incident cells include the old support. Thus at least $b(\pi S)-1$ tree edges change corner for **each** choice of thresholds. Taking expectations proves $I\ge (L-1)(b(\pi S)-1)$.

Order any connected list of covering vertices by a rooted spanning tree. The first vertex covers at most 16 cells. Each subsequent vertex shares eight incident cells with its parent and adds at most eight more, giving $m\le16+8(b-1)$. On a torus the possibly identified incident cells only lower the bounds on new cells. For $b\ge2$ we get $m\le24(b-1)$. This proves (1)–(2).

At $L=2$, the threshold is deterministic and the corner labels are exactly the dual blocks of MH4M up to translation. The inequality there with the number of **distinct occupied** dual blocks is correct. The strict-loss interpretation for all $n\ge2$ does not follow. Any connected subset of $\{1,2\}^4$ has $n=m$, including the full 16-site set. This distinction holds even for two sites. Cardinality of an arbitrary larger cover cannot replace the number of occupied dual blocks in the tree argument.

## 2. Exact uncontracted configurations

On the cover fix a connected coarse support $B$ in a corner. Let $d$ be the number of coordinates taking both values in $B$. There are precisely
$$
                             L^{4-d}                                  \tag{3}
$$
connected fine sets with $\pi S=B$ and $n=m$. The statement holds without the small-period identifications on tori with all coarse periods at least four, using the lifts of such a corner.

Indeed every tree edge then crosses, and there is just one site per cell. On an edge changing coordinate $i$ the two sites must have $i$ coordinates immediately to the two sides of the same cell wall. Along edges in other directions this coordinate is unchanged. Following the tree proves that this determines all sites' coordinates for each of the $d$ active axes. Every unused coordinate is one common freely chosen offset in $\{0,\ldots,L-1\}$. Conversely these choices give a connected lift of every connected support in that corner. For a singleton this gives $L^4$ choices, and for a neighboring pair it gives $L^3$.

Consequently bounds on individual fine activities $|w(S)|\le e^{-\kappa b n}$ and $b'\le b$ alone do **not** imply a bound $e^{-\kappa b'm}$ after summing all preimages. On the positive test family taking equality on the lifts (3) and zero otherwise, such a conclusion requires
$$
                   \kappa(b-b')m\ge(4-d)\log L.                       \tag{4}
$$
For example take $L=2$, $m=2$, $d=1$, $\kappa=0.021621$ and even $b-b'=0.3$. Then the available exponent is below $0.013$, while the required one exceeds $2$. This example concerns the scalar induction. It is not an assertion that the Wilson activities saturate the upper bound. The boundary and single-ancestor cases isolated under Q-2 are substantive.

## 3. Paying for all connected bridges

There is a direct same-rate estimate for the noncorner part. Put $\lambda=\kappa b$, $a=1+(L-1)/24$. For fixed noncorner $B$ and $\lambda>\log64$,
$$
   \sum_{\substack{S\ \mathrm{connected}\\\pi S=B}} |w(S)|
        \le L^4\,\frac{\exp[-(\lambda-\log64)a m]}
                             {1-64e^{-\lambda}} .                    \tag{5}
$$
Fix a particular cell in $B$ and one of its at most $L^4$ starting sites. A depth-first traversal of a spanning tree takes $2(n-1)$ directed nearest-neighbor steps and determines the visited set, so $64^{n-1}$ is an upper bound at fixed root. Use (2) and sum a geometric series. For example it suffices for (5) to be at most $e^{-\lambda m}$ that
$$
 \lambda\ge\log128,\qquad
 (a-1)\lambda \ge a\log64+4\log L+\log2 .
$$
This suffices uniformly for all supports, even without using $m\ge3$. An additional exponential factor per fine site can be paid by increasing this threshold. On a fixed corner support, lifts with $n>m$ also have $n/m\ge1+1/16$, so the same argument covers them separately. No strict geometric gain is available for (3).

Equation (5) concerns a **single connected** fine set. A product of many distinct components may project to one connected support. It would be incorrect to apply (5) to the union as though it were connected in the fine grid. Handling that case needs further structure in the measure or a rule for clearing individual marks. Also the numerical energy ratio in MH1U (1U.4) must retain the factor of the tested Wilson action. A bound of the form $\Phi\ge c S_W(V)$ gives only $c\delta^2/2$ from one face of chord $\delta$, before any centering or cost of other terms. It cannot be entered as a price $c$ for an arbitrarily small threshold violation. The numerical entropy table in MH1Y is a scalar comparison for its specified per-defect prices. Establishing such prices for the actual marks is a separate step.


## 4. Checks

A common threshold $t$ in all axes suffices. Each internal edge changes label precisely once as $t$ ranges over $1,\ldots,L-1$. The [Lean arithmetic](UnifiedTheory/Audit/WilsonSupportGeometry.lean) formalizes this finite summation given the edge thresholds and the two tree count hypotheses, the ratio deductions and the sharp counts. It does not formalize the geometry. The [finite check](scripts/wilson_support_geometry.py) took all 65,535 nonempty supports in the four-cube. Of these, 37,293 were connected. Enumerating possible roots and following every allowable wall crossing at $L=2$ gave (3) on every connected support. The [record](data/wilson_support_geometry.json) also includes eight side lengths, 32 sharp examples and 256 finite walk ranges.
