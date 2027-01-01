# A positive exchange graph of fixed range

27 December 2026 · Proof for review · [Energy moments](WILSON_STACK_ENERGY_MOMENTS.md) · [Raw resampling](WILSON_RAW_BRIDGE_COSTS.md) · [Averaged variance](WILSON_WEIGHTED_POSTERIOR_GAP.md)

## 1. Flags and weights

Use $M$ and the degree $m=\lceil M^4\rceil$ from [the stack energy moment proof](WILSON_STACK_ENERGY_MOMENTS.md). We may take $M_0$ a sufficiently large absolute constant and $M$ a polynomial dominating all fixed polynomial estimates there. Take $b\ge M^{1000}$. Use exactly [the factored density (6)](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density), with this new degree. The residual $E$ now has row bound $M^{-300}$. Flag a cell for a failed eligibility or exceptional test there, for a fixed $|X_e|>M^{30}$ on it, or for a free $|Z_i|>M^{30}$ there.

The grouped factor at a cell on a ball without flags satisfies
$$
                            |\log g_a|\le M^{-100}.                  \tag{1}
$$
Indeed, make $M$ dominate the absolute row bound for $T$ and all fixed incidence counts. The needed raw log magnitudes are at most $C M^{31}$. The total Taylor remainders per cell are bounded by $C M^{100}/\sqrt b$, the Haar and normalizer errors by a smaller bound of that type. All relevant principal indicators are one. The residual quadratic costs at most $C M\cdot M^{60} M^{-300}$. These bounds prove (1). The linear one-coordinate factors need no bound and cause no connections.

A flag in any set $H$ of cells implies a value $S_x>M^{60}$ at some site in a fixed enlargement of $H$, where $S_x$ is [the scaled energy list (2)](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables). Indeed the two threshold flags give this directly, while a failed output test implies a final face with $b|1-V_f|^2\ge b\eta^2$ and $1/\eta\le M$. Thus these flags have an exponential bound on **sets** of separate occurrences by (3) there. It is not necessary to infer them from a bounded neighborhood of the original links.

## 2. Exchange on tiles

Enlarge the uniform integer read radius $l$ to cover the fixed flag-test neighborhoods too, keeping $l\le M^5$. Partition the final lattice into tiles with interval lengths between $l$ and $2l$ in each coordinate, using the entire circle if shorter. In the two independent draws at the same recorded data, use the exact graph expansion of [the two-copy proof §2](WILSON_UNRESTRICTED_EXCHANGE.md#2-a-graph-that-permits-exchanges) with $u=M^{-100}$. Force a connection for a factor ball touching a flag in either copy, and otherwise connect it with conditional probability at most $4M^{-100}$ by the positive two-term expansion.

Now take **tiles** as vertices. Each connected ball joins every tile it meets. Include tiles with no such balls as singleton vertices. The possible tile graph has bounded degree $D_*$ independent of $l,M,b,N$ and the periods, since an edge has endpoints only a bounded number of tiles apart. As before, exchanging all $Z$ coordinates of any component preserves the augmented law, also conditional on the event that a *specified* tile set is a component. This last invariance uses that the flag union is unchanged by whole-tile swaps. Exact products of linear weights are exchanged, with no truncation or change of their means.

## 3. Component probability

Choose an absolute $A_0>100(1+\log(2+D_*))$. Increase the absolute lower threshold $M_0$ depending on $A_0$. For any deterministic tile set $C$ with $k\ge2$ tiles,
$$
      \Pr(C\text{ is a component})\le e^{-A_0 k}.                    \tag{2}
$$
The probability includes the sampled data. To prove it, each tile of $C$ must meet a connected ball. Its center lies in the $l$-enlargement, and either there is an additional open indicator there or one of the two copies has a flag in the $2l$-enlargement. For the flag alternative use $S_x$ in the $3l$-enlargement. These neighborhoods have at most $C_0 l^4\le M^{22}$ sites each. By a greedy choice there is a sublist of at least $k/D_1$ tiles with the enlarged neighborhoods pairwise disjoint for an absolute $D_1$. Indeed each neighborhood meets only a bounded number of the others, also on short circles.

Label each of the selected tiles by one of the three possible causes. For the first cause the cost is at most $4M^{-78}$ per tile by conditional independence of additional indicators and the union bound. For $s$ tiles of a single copy's second or third cause, the total $S_x$ over the union of the corresponding disjoint neighborhoods exceeds $s M^{60}$. The cost is at most $\exp(s M^{22}-s M^{59})$ by the simultaneous energy inequality. Average the indicators first, then use Cauchy–Schwarz between the two copies, each with its correct unconditioned marginal. Sum over the three labels per tile. The resulting cost per selected tile can be made smaller than $e^{-A_0 D_1}$ by the indicated choice of $M_0$. This proves (2).

The number of possible connected tile sets of size $k$ containing any specified tile is at most $(2+D_*)^{2k}$, by recording a walk around a spanning tree in the graph of possible edges. In particular a connection over a large multiple of $l$ is exponentially unlikely in that multiple. This is another way of obtaining the length bound in [the sampled stack theorem](WILSON_AVERAGED_STACK.md) without splitting the distances, using a possibly larger polynomial.

## 4. An inequality retaining component events

Write $U$ for the first conditional copy and $U^C$ for its value after exchanging a component $C$ with the other. Use original free **group** variables on the tree section here. Denote the component event by $E_C$. For a real bounded function $f$ at given data,
$$
   \operatorname{Var}_{\nu_D}f
       \le \frac12\sum_C
            \mathbb E[\mathbf1_{E_C}(f(U)-f(U^C))^2\mid D].            \tag{3}
$$
Indeed apply independent fair swaps on the graph components. The joint distribution, including the graph, is unchanged. The complementary set of swaps produces the second copy. For the function on these independent bits the mean squared difference from its complement is at most four times its variance, hence at most the sum of its mean squared differences on flipping one bit, by product variance. Divide by two and average, using invariance again. The graph can be conditioned on because the attached component swaps preserve every graph piece. This also handles singular supports of the log indicators without conditioning on any particular continuous array.

Let $A_C$ be the cells within distance $l$ of the tiles of $C$ and $B_C$ the remaining free group links based there. Then $U^C=U$ off $B_C$, by the forward map $T$. Introduce a further sample $W$ equal to $U$ off $B_C$ and drawn there from the exact conditional law given $D$ and $U_{B_C^c}$, independently of the rest given these quantities. This prescription is made for every *fixed* candidate $C$, even if $E_C$ fails. By subtracting $f(W)$ in the difference in (3), using the squared triangle inequality and invariance of $E_C$ under the full component exchange, one obtains
$$
   \operatorname{Var}_{\nu_D}f
       \le 2\sum_C
            \mathbb E[\mathbf1_{E_C}(f(U)-f(W))^2\mid D].              \tag{4}
$$
The right term involving $U^C$ equals the term involving $U$ because the conditional kernel producing $W$ sees only their common exterior. The point of $W$ is that the subsequent paths can be taken on the **raw compact links**, with product Haar as the reference volume. It is essential to retain the indicators throughout the change of density.

