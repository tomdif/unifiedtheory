# Exponential conditional separation for a sampled isotropic Wilson stack

27 December 2026 · Proof for review · [Short separation](WILSON_SHORT_CONDITIONAL.md) · [Long separation](WILSON_UNRESTRICTED_EXCHANGE.md) · [Score consequence](WILSON_AVERAGED_SCORES.md)

## 1. Statement

Start with the ordinary four-dimensional $SU(2)$ Wilson probability at coefficient $b$ and sample $J\ge1$ successive scale-two arrays of [the normalized 79-path rule](WILSON_PINNED_ENERGY.md#1-model-and-conclusion). All choices above the original field are exactly sampled. Use any rectangular four-torus with fine periods divisible by $N=2^J$. Take the two specified $\alpha$'s, or fix either one throughout. No other continuum history, tuning assumptions, large-volume inequalities, or assumptions on the realized output are used.

In the simultaneous tree section, take **any deterministic list** $F$ of free links below the final level and define
$$
   D=(V,U_F),\qquad \nu_D=\mathcal L(U_{F^c}\mid D).
$$
Here $V$ is the final field. Locations are assigned by floor to the final lattice. For a set $A$ of final cells write $D_A$ for data based there, and $A^{+s}$ for its periodic maximum-distance enlargement. The notation $(\nu_D)_A$ refers to the remaining links based in $A$.

**Theorem.** There are absolute $C,k$ and $P=C N^k$ such that for $b\ge P$ the following estimates hold for every list, every pair of disjoint sets $A,B$, and all periods. The polynomial may cover all the constants in the three bounds.

1. For any coupling of two copies $D,D'$ of the true data marginal,
$$
 \mathbb E\!\left[\mathbf1_{\{D_{A^{+s}}=D'_{A^{+s}}\}}
                 \|(\nu_D)_A-(\nu_{D'})_A\|_{\rm TV}\right]
                      \le P |A|e^{-s/P}.                             \tag{1}
$$
2. The mean loss from reading only nearby data satisfies
$$
 \mathbb E\left\|(\nu_D)_A-
        \mathcal L(U_{F^c\cap A}\mid D_{A^{+s}})\right\|_{\rm TV}
                       \le P |A|e^{-s/P}.                            \tag{2}
$$
3. Arbitrary separated restrictions have
$$
 \boxed{\displaystyle
 \mathbb E\|(\nu_D)_{A,B}-(\nu_D)_A\otimes(\nu_D)_B\|_{\rm TV}
                     \le P \min(|A|,|B|)e^{-d(A,B)/P}.}              \tag{3}
$$
All TV distances use the event convention. The bound includes functions chosen after observing the data. The factors and the decay length for a single step are independent of the size of $b$ above an existential threshold.

## 2. Proof and scope

Equation (1) follows from the [exchange estimate (3)](WILSON_UNRESTRICTED_EXCHANGE.md#4-conditional-laws-with-different-data) for $s\ge100l$, and the [Gaussian comparison (1)](WILSON_SHORT_CONDITIONAL.md#1-comparing-nearby-observations) for $s\le100l$, with the same $l$ a polynomial times $\log b$ rounded up. The logarithm does not occur in the final decay length. The proof uses the [uniform face moment bound](WILSON_FACE_LAPLACE_ORDER.md), [primitive marks](WILSON_UNRESTRICTED_MARKS.md) and a [positive local reference matrix at every output](WILSON_PATCHED_PRECISION.md). None of these bounds treats the whole configuration as a small field.

To obtain (2) take independent completions of the same recorded neighborhood in (1) and average one completion out by convexity. To obtain (3), augment $F$ by all the other variables based in $B$, with their sampled values. Use two independent copies of those values given $D$, retaining exactly the same data on $F$ and the entire final field. Apply (1) to the augmented list with $s=d(A,B)-1$ and average the second copy out. This gives the claimed TV by disintegrating over the values on $B$. Interchange $A,B$ and enlarge $P$. These operations use the estimate uniformly in **which links** were revealed. A uniform statement for every possible **value** of the revealed links would be stronger.

With $F$ empty the same estimates hold for the full integrated fields before gauge fixing. Given the section and output, independent vertex rotations restore the original fields, with an absolute increase of the read radius. For separated sets the rotation lists are disjoint. For closer sets use the trivial bound. This also works for a retained list in the section if the needed retained coordinates are included among the read data. We do not claim (1) for an arbitrary list pinned in the original gauge.

Thus a function of the fine field on $A$ can be simulated in mean TV using nearby coarse data. For two separated sets this can be done with private independent noises up to the errors (2)–(3). Their **joint coarse data** still follow the true, generally dependent, marginal. Taking the conditional covariance decomposition of a fine correlation leaves a covariance of those coarse conditional means.

## 3. A finite-radius reconstruction

The same estimates yield an explicit radius versus total error for simultaneous posterior sampling. Fix an integer $s\ge 4$. On each circle of length at least $s$ use intervals of lengths between $s$ and $2s$, absorbing a final remainder. On a shorter circle take one interval. Color the periodic interval adjacency graph with at most three colors, using one for a single interval. The products have at most $3^4$ colors and two distinct cells of the same color are separated by at least $s$ in at least one coordinate. Here a cell means a product of entire intervals, each containing many final lattice sites.

In fixed color order sample all the unrevealed variables of each product cell. At a color use independent draws in its cells, each drawn by the conditional law given the data and earlier colors only in its distance-$\lfloor s/2\rfloor$ neighborhood. The additional revealed list at each stage is deterministic. For a requested region $A$ the resulting simulated variables read $D$ and private independent uniforms only within distance $C s$ of $A$. Indeed every requested cell reads within $3s$ of any one of its sites, and the sequence has bounded depth.

For accuracy keep the whole $D$ and the finitely many product cells in the dependency set of $A$, in color order. Compare true and simulated kernels there by telescoping with the true prefix. In the true chain rule within a color, earlier cells of that color are at distance at least $s$. They can be included in the deterministic list without changing the nearby data. Missing earlier cells outside the dependency set are irrelevant to this bound since the nearby earlier cells are all present. Equation (2) bounds the expected error for each such factor by $P$ times its cardinality times $e^{-\lfloor s/2\rfloor/P}$. Summing over at most $|A^{+Cs}|$ sites gives
$$
   \big\|\mathcal L(D,U_{F^c\cap A})-\mathcal L(D,\widehat U_{F^c\cap A})
                        \big\|_{\rm TV}\le P' |A|e^{-s/P'} .         \tag{4}
$$
The polynomial growth of the enlargement is absorbed by an increased polynomial $P'$. A common sampler works for all requests $A$. Conditional distributions can be implemented with independent uniform variables by successive sampling in fixed Borel coordinates. This is a locality statement about exact conditional kernels. It does not assert an algorithm for evaluating their probabilities in polynomial time.

This construction is related to [the circuit for sampled histories](WILSON_LOCAL_POSTERIOR_CIRCUIT.md). Its present scope is the directly specified isotropic stack with $b\ge C 2^{kJ}$. It avoids assumptions on an upstream history, while covering much shorter depths than those needed for the continuum gap.

