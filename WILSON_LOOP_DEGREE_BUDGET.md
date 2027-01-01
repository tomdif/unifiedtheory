# Counting supports after spatial gauge averaging

27 December 2026 · Proof for review · [Point evaluation](WILSON_SPARSE_POLYNOMIAL_COST.md) · [Scalar plaquette improvement](WILSON_PLAQUETTE_PREDICTION_COST.md)

## 1. The cost in link degree

Suppose the three spatial periods are at least four. Use $k\ge1$ slots $B$ of a spatial slice on the four-dimensional Wilson lattice. Let $p$ in these slots alone be invariant under site gauges and of total polynomial degree at most $d$ in real link entries. Then with $a=\lfloor d/4\rfloor$ one may replace $|\mathcal S|$ in [the support estimate (1)](WILSON_SPARSE_POLYNOMIAL_COST.md#1-support-bound) by
$$
                 C^d\sum_{j=0}^{\min(k,a)}\binom{k}{j}.                \tag{1}
$$
In particular uniformly over exteriors,
$$
 \sup_{z}|p(z)|^2\le [C(1+b)]^{2d}
       \left(\sum_{j=0}^{\min(k,a)}\binom{k}{j}\right)
                              \int|p(y)|^2\rho(y)\,dy .                \tag{2}
$$
An arbitrary constant can be subtracted from the polynomial. Thus the [one-tick prediction estimate](WILSON_SPARSE_POLYNOMIAL_COST.md#3-one-tick-in-the-original-norm) holds with the reciprocal of this multiplier and the full cut variance. If some periods are three, the statements hold with $\lfloor d/3\rfloor$ instead. No algebraic description of generators of the invariant ring is required.

## 2. Removing forest components

Average any representative polynomial over independent Haar gauges at all sites. The resulting function on link fields is unchanged, and the average of each monomial is still a polynomial of at most the same degree supported on the original set of links. Regard its distinct links as an unoriented subgraph. The gauge averages of different connected components factor since there is no shared vertex. On a tree the gauges act transitively on all link assignments, by starting at a root and choosing gauges outward. Thus the averaged component is constant on the product of groups and can be replaced by that constant. This deals also with repeated use of a link and reversed traversals.

Each component kept in the representative therefore contains a simple cycle of length at least four, by the period restriction and the unit edges of the cubic lattice. There are at most $a$ components. The total number of links is at most $d$. It is enough to cover every subset of every graph of this type. Individual monomials appearing after the averaging need not themselves be invariant.

Fix a total order of $B$. For $j$ components choose the first edge of each as its root, giving at most $\binom{k}{j}$ choices sorted by this order. For components of sizes $n_1,\ldots,n_j\ge1$ with sum at most $d$, the number of lists is $\binom{d}{j}$. For each root the number of connected edge sets of size $n$ containing it is at most $6^{2n}$. Indeed doubling each edge gives a closed traversal of length $2n$ starting at a prescribed endpoint of the root. Its direction sequence determines the set. Taking all subsets adds at most $2^d$. This proves (1), including the empty set. The argument requires gauge invariance as a function of the indicated links alone, so arbitrary open endpoints contracted with exterior-dependent coefficients do not automatically enjoy this gain.

## 3. Scale

For $b=O(\log D)$ and $d\ge4$ fixed, (2) bounds the reciprocal prediction cost by $O_d((1+\log D)^{2d} k^{\lfloor d/4\rfloor})$, with constants also depending on the growth bound on $b$. This is $o(D)$ whenever $k\le D^{1/\lfloor d/4\rfloor-\eta}$ for fixed $\eta>0$. Then the centered unit readings in this class cannot lie entirely below any fixed physical ceiling at sufficiently large $D$, by the spectral estimate following the support bound. The conclusion does not give suppression of their whole low-energy projection. For polynomials in elementary spatial plaquettes the [direct scalar estimate](WILSON_PLAQUETTE_PREDICTION_COST.md) dispenses with the factor growing with $b$.
