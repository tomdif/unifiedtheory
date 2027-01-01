# Comparing separated insertions by their local marginals

23 December 2026 · Proof for review · [Weighted covariance](WILSON_SYM27_RESPONSE.md#22-mixing-estimate) · [The volume problem](WILSON_SYM27_RUNNING_ERROR.md#6-a-bound-that-survives-arbitrary-initial-volumes)

## 1. The comparison needed for rare events

An additive mixing estimate for probabilities can be useless when both probabilities are very small. For the compact fluctuation measures considered here one can control a **density ratio** uniformly, even for indicator insertions with no lower bound on their probability. It suffices to do this on the coordinates read by the insertions. This avoids a choice of a lattice origin for a tiling or sampling order.

Let $L$ be a finite set of vector coordinates indexed by cells in a lattice of polynomial growth, with bounded multiplicity and bounded vector dimensions. Distances of different coordinates at the same cell may be zero. This includes finite boxes, subsets and tori with their graph or maximum distance. Write $n=|L|$, $b\ge1$, and take balls $B_h$ with center 0 and radii at most $r\sqrt b$. Use the probability measure
$$
      \mu(dY)=Z^{-1}e^{-\Psi(Y)}\prod_{h\in L}\chi_h(Y_h)\,dY_h,
      \qquad Y\in\prod_{h\in L} B_h.                                  \tag{1}
$$
Each single-vector factor is log concave and strictly positive on the open ball, zero outside the closed ball. We can also use the uniform density on each ball. Take $\Psi$ twice continuously differentiable on the closure, with
$$
    \Psi''\succeq h_0 I,\qquad
    \sup_j\sum_l e^{a\,d(j,l)}
               \sup_Y\|\partial_j\partial_l\Psi(Y)\|\le H.             \tag{2}
$$
A fixed open neighborhood of the closure is sufficient for our applications. Only the mixed, off-site entries need the upper bound in the proof. Constants below depend on these bounds and the growth constants. They are independent of the particular fixed coordinate values in any conditioning. All expectations on smaller sets with other coordinates fixed mean the conditional law from (1), so single-site factors at fixed coordinates cancel, even at boundary points by continuity of the remaining formula.

**Proposition.** Given disjoint supports $I_1,\ldots,I_k$ separated in pairs by distance at least $R>0$, write $U=\bigcup I_j$. Let $D_j\supset I_j$ have distance at least $R$ from $I_j$ to $L\setminus D_j$. Let $\mu_j$ be (1) on $D_j$ with everything else frozen at zero. There is no need for the $D_j$ to be disjoint. Then for any nonnegative measurable $A_j$ on $I_j$,
$$
 e^{-E}\prod_j\mu_j(A_j)\ \le\ \mu\!\left(\prod_j A_j\right)
              \ \le\ e^{E}\prod_j\mu_j(A_j),
 \qquad E\le C b |U| e^{-\nu R}.                                     \tag{3}
$$
Here $\nu>0$ can be fixed using just (2) and the growth constants. The comparison also holds for the joint marginal density relative to the product of the local marginal densities. It holds for an arbitrary nonnegative function of all of $U$ with the expectation in that product on the two sides. Infinite expectations can be handled by truncation, with zero factors interpreted by the product integral. It is possible to choose $R=C_D b$ for any prescribed $D>0$, to give an error at most $|U|e^{-Db}$. The required radius depends on the mixing constants. No increase in the actual price of a rare event is asserted.

## 2. Conditionings and the mixed derivative of a log marginal

For a subset $Q$ of free coordinates fixed inside the balls, write $J=L\setminus Q$. On the conditional law of $Y_J$ we have
$$
 |\operatorname{Cov}(F,G)|\le C
       \|w^{-1}\nabla_J F\|_{L^2}\|w\nabla_J G\|_{L^2}                 \tag{4}
$$
for $|\log w_j-\log w_l|\le\lambda d(j,l)$ with small enough $\lambda>0$. This is the weighted gradient estimate, of the type discussed in [Menz, §3](https://arxiv.org/abs/1402.5160). To see the uniformity, first take smooth convex single-site barriers and a slightly smaller closed product of balls. In the integration by parts for the Neumann equation $(-\Delta+\nabla H_{\rm tot}\cdot\nabla)u=G-\langle G\rangle$ test the differentiated equation by $w_j^2\nabla_j u$ and sum. The Hessian-of-$u$ squares are nonnegative. On a face of a ball factor $j$ the other derivatives commute with its normal and the $j$ term contributes $w_j^2$ times the nonnegative second fundamental form on the tangent gradient. In the Hessian of the potential the block diagonal barriers commute with the weights. Conjugating the remaining Hessian and taking the symmetric part costs at most
$$
             \sup_j\sum_{l\ne j}(\cosh(\lambda d(j,l))-1)
                                      \sup\|\Psi''_{jl}\|\le h_0/2
$$
for a fixed small $\lambda$, by (2). This gives
$\|w\nabla u\|_2\le (2/h_0)\|w\nabla G\|_2$,
which implies (4) on pairing with $\nabla F$.

One justification of the integration on a product with corners is to start with finite sums of products of Neumann eigenfunctions of the ordinary Laplacians on the individual balls. The face identities hold on these sums, with edges of surface measure zero. They form a graph core for the product Neumann Laplacian by the tensor eigenbasis and truncation. With smooth bounded drift on the smaller closed balls the graph norms are equivalent, since $\|\nabla u\|_2^2\le\|u\|_2\|\Delta u\|_2$ in unweighted measure and the densities on this fixed compact set are bounded above and below. The weak solution has Laplacian in $L^2$ with the Neumann condition by the same form equation. For the core approximation one may integrate the right side $\int w^2\nabla u\cdot\nabla (L u)$ back onto the weighted block Laplacians of $u$. Each such Laplacian is graph bounded by the tensor eigenbasis, so the identity after discarding the nonnegative terms passes to the limit and gives the pairing with $\nabla G$. Finally approximate the convex barriers on smaller balls by smoothing, then exhaust their interiors. The bounded tests and derivatives used here pass by dominated convergence, with no uniform boundary drift bound required. All lower Hessian bounds were on principal submatrices, including for conditional laws.

For a subset $S$ of retained coordinates the marginal has density proportional to $e^{-H_S}\prod_{i\in S}\chi_i$. Differentiating only the regular part of the density gives, for $i,j\in S$ distinct,
$$
 \partial_i\partial_j H_S
   =\langle\partial_i\partial_j\Psi\rangle
       -\operatorname{Cov}(\partial_i\Psi,\partial_j\Psi),            \tag{5}
$$
where the complement is integrated with $S$ fixed. For directional components of the two gradients apply (4) with $w_l=e^{\lambda d(l,j)}$ to the covariance. The second norm is bounded by (2), and the first by $C e^{-\lambda d(i,j)}$ by the triangle inequality. Reduce $\lambda$ below $a$ if needed. Thus
$$
            \|\partial_i\partial_j H_S\|\le C e^{-\lambda d(i,j)}.    \tag{6}
$$
The same estimate applies after fixing any further disjoint coordinates before taking the marginal. No bound on the gradients of the single-site barriers is used.

## 3. From an oscillation to a density ratio

Take disjoint sets $I,F$ at distance at least $R$ and use (6) on $S=I\cup F$. For two values $z,z'$ on $F$, the oscillation as a function of $y$ on $I$ of
$H_S(y,z)-H_S(y,z')$ is bounded by
$$
  C b\sum_{i\in I,\,j\in F}e^{-\lambda d(i,j)}
                    \le C' b |I| e^{-\nu R},\qquad 0<\nu<\lambda.    \tag{7}
$$
Integrate (6) over the two straight segments in the product, using diameter $2r\sqrt b$ in each coordinate. For two normalized conditional densities on $I$ the log ratio has the same oscillation since the factors on $I$ cancel. It takes values on both sides of zero unless it vanishes almost everywhere, by normalization. It follows that the absolute log ratio is bounded by (7). Mixing one density over arbitrary values of $F$ preserves this two-sided estimate against the other. In particular it holds between the law with $F$ fixed and the law with $F$ integrated out. These arguments apply at every point of positive single-site densities.

Factor the joint density on $U$ by the chain rule in any order of the $I_j$. First ignore the preceding sets in each conditioning using (7). Then freeze $L\setminus D_j$ with the same estimate. Summing the two errors proves (3). The resulting local factors are independent of the order in which the comparison was proved.

## 4. A local version and its application to a positive sum

Suppose for one support the frozen conditional potential is changed from $P$ to $\widetilde P$ on $D_j$. If the two functions, up to arbitrary additive constants, differ in oscillation by at most $\epsilon_j$, the normalized density changes by a log ratio bounded by $\epsilon_j$. In particular a uniform gradient difference at most $q$ per vector costs at most $2r\sqrt b\, |D_j| q$. For $D_j$ the $R$-neighborhood of $I_j$ one has $|D_j|\le C(1+R)^d |I_j|$ in dimension $d$. Thus $q\le C b^p e^{-cR}$ suffices to retain any prescribed exponential accuracy by taking a larger coefficient of $b$ in $R$. This gives a direct comparison with local regular completions when the action derivatives obey such a bound. A different completion can be used for each insertion. All completions must agree on the single-coordinate factors in their free variables.

For a sum over discrete or integrated choices, assume that each summand is nonnegative, is an expectation of a product as in (3), and has its own support decomposition. The error in its logarithm is at most $n e^{-Db}$, including the last replacement if made with sufficient precision. The same two-sided bound therefore holds on the **whole sum**, with that exponent independent of the number of choices. A zero weight stays zero. For example one can link local insertions when their reading sets are within distance $R$ of one another and use each entire connected component as one $A_j$. Overlap of reading sets within a component is unrestricted. This operation gives a gas of components with an exclusion at distance $R$, provided the original choices and any further constraints also factor over those components. It allows local factors which are very large, or insertions excluding a set of configurations exactly. For signed insertions one would only get an error involving the sum of absolute weights.

Two limitations matter. First, (3) says nothing about the size of a connected insertion. Its integrated cost has to follow from an energy and entropy estimate. Second, after the free components are summed, their logarithm generally interacts with the components that remain. One must control those interactions before iterating. This proposition alone does not replace the extensive error in the Wilson comparison.
