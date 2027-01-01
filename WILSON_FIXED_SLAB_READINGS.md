# A fixed-depth obstruction after averaging the seam links

24 December 2026 AST · Proof for review · [Fixed-slab argument](WILSON_FIXED_SLAB_TRIALS.md) · [Weak-seam logarithm](WILSON_SEAM_WINDINGS.md#31-a-common-disk) · [Poisson test](WILSON_SEAM_POISSON.md#4-eliminate-the-seam-fluctuations-before-testing)

## 1. Result

Use the notation of [the fixed-slab proof](WILSON_FIXED_SLAB_TRIALS.md). Let $\widehat Y$ be the conditional mean of $Y$ given everything except the temporal links crossing the two seams. Center it to $\widehat X$. For any fixed $w$ and $0<b_-\le b\le b_+<\infty$, on sufficiently large boxes and for
$$
                     0<g\le\min(b,1/40000),
$$
the following holds for some $c>0$ independent of $b,g,L$,
$$
               \inf_{f\in\mathscr S_w}\|H f-\widehat X\|^2
                             \ge c\, b^2g^6 V.                      \tag{1}
$$
This holds for both choices below.

* Use the original law and its single-link heat bath.
* Remove the seam temporal links, use the exact marginal law and update each remaining link conditionally in that law. In this version $\mathscr S_w$ omits the removed links. Keep the other temporal links.

The proof of the second case is in §4. For all fixed $b>0$, integrating the right side of (1) over $s=g/b$ in the displayed interval gives a positive constant times $V$. Thus even a trial for the conditional mean has an extensive error in the variational test if its depth is fixed throughout this interval. This concerns the **norm of a residual**. A direct covariance between the seams can be far smaller. In particular it does not preclude using a direct covariance estimate on the small-strength interval.

## 2. A local analytic expansion with a volume-independent error

For a single seam and any finite subgraph $G$ of the spatial graph let
$$
   Z_G(z)=\int \exp\left(z\sum_{e=(v,w)} u_v^\top O_e u_w\right)\prod_v d\sigma(u_v).
$$
Here each $u_v\in S^3$ is a temporal link. The orthogonal maps are the left and inverse right actions of the spatial links on the two boundary slices. Each spatial link of either slice occurs in exactly one edge interaction. Fix a vertex $v$ and write $D_v(z)=\log Z_G(z)-\log Z_{G-v}(z)$ with logarithms continued from zero. We claim
$$
              |D_v(z)|\le3/10\qquad (|z|\le1/13).                     \tag{2}
$$

Expand the exponentials with multiplicities on edges. A surviving monomial has even degree at every vertex by the antipodal symmetry of each integrated spin. Use the occupied component containing $v$. If absent we get $Z_{G-v}$, and otherwise we get its weight times $Z_{G-U}$ where $U$ is its vertex set. This expansion is absolutely convergent on each finite graph. For a connected component with $n$ traversals, $|U|\le n$ and its multigraph has an Euler circuit starting at $v$. Hence the number of multiplicity choices is at most $6^n$. Each weight has modulus at most $|z|^n$ including the factorial denominators. Since the graph is bipartite, $n$ is even.

Inductively suppose all vertex deletion ratios of smaller graphs are within $1/4$ of 1. Thus $|Z_{G-U}/Z_{G-v}|\le(4/3)^{|U|-1}$. At $n=2$ there is only the double edge with weight $z^2/8$ for each choice of a neighbor, since the mean squared dot product is $1/4$. The ratio error from that degree is at most $|z|^2$. At $n\ge4$ sum the Euler bounds. It follows that
$$
    |Z_G/Z_{G-v}-1|\le 13^{-2}+(8/13)^4/(1-(8/13)^2)<1/4 .
$$
This proves nonvanishing and the induction starting at the empty graph. Use $-\log(3/4)<3/10$ for (2).

The Taylor coefficients of $D_v$ are bounded by $(3/10)13^n$ at order $n$. They involve only connected supports incident to $v$ with at most $n$ edges. Indeed in the formal logarithm terms on disjoint vertex sets vanish by factorization, and deletion cancels terms avoiding $v$. Coefficients are polynomials of degree at most $n$ in each individual spatial link. Odd coefficients vanish also by changing the signs on one color.

All tree supports give field-independent terms by changing spin frames starting at a root. For $4L\ge8$ the first field-dependent contributions have order four, with a square as support. For a square $p$ the coefficient in $\log Z_G$ is
$$
        4^{-4}\operatorname{Tr} O_{\partial p}
       =\frac1{64}\,\chi(U_p^-)\chi(U_p^+),\qquad \chi=\operatorname{Tr}/2.
$$
Indeed only the product of the four distinct linear terms contributes to that monomial, since proper nonempty subsets have a leaf. Integrating the spins gives the first trace, and the real trace of left multiplication by $A$ and right multiplication by $B^{-1}$ on quaternions equals $4\chi(A)\chi(B)$. Write $\Phi_p=\chi(U_p^-)\chi(U_p^+)$. The field-dependent terms of degree three in $\partial_g D_v$ are therefore $(g^3/16)\sum_{p\ni v}\Phi_p$. The tail beginning at order six before differentiation is at most
$$
 \frac3{10}\,13^6 g^5\sum_{n\ge6}n(13g)^{n-6}
 \le\frac{21}{10}\,13^6g^5 < g^3/128 .                              \tag{3}
$$
The last two comparisons use $0<g\le1/40000$.

## 3. An actual variance lower bound

The reading $\widehat Y$ is $b$ times the sum of the two logarithmic derivatives. For any spatial link $i$ on a boundary slice choose an endpoint $v$. In the logarithm of $Z_{G-v}$ this link is absent. Thus the conditional residual at this link is obtained by applying $Q_i$ just to $b\,\partial_g D_v$. After removing constants, dividing by $b g^3$ gives a bounded equicontinuous family in $i$. In fact (2) gives uniformly summable tails after this division, and the partial sums have bounded degree and coefficients on the sphere at each fixed order. Subtracting any conditional expectation in $i$ just subtracts a constant in that coordinate. All other links have zero residual. This proves the upper and regularity conditions of [the source test](WILSON_FIXED_SLAB_TRIALS.md#2-a-source-condition) with $A=bg^3$ in both laws.

For the lower bound work in the original law, even if ultimately using the marginal. Choose on one seam $V/64$ squares of a fixed orientation starting on the sublattice of spatial step four. Each block consists of the eight spatial links of that square in the two boundary slices. Condition on the complement of all these blocks, including **all** temporal links. The blocks are then independent because no plaquette touches links of two blocks. Their individual conditional densities relative to Haar are at least $\exp(-96 b_+)$.

For a block $p$ take the conditional expectation of $\widehat Y$ over all other blocks, obtaining a function of this block. Its Haar component along $\Phi_p$ has norm at least $b g^3/128$. To see this, choose any vertex $v$ of $p$ and use $\partial_g D_v$ again. The deleted term misses links of $p$, and the other squares at order four each miss a link too. This remains true after averaging the other independent blocks. The projection of the leading term has norm $b g^3/64$, since $\|\Phi_p\|_{2,\rm Haar}=1/4$. The remainder costs at most $b g^3/128$ by (3) and the triangle inequality. The projection is orthogonal to constants. Hence the block variance is at least $e^{-96 b_+}(bg^3/128)^2$ by comparison. The centered conditional expectations on distinct blocks are orthogonal components of the original function in conditional $L^2$. Summing their variances and removing the conditioning proves
$$
         \|\widehat X\|^2\ge \frac{V}{64}\, e^{-96 b_+}
                                      \left(\frac{b g^3}{128}\right)^2.        \tag{4}
$$
This is an estimate under the actual Gibbs law. The marginal gives exactly the same variance. Equations (3)–(4) and the fixed-slab proof establish (1) with the original generator.

## 4. Removing the temporal seam links from the generator

The new log density adds $\log Z_G(g)$ at each seam to the terms on retained plaquettes. Denote by $C$ the spatial links on the four boundary slices. Nonlocal conditional interactions occur only within $C$ and only for sites belonging to the same seam. The density of any fixed number of retained links given all the rest is uniformly comparable to Haar, since changing one spatial boundary link costs at most $2g$ in the logarithm of the spin integral. Its first derivatives in that coordinate are bounded by $g$, by differentiating inside the positive integral. Analogous statements hold for every fixed set of nearby links with constants depending on its size.

For distinct links $i,k$ let $\rho_{ik}$ bound their conditional maximal correlation given the other links. We can take $\rho_{ik}=1$ on local neighboring pairs and zero on conditionally independent pairs. For the other pairs in $C$ there are summable bounds with
$$
             \lim_{R\to\infty}\sup_i\sum_{k:\,d(i,k)>R}\rho_{ik}=0        \tag{5}
$$
uniformly in the torus, using spatial edge distance for links on the same seam. Indeed take $v$ at the edge for $i$ and measure distance between the closest endpoints of the two edges. The part of $D_v(g)$ below that distance cannot use $k$. After omitting terms independent of $i$ or of $k$, the remaining two-variable log interaction thus has sup norm at most
$$
                \delta_r=(3/10)(13g)^r/(1-13g),\qquad r=d(i,k).
$$
Absorb the omitted terms into a product law. The density relative to that law lies in $[e^{-2\delta_r},e^{2\delta_r}]$, so the ratio relative to the product of its own marginals lies in $[e^{-6\delta_r},e^{6\delta_r}]$. Testing centered unit vectors gives $\rho_{ik}\le e^{6\delta_r}-1$. Polynomial shell counts prove (5).

Here are the modifications to the fixed-slab argument, with its notation. Use (6) there unchanged, with $X=\widehat X$. For a pair with bound $\rho_{ik}$ and common projection $A_{ik}$, the [two-projection formulas](WILSON_STAR_RETURN_GAP.md#3-a-weighted-estimate-on-the-invariant-functions) give
$$
 \langle u_i,u_k\rangle\ge\|A_{ik}f\|^2-\rho_{ik}\|u_i\|\|u_k\|,
 \qquad \|Q_k u_i\|^2\le\|A_{ik}f\|^2+\rho_{ik}^2\|u_i\|^2 .
$$
The same first inequality with upper sign on the product is an upper bound. Expand $\|Hf\|^2$, use the uniform row sums and $\mathcal D(f)\le1$. This gives $\sum_{i\ne k}\|A_{ik}f\|^2=O(1)$, $\sum_{i,k}\|Q_k u_i\|^2=O(1)$ and $\|\sum_{i\in I}u_i\|=O(1)$ for all subsets $I$, as required in (7) there.

Every outward link $j$ used for (8)–(10) there lies **off** $C$, even in the last step. Its neighbors are still local. In (4) there, $v\cdot x$ for the inward link may now be supplemented by a log density from the marginal that depends on $x$ but is independent of the outward $y$. After subtraction of a constant these extra functions are uniformly bounded and equicontinuous. Their closure is compact in the uniform norm. The injectivity and subsequence proofs of (5) there work with this extra strictly positive factor in the input. Thus (11) there still holds.

In the high-degree argument apply (13)–(14) there to every pair within a fixed range $R$ as well as all local neighbors. Their conditional pair densities have the needed uniform continuity and upper and lower bounds by the first paragraph above. For the remaining pairs use their total negative contribution bounded by the row tail in (5) here, with the two-square inequality and $\mathcal D(f)\le1$. First take the volume limit, then send $R$ to infinity. This proves control of the spatial layers as before. The marginal remains gauge invariant. At each vertex the retained incident links have a uniformly bounded conditional density ratio, so the Haar argument for the inward temporal link still applies whenever this link is present. There is no final temporal seam link to control. This proves the second version of (1).

