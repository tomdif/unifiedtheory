# How much can long Wilson path products reveal about the other cuts?

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Graph estimate](WILSON_GRAPH_EXCLUSION.md) · [Checks](scripts/wilson_grid_erasure.py) · [Record](data/wilson_grid_erasure.json)

In ordinary four-dimensional $SU(2)$ Wilson theory we can partition **every fine spatial link on a cut** into straight paths so that the complete list of ordered products contains vanishing information per physical volume about all the other spatial cuts together. The result holds even at a separation of just one lattice tick. It also applies to spacetime path products, including temporal links, on a four-torus.

The observations keep a single group element per path. They omit the internal factors of those products. The distinction matters for local plaquettes and for the [full-cut information test](WILSON_REFLECTED_INCREMENT.md).

## 1. A conditional estimate for several graphs

Use the plaquette factor $\exp(b\operatorname{Tr}(U_p)/2)$, $b>0$, probability Haar, and either stationary infinite time with periodic spatial directions or periodic spacetime. All finite directions have at least three sites. All links here are in the original gauge integral, including the temporal connectors. The following bounds need no continuum or pressure assumptions.

Take a finite collection of simple graphs with maximum degree $\Delta$ and no triangles. Each edge is represented by a path of fine links. Impose the following conditions.

* No fine link is used twice. Distinct coarse vertices, meaning the vertices at path endpoints, occupy distinct fine sites within and across graphs. Paths may pass through the interiors or endpoints of other graphs.
* Within each graph choose $m$ private links per path. No two private links of that graph lie in a common plaquette. There is no such restriction between distinct graphs.
* An exterior record $Y$ uses no private links and is unchanged by gauge rotations at the coarse vertices. In particular it may contain every spatial cut outside the times of a family of spatial graphs.

Let $Z$ be the list of raw products on all the paths, oriented once per edge. Write $K$ for the total number of products, $\nu$ for product Haar on these $K$ entries, and $p_Y$ for their conditional density given $Y$. Define
$$
  \beta=e^{-m/(4b+1)},\qquad
  H=128(\Delta+1),\qquad \delta=\frac{1+\beta}{(1-\beta)^3}-1,\qquad
  A=K(H\delta)^8 .
$$
For $H\delta\le 1/4$ the following hold almost surely,
$$
 \boxed{\displaystyle
       \int p_Y^4\,d\nu\le e^{2A},\qquad
       \int p_Y^{-1}\,d\nu\le e^{16A}.}                           \tag{1}
$$

**One graph with earlier observations fixed.** Order the graphs arbitrarily. For graph $i$, with $K_i$ edges, condition on $\mathcal H_i=(Y,Z_1,\ldots,Z_{i-1})$. This is coarser than retaining all links except the private links of graph $i$, a record denoted by $\mathcal R_i$. At the finer conditioning those private links are independent, each with a quaternion exponential tilt of length at most $6b$ from its six faces. On the stationary cylinder this follows by conditioning inside a finite slab containing the chosen links in its interior, leaving the boundary weights fixed. Thus the conditional density of the $K_i$ products is a product of the densities in [the graph proof, §2](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products). Their centered parts have sup norms at most $\delta$.

Under $\mathcal H_i$ the true law of the products of graph $i$ is invariant under all independent frame rotations at its coarse vertices. Indeed a fine gauge transformation there preserves the Wilson law and $Y$. It cancels inside every earlier path that visits such a vertex, and no earlier path ends there. This argument would be invalid if we fixed the incident temporal connectors in $Y$ on a spatial cut.

Consequently the conditional density $r_i$ given $\mathcal H_i$ is the conditional average, over $\mathcal R_i$ given $\mathcal H_i$, of the **frame-averaged** densities $q$ for graph $i$. To check this equality integrate any bounded test against the raw law given $\mathcal H_i$, rotate its arguments by independent Haar frames, and then condition on $\mathcal R_i$. The finer conditioning itself need not preserve gauge symmetry.

For each such $q$ use [the fourth moment and bounded differences proof, §3](WILSON_GRAPH_EXCLUSION.md#3-a-uniform-graph-estimate) with no fixed frames, $z_0=1$ and $g=4$. Every surviving component contains a cycle of at least four edges. Put $A_i=K_i(H\delta)^8$. The proof gives
$$
 \int q^4\le e^{2A_i},\qquad
 \int e^{s(\log q-\int\log q)}\le e^{8s^2 A_i}
$$
in the product Haar measure for this graph. Using $s=1$ and $\int q=1$ gives $\int\log q\ge-8A_i$. At $s=-1$ this yields $\int q^{-1}\le e^{16A_i}$. Conditional Jensen for the two convex functions $x^4$ and $1/x$ gives both estimates for $r_i$.

**Combining graphs.** Each $r_i$ is strictly positive almost everywhere by the positive one-link densities. The chain rule gives $p_Y=\prod_i r_i$ with each factor depending on its history. Successively integrate the last factor, then the penultimate one, and so on, for each of the two powers in (1). The conditional estimates are uniform in the histories up to null sets, which are also Haar null by positivity. This proves (1) because $\sum A_i=A$. Dependencies between nearby graphs are allowed throughout.

## 2. Information, prediction and the energy band

Relative entropy is in nats. Jensen under $p_Y\,d\nu$ gives $D(p_Y\|\nu)\le\frac13\log\int p_Y^4\,d\nu$. The entropy chain rule now gives
$$
       I(Z;Y)+D(\mathcal L(Z)\|\nu)\le 2A/3.                      \tag{2}
$$
Here $\mathcal L(Z)$ denotes the marginal distribution. If $Y$ includes two other cuts $X_s,X_t$, this also bounds $I(Z;X_s\mid X_t)$ by the chain rule. It bounds the discrepancy of the marginal from independent Haar even when the exterior is empty.

For any square-integrable $F(Z)$ centered in its actual marginal,
$$
 \begin{aligned}
   |\mathbb E[F\mid Y]-\nu F|^2
   &\le \mathbb E[|F|^2\mid Y]\int(1-p_Y)^2/p_Y\,d\nu\\
   &\le (e^{16A}-1)\mathbb E[|F|^2\mid Y].
 \end{aligned}
$$
The first line is Cauchy–Schwarz. Integrability against Haar follows from the inverse moment. Removing the fixed constant by minimizing the mean squared error gives
$$
   \boxed{\displaystyle
    \|\mathbb E[F\mid Y]\|_2^2\le
                   \epsilon_A \|F\|_2^2,\qquad
                   \epsilon_A=\min(1,e^{16A}-1).}                  \tag{3}
$$
In particular this holds for unbounded or rare-event tests, irrespective of how they combine the different graphs. If a bounded centered reading $F(Z)$ on a spacetime region is paired with its reflection supported on disjoint vertices outside that region, take the reflected reading for $Y$. Its absolute reflected covariance is at most $\sqrt{\epsilon_A}\,\mathbb E|F|^2$, by (3), reflection symmetry and Cauchy–Schwarz.

For a single spatial cut on the stationary cylinder choose $Y$ to include the previous spatial cut. On gauge-invariant functions the one-step conditional expectation is the physical Perron operator $P$. Denote its spectral projection on eigenvalues in $[e^{-s},1]$ by $\Pi_s$. For physical $F$ as above,
$$
                  \|\Pi_s F\|^2\le e^{2s}\|PF\|^2
                               \le e^{2s}\epsilon_A\|F\|^2 .       \tag{4}
$$
Conversely for **every** centered physical state $f=\Pi_s f$,
$$
                   \|\mathbb E[f\mid Z]\|^2
                               \le e^{2s}\epsilon_A\|f\|^2 .      \tag{5}
$$
Indeed the projection onto functions of $Z$ preserves gauge invariance, since this subspace is invariant under the fine gauge group and the actual cut law is invariant. Pair $f$ with that projection of $f$ and apply (4) and Cauchy–Schwarz. This identifies how much of a putative slow state can be recovered from the entire compressed cut.

## 3. A partition of all links, including incommensurate periods

Use $D=3$ for one spatial cut, or $D=4$ for the whole periodic lattice. Let the integer periods $n_j$ be at least $d^2$, $d\ge6$. Label the sites along each coordinate circle with $d$ colors so that successive occurrences of each color have cyclic distance in $[d-1,d+1]$.

For a circle of length $n=Md+r$, $0\le r<d$, the first $r$ colors occur $M+1$ times each and the other $d-r$ colors occur $M$ times each. To order them, merge two lists of equally spaced points on the unit circle, of sizes $r(M+1)$ and $(d-r)M$ respectively, omitting an empty list and breaking ties in favor of the first list. Cycle through each list's colors in order. Between successive occurrences of any first-list color, counting the initial entry and excluding the final one, there are $r$ first-list entries and either the floor or the ceiling of $(d-r)M/(M+1)$ second-list entries. For the other list the corresponding numbers are $d-r$ and the floor or ceiling of $r(M+1)/M$. The tie convention simply selects which end of an interval is included. Since $M\ge d$ the claimed distances follow.

Use one graph for each color vector in
$$
   \{(u_1,\ldots,u_{D-1},u_1+\cdots+u_{D-1}):
                                      u_j\in\mathbb Z/d\mathbb Z\}.
$$
Its vertices are all sites with that vector of coordinate colors. Connect consecutive vertices on coordinate lines by the forward path of fine links. The graphs have disjoint coarse vertices. Deleting any one coordinate of a color vector gives a bijection onto the set of transverse color tuples. Thus **each coordinate line belongs to exactly one graph**, and its paths partition all its links. Each graph is a product of cycles of lengths at least $M_j=\lfloor n_j/d\rfloor\ge6$, with degree $2D$ and girth four.

In a given graph, mark $m=d-3$ links on each path avoiding its first and last links. Collinear distinct links cannot share a unit face. Parallel lines in this graph are separated by at least $d-1$, and a perpendicular cofacial pair would have to meet at a coarse vertex, which only occurs for end links. This proves the private-link condition. The number of paths satisfies
$$
       \frac{D\prod_j n_j}{d+1}\ \le K\le\
                        \frac{D\prod_j n_j}{d-1}.                 \tag{6}
$$
For $T$ spatial cuts use the spatial construction at each time. The number of products and $A$ scale by $T$, with no independence assumption between times. On the infinite-time cylinder a four-dimensional construction is also possible on finite subgraphs, using the tick modulo $d$ as the time color and discarding paths straddling the boundary.

## 4. Physical limits and the residual information

Write $a$ for the physical tick length. For a single spatial cut of side $n$ ticks, (2) and (6) give
$$
     \frac{I(Z;Y)}{(na)^3}
       \le \frac{C}{a^3(d-1)}\exp\!\left(-\frac{8(d-3)}{4b+1}\right) . \tag{7}
$$
Here and below $C$ is an absolute constant, using $\delta\le C\beta$ once $H\delta\le1/4$. There is no upper restriction on spatial volume. If $\log(1/a)/b\to\gamma>0$ and $d/b^2\to c>3\gamma/2$, (7) vanishes exponentially. For fixed physical side, the squared norm fractions in (4) and (5) are at most
$$
       \exp[-(2c-3\gamma-o(1))b]
$$
for any fixed physical energy cutoff $E_*$, taking $s=aE_*$. These norm estimates use bounded physical volume. The information **density** bound is uniform also on arbitrarily large volumes.

On a fixed physical spacetime box the counts for $T=O(1/a)$ spatial cuts, or for the full four-dimensional periodic construction including temporal paths, give $A=O(a^{-4}\beta^8/d)$. Thus $c>2\gamma$ suffices to make (1)–(3) converge to the independent Haar bounds even for the combined record. In particular the total variation distance from product Haar tends to zero by (2) and Pinsker. For either dimension one may also use the threshold choice
$$
           d=3+\left\lceil\frac{4b+1}{8}D\log(1/a)\right\rceil ,
$$
which makes $A=O(1/d)$ on fixed physical boxes. All these paths have vanishing length in physical units. At $\gamma=3\pi^2/11$ the limiting threshold coefficients of $b^2$ are $9\pi^2/22$ for a spatial cut and $6\pi^2/11$ for the spacetime box.

**What remains in the three-cut test.** On one spatial cut write $X_0$ for the fine links. Keep $Z$ as above and let $R$ contain all but one fine link per path. Then $(Z,R)$ determines $X_0$ by group multiplication and inversion. At distinct nonzero ticks $s,t$, the chain rule gives
$$
 0\le I(X_0;X_s\mid X_t)-I(R;X_s\mid X_t,Z)
       = I(Z;X_s\mid X_t)\le 2A/3 .                              \tag{8}
$$
The same estimate holds on the periodic time ring whenever the cuts are distinct. Thus the [information increment](WILSON_REFLECTED_INCREMENT.md) per physical volume is unchanged in the stated limit if one replaces its first argument by $R$ and includes $Z$ in the conditioning. Simply deleting $R$ would lose the entire possible limiting signal. For example two adjacent factors $U,V$ on a path can change to $Ug,g^{-1}V$ leaving every recorded product unchanged while changing a fine plaquette through $U$. Such a plaquette is an allowed physical reading. Strict positivity of the Wilson density leaves those internal degrees of freedom present at finite regulator.

The estimate proves absence of a limiting reflected signal for uniformly bounded centered readings of these products with separated supports in a bounded physical box. It gives no bound of the required exponential order on the residual term of (8), or on states normalized by their own vanishing reflected norms. It therefore leaves the mass gap open.

The [finite checks](scripts/wilson_grid_erasure.py) verify cyclic spacings and the color projections, enumerate the links and private faces of a $37^3$ cut, and check the conditional multiplication and inverse-moment steps on dependent binary examples with exact fractions. The analytic conclusions use the Wilson density proof above.
