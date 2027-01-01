# What can be predicted from a product record using every fine Wilson link?

22 December 2026 · [Earlier partition](WILSON_GRID_ERASURE.md) · [Conditional graph laws](WILSON_GRAPH_EXCLUSION.md) · [Variance contraction](WILSON_WINDOW_INFORMATION.md#2-a-contraction-from-an-exterior-conditioned-density-bound) · [Finite checks](scripts/wilson_window_lifts.py) · [Record](data/wilson_window_lifts.json)

## 1. Result on the original cut

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson law with plaquette factor $\exp(b\operatorname{Tr}U_p/2)$, $0\le b\le2.5$, and all sectors. On a spatial cut of side $81920$ there is a partition of **all positive spatial links** into $25\,769\,803\,776\,000$ straight paths of lengths 50 through 78. Let $Z$ record the product on every path, and let $Y$ be all other spatial cuts together. Use the time ring of length $40960$, or the stationary cylinder. Uniformly in that coupling range,
$$
 \boxed{\begin{aligned}
 \chi^2(\mathcal L(Z\mid Y)\Vert\nu)&<3.5\cdot10^{-14}\quad\text{almost surely},\\
 I(Z;Y)&<3.5\cdot10^{-14},\\
 \operatorname{Var}(\mathbb E[F(Z)\mid Y])&\le
          7\cdot10^{-14}\operatorname{Var} F(Z).
 \end{aligned}}                                                          \tag{1}
$$
Here $\nu$ is independent probability Haar on the recorded products. The result covers any square-integrable real or complex $F$, including a rare event depending on every product. The same prediction fraction holds with input and output reversed. In a separate four-dimensional partition on the $81920^3\times40960$ torus, the joint law of **all spacetime** products has $\chi^2$ distance below $7.76\cdot10^{-8}$ from independent Haar.

The predictions in (1) follow from the density bound by [the binary comparison](WILSON_WINDOW_INFORMATION.md#2-a-contraction-from-an-exterior-conditioned-density-bound). The entropy uses $\log(1+x)\le x$. For a centered real cut reading $F$ the positive measure on [signed energy differences](WILSON_SLAB_PERIODS.md) satisfies
$$
      \nu_F((-\infty,\theta])\le
             7\cdot10^{-14}e^{2\theta}\operatorname{Var}F.                  \tag{2}
$$
Indeed the cuts at 0 and 2 are conditionally independent given all other spatial cuts by the product of one-step transfer kernels. Conditional Jensen and (1) bound each conditional mean in squared norm. Cauchy–Schwarz bounds their covariance, which is the Laplace transform at two. On the stationary cylinder the same argument bounds $\|PF\|^2$ for the one-tick Perron transition $P$, with the usual positive energy projection in (2).

Sections 4–5 reduce the path length required by this method along refinement from order $b^2$ to order $b^2/\log b$. The distinction between **all products** and **all links individually** is essential. A rotation on an internal junction of two successive factors $U,V$ can replace them by $Uh,h^{-1}V$ with every recorded product unchanged, while changing a fine plaquette. The joint law has strictly positive density at finite regulator. Neither (1) nor (2) controls the missing fine signals.

## 2. A partition of the lattice without short cycles

Use $D=3$ on a cut and $D=4$ for the spacetime statement. Subdivide each coordinate circle into cells of width 64. A fine site in cell $v$ has each coordinate
$$
    64v_i+c(u_i)+2a_i,\qquad c(u)=16\lfloor u/2\rfloor+(u\bmod2),
    \qquad 0\le u_i,a_i<8 .
$$
These are unique labels. Use one graph per vector $u$ with $\sum u_i=0\bmod8$. Its vertices in cell $v$ have labels satisfying
$$
         \sum a_i=\Phi(v)\pmod8,\qquad
         \Phi(v)=\sum_{i<j}c_{ij}v_i v_j .
$$
Take $c_{12}=2$, also $c_{34}=2$ when present, and all other coefficients one, with indices starting at one. Cell counts are multiples of eight so $\Phi$ is well defined. Each graph has degree $2D$.

For an edge in positive direction $i$ move from $v$ to $v+e_i$ leaving all other coordinate labels fixed. Only $a_i$ changes, by $\Phi(v+e_i)-\Phi(v)$ modulo eight. Draw the straight segment between the resulting sites. On each coordinate line the transverse colors determine the missing $u_i$ uniquely, and the transverse labels then determine exactly one endpoint in every successive cell. Therefore all positive links occur once, even if a path passes through vertices of other graphs. The graphs have disjoint endpoint sets. In a fixed graph parallel lines are separated by at least two. Every path has 48 private links at longitudinal offsets $c(u_i)+15$ through $c(u_i)+62$ in its starting cell. Both endpoints of each private link are outside the interval of possible transverse positions of any perpendicular line of that graph. No two private links of the graph share a face. This property need not hold across graphs.

The map forgetting $a$ is a graph covering of the cell lattice. Every closed simple cycle of length less than eight would project to a cyclically nonbacktracking closed walk of length four or six. No winding is possible at those lengths. Its change of label in direction $i$ is the sum of the increments of $\Phi$ on just its $i$ edges. These changes are translation invariant on a closed walk since translating $\Phi$ adds an affine function. The [integer enumeration](scripts/wilson_window_lifts.py) starts at zero, branches over every signed direction except immediate reversal, and excludes final reversal of the first step. A prefix is pruned only if its length plus its distance to zero exceeds six.

| Dimension | Length four returns | Length six returns | Zero change of all labels |
|---:|---:|---:|---:|
| 3 | 24 | 264 | 0 |
| 4 | 48 | 912 | 0 |

One can also see the obstruction directly. In two coordinates these walks enclose one or two squares with signed area $\pm1$ or $\pm2$, so the nonzero change has magnitude one, two or four. With three axes used, each is traversed once in each sense. The pair areas are zero or $\pm1$ according to whether the two pairs interlace. Some pair interlaces since a noncrossing pairing would contain an adjacent reversal. Vanishing at every axis requires a circulation on the triangle with all three weighted areas of the same nonzero magnitude. Each triangle has one weight two and two weights one. All possible row sums have magnitude less than eight. This proves girth at least eight.

## 3. Summing conditional Fourier blocks

Order the graphs and expose their products successively. Use the [conditional frame argument](WILSON_GRID_ERASURE.md#1-a-conditional-estimate-for-several-graphs). For a spatial graph include $Y$ in the history, and for the spacetime partition take the exterior empty. Each history is invariant under frame rotations at the next graph's vertices. An earlier product passing through a vertex cancels the frame there. First condition further on every link except the next graph's private links. These links are independent, tilted by fields of norm at most $6b$, because no face contains two. The full history is measurable under this finer conditioning. The conditional law given the history is the mixture of the vertex-gauge averages of those finer laws. This assertion uses gauge symmetry only for the history. For the stationary measure the finer conditioning can be taken inside a finite slab with both endpoint weights fixed.

With $m$ private links per path put
$$
 \beta=\left(\frac{I_2(6b)}{I_1(6b)}\right)^m,\quad
 r=\beta^2,\quad s=\frac{1+r}{(1-r)^3}-1,\quad
 \Delta=2D,\quad h=4(2\Delta-2).
$$
At zero coupling use $\beta=0$. The [single-link Fourier comparison](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products) bounds every positive-degree $k$ mean matrix in operator norm by $\beta^k$ on each path. By Plancherel its total squared weight is at most $(k+1)^2 r^k$. Summing gives $s$ per active edge. Projection does not increase this norm. A degree-one vertex of the active support kills the block by Haar averaging. Components on disjoint vertex sets factor for the finer law after projection.

For a connected support of $l$ edges containing a specified root edge, the number of possibilities is at most $h^{l-1}$. Use a deterministic rooted ordered spanning tree in the line graph. There are at most $4^{l-1}$ shapes, and each next edge has at most $2\Delta-2$ choices from its parent. For girth at least $g$ each nonempty component costs at least $g$ active edges. Dropping disjointness of the components and summing the ordered lists divided by factorials bounds the conditional squared norm including the constant by $\exp(K_i P)$, where $K_i$ counts paths in graph $i$ and
$$
               P=\frac{s(hs)^{g-1}}{1-hs},\qquad hs<1 .                    \tag{3}
$$
Mixtures preserve the bound by convexity. For the joint density integrate the last graph's conditional density squared, then the preceding one, and so on. Thus for $K=\sum_i K_i$,
$$
             \chi^2\le e^{KP}-1.                                          \tag{4}
$$

For the finite calculation with $g=8$, every connected surviving support with fewer than 12 edges is a simple cycle. Otherwise there are two edge-disjoint cycles or three internally disjoint paths between the same two vertices. Indeed start at a cycle and follow an unused edge until the path returns to it or forms a new cycle, using minimum degree two. In the three-path case every pair has length at least eight, so the total length is at least 12. On a simple cycle the invariant forces a common label and the squared norm in that label is at most $(k+1)^2r^{kl}$ by the trace of the product. Count directed nonbacktracking walks and divide by $2l$. In (4) use the sharper
$$
 P=\sum_{l=8}^{11}\frac{(\Delta-1)^{l-1}}l\,
                  \frac{4r^l}{1-9r^l/4}+
                  \frac{s(hs)^{11}}{1-hs}.
$$
The first tail uses $((k+2)/(k+1))^2\le9/4$. With $m=48$, $K=D\prod n_i/64$ and $I_2(15)/I_1(15)<0.901789$, outward arithmetic gives (1) and the four-dimensional bound. The largest allowed coupling suffices by monotonicity of the conditional tilt.
