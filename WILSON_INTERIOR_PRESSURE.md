# A quadratic pressure bound for weighted interior readings

27 December 2026 (New York) · Proof for review under the cell hypotheses · [Local pressure](WILSON_LOCAL_PRESSURE.md) · [Interior signs](WILSON_INTERIOR_SIGNS.md) · [Time exterior](WILSON_TIME_EXTERIOR.md)

## 1. Uniform weights in four directions

Use the analytic and one-reference assumptions of [the interior-sign estimate](WILSON_INTERIOR_SIGNS.md). We give a weighted version of the exponential estimate of [the local pressure proof](WILSON_LOCAL_PRESSURE.md#4-exponential-moments-and-the-strip-comparison), extending the grid to **four** directions. For a bounded support radius, fixed displacement $\ell>0$ even and $p\ge5$, put
$$
                          B=2^{-p}(1-\tau_\ell)^p F,\quad
                                      |F|\le1\text{ real}.
$$
Use the spatial and time translates indexed by a subset $\mathcal J$ in a half-box of a regular four-dimensional cell grid. One reading per center is allowed. The physical grid spacing $d_0$ is sufficiently large and fixed, and centers are at the cell midpoints rounded to the fine grid. The precise grid used below is for a fixed truncation $K$ a power of two:
$$
     m=2K\left\lceil\frac{P}{2K d_0}\right\rceil,\quad
     L=256\left\lfloor\frac{s}{256m}\right\rfloor,
             \qquad s=P D_N .
$$
Cells have side $L$ ticks. Use at most $m/2$ consecutive cells in any direction and keep the occupied box away from the unused seams by at least $2K$ cells. For fixed finite arrangements one may also use prescribed centers at exact multiples of $d_0$ in physical units with offsets from the cell centers less than one tenth of a cell for all sufficiently large $P$. Use independent private signs $U_i$ of conditional means $B_i$ on the original field. Write $M=|\mathcal J|$.

There exist constants $c,C>0$ independent of $K,P,M$ and all deterministic $|t_i|\le c$ such that for $P$ sufficiently large at fixed $K$,
$$
      \limsup_{N\to\infty}\ \sup_{(t_i)}
          \left(\log\mathbb E \exp\sum_{i\in\mathcal J} t_i U_i
             - C\sum_{i\in\mathcal J}(t_i^2+K^{-\beta}|t_i|)\right)
                    \le0,\qquad \beta=p(31/32)^4>4 .                \tag{1}
$$
A change of constant is allowed for the small offsets just specified. No independence of the $B_i$ is asserted.

## 2. Cost for an isolated mark

For nonempty $S\subseteq\mathcal J$, let $r_i$ be the largest power of two not exceeding $K$ or the distance to any other member of $S$ in maximum cell index distance, whichever is smaller. We have
$$
       \limsup_N \left|\mathbb E\prod_{i\in S} B_i\right|
                            \le\prod_{i\in S} C r_i^{-\beta}.       \tag{2}
$$
We detail the scope of the [cell subdivision estimate](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer). The dyadic grid translation uses the four independent offsets modulo $K$ in **all** directions. The top trimming still uses fewer than all the available rows on each axis, by the spare cells and half-box convention. At fixed $P$ its cost tends to one by the same bounded-tick argument. Refining the occupied cells down the tree, a stopping cell of side $r_i L$ has no other center of $S$ by the maximum index distance, now taken in four directions. Each such cell has a single mark. The cells are disjoint by nesting. Good centers at distance at least $r_i L/64$ from the walls admit shortening to $r_i L/128$ and the order $p$ Cauchy estimate as in [the interior-sign estimate](WILSON_INTERIOR_SIGNS.md#2-product-bound-on-a-fixed-finite-lattice-of-centers). The support and displacement fit there even at the base scale by choosing $d_0$ large. At fixed $K$ the exponential correction in that estimate is at most two for all needed scales at large $P$. The resulting bound for each good center is $C r_i^{-p}$, with one as a bound for the other centers.

For $r_i\ge64$ there are at least $31r_i/32$ good choices along each axis, since the disallowed parts total $r_i/32$ cells with integer endpoints. The small permitted center offsets do not change that count. Average the product bounds geometrically over grid translations, absorbing smaller $r_i$ in $C$. This proves (2). Neither the stopping nor the one-cell continuation used that one coordinate was common to all marks.

## 3. Summing with a square on the actual weights

Expand the conditional sign moment using the product of $\cosh(t_i)(1+B_i\tanh(t_i))$. The cosh factors cost $\exp(\sum t_i^2/2)$. For the remaining sum use (2) and $|\tanh t_i|\le|t_i|$. This costs at most
$$
     \sum_{S\subseteq\mathcal J}\prod_{i\in S}
           C_0 |t_i|\left(K^{-\beta}
                    +\sum_{j\in S\setminus\{i\}} d_{ij}^{-\beta}\right)
$$
in the mesh upper limit at fixed $P$, where $d_{ij}$ is the index distance. The expansion is finite there, so the estimate applies to a supremum over weights. The row sums of the off-diagonal matrix are bounded by
$$
                H=\max\left(1,\sum_{n\ge1}
                   [(2n+1)^4-(2n-1)^4]\,n^{-\beta}\right)<\infty .
$$

In each term of the product draw an arrow to the chosen neighbor, or no arrow for the constant. Singletons contribute at most $C_0K^{-\beta}\sum |t_i|$ to the sum of connected weights. For a connected component of size $k\ge2$ use
$$
        \prod_{v=1}^k |t_{i_v}|\le
                c^{k-2}\,\frac1k\sum_{v=1}^k t_{i_v}^2 ,
$$
by the geometric mean inequality and $|t_{i_v}|\le c$. Label its vertices. There are at most $k^k$ choices of arrows or constants. Keep one spanning tree of the connected assignment, dropping remaining edge and constant factors at most one. Root that tree at the vertex bearing the square. Sum from the leaves, relaxing distinctness away from tree edges, for a factor at most $H^{k-1}\sum_i t_i^2$. Then divide by $k!$ for the labels. The total connected cost for this size is bounded by
$$
                  (e C_0 H)^k c^{k-2}\sum_i t_i^2 .
$$
Choose $e C_0 H c<1/2$. Exponentiating the connected sum includes all collections of disjoint components and only adds nonnegative terms. This proves (1).

## 4. A prediction bound without a spacing loss

Let $Z$ be an exterior observation generated independently of the coins given the fine field. Use the entropy variational inequality for $(U,Z)$ against the product of its marginals with
$$
                    t_i(Z)=a\,\mathbb E[B_i\mid Z],\qquad
                   0<a\le\min(c,1/(4C)).
$$
More explicitly, apply it to $\mathcal L(U\mid Z)$ against $\mathcal L(U)$ and integrate in $Z$. The expected linear part is $a\sum_i\|\mathbb E[B_i\mid Z]\|_2^2$. The logarithmic moment term is bounded by (1) under the **ordinary marginal**, using its uniform weight estimate. Absorbing the quadratic cost and using $C K^{-\beta}|x|\le x^2/4+C^2 K^{-2\beta}$ gives
$$
  \limsup_N\frac1M\sum_i\|\mathbb E[B_i\mid Z]\|_2^2
           \le C'\left(\limsup_N\frac{I(U;Z)}{M}+K^{-2\beta}\right). \tag{3}
$$
The constants are independent of the alphabet or dimension of $Z$. For a finite array held fixed in physical units, take the large-volume limit first and then $K\to\infty$. Applying (3) to [the boundary information estimate (2)](WILSON_EXTERIOR_PREDICTION.md#2-the-information-capacity-of-a-physical-boundary) with $M\ge c_1 R^4$ thus gives
$$
               \overline{\lim}\ \|\mathbb E[B\mid\mathcal O_R]\|_2^2
                            \le C''\,\frac{\log(2R)}{R}             \tag{4}
$$
for every fixed $p\ge5$. Here the grid has fixed sufficiently large integer spacing and occupies a small four-cube inside radius $R/4$. The individual translated exterior is contained in the common exterior as in §3 there. This last estimate uses the two-target posterior input. The estimates up through (3) do not.

