# Independent private coins on a four-dimensional interior grid

27 December 2026 (New York) · Conditional estimate for review · [Cell seminorm input](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm) · [Application to the exterior](WILSON_EXTERIOR_PREDICTION.md)

## 1. A prediction cost

Use the original isotropic Wilson cubes in the ordered limits with $s=P D_N$ ticks per side, $4\mid s$. Assume the one-reference pressure bound A6 uniformly on the actual coefficients and the complex-translation and diagonal-transfer hypotheses used for [the chessboard seminorm bound (4)](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm). In particular use (3), (4) and the bounded-tick trimming argument there. Only the local analytic estimate is needed, not a formula for the thermodynamic pressure function.

Use real fine readings $|F|\le1$ of fixed bounded support in physical units. They may vary at every refinement. For a fixed positive even integer $\ell$ and integer $p\ge1$ use
$$
                     B=2^{-p}(1-\tau_\ell)^p F
$$
with $\tau_\ell$ translation in physical time. A fixed time coordinate is used for the difference. Use $d$ a sufficiently large integer, $R\ge 100d$ fixed in the ordered limits. In the physical cube of maximum radius $R/4$ about zero place translates $B_i$ centered at the points of $(4d\mathbb Z)^4$ of maximum radius $\le R/8$, with the origin of the reading as its center. Include every such point and let $M$ be the number. Then $M\ge c_0(R/d)^4$. Take $d$ sufficiently large for the whole reading at a center, including all shifts, to fit inside the small allowed support in the cell estimate.

Draw signs $U_i$ independently given the field, with respective conditional means $B_i$. Their multi-information relative to independent fair signs satisfies
$$
      \boxed{\quad
      \overline{\lim}\ \frac{M\log2-\mathsf H(U)}{M}
                                    \le C_{p,\ell} d^{-2p} .\quad} \tag{1}
$$
Here and below $\overline{\lim}$ is the ordered upper limit, first refining the mesh at each $P$, then taking $P$ large. Both $R$ and $d$ are held fixed until after those limits. Constants need not be uniform in the order $p$. We give a further consequence for **any** other record $Z$ sampled independently of the private coins given the field:
$$
   \overline{\lim}\ \frac1M\sum_i\|\mathbb E[B_i\mid Z]\|_2^2
           \le 2 C_{p,\ell}d^{-2p}
                     +\frac{2}{M}\,\overline{\lim}\ I(U;Z).        \tag{2}
$$
The records need not have an alphabet of bounded cardinality. In particular $Z$ may consist of all original links outside a physical box.

## 2. Product bound on a fixed finite lattice of centers

For every subset $S$ of the $M$ points the bound needed is
$$
             \overline{\lim}\,
               \left|\mathbb E\prod_{i\in S} B_i\right|
                                \le (C_{p,\ell}'d^{-p})^{|S|}.     \tag{3}
$$
Take $m=2\lceil P/(2d)\rceil$, $L=2\lfloor s/(2m)\rfloor$. After the two limits $L/D_N\to d$. For each fixed list take $P$ sufficiently large. Put the central insertion at the offset in [the local cell calculation](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm) by translating the cell walls, with physical time in its moving coordinate. Other centers are displaced by multiples of $4d$ in all four directions. Measured from the corresponding walls of the array of cells of tick length $L$, every required center has the same limiting fractional offset since the list is fixed. In particular the small offset tolerance is sufficient for all sufficiently large $P$ and then $N$.

Place the spare ticks $s-mL$ at empty seams. In each direction the number $k$ of occupied rows is strictly less than $m$, bounded at fixed $R,d$. Apply the trimming in [the subdivision argument](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer) on each axis. It only needs empty seams in that axis, not the restriction to a common time layer. Indeed the gap clock on that axis is $(s-kL)/(1-k/m)$ and differs from $mL$ by boundedly many ticks at fixed $P,m$. This gives a factor $\exp(o_N(1))$ times the product of cell seminorms on the exact $(mL)^4$ cube. Each occupied cell carries one mark, and reflections of the odd cells are allowed by the seminorm symmetries.

Use the order $p$ Cauchy estimate from (4) of that argument. Namely integrate the derivative of order $p$ over the $p$ translation increments, using disks of radius $\rho (P/m)/2$ and $p\ell\le \rho(P/m)/2$. This bounds the mesh upper limit of each seminorm by
$$
       2^{-p} p!\left(\frac{2\ell}{\rho(P/m)}\right)^p
                       \exp\big(C(1+P^3)/m^4\big).
$$
The normalized exponential tends to one for fixed $d$. This proves (3) simultaneously on the finite list. It uses an estimate for one mark in the cell seminorm, without a common radius assertion for a growing number of independent analytic continuations.

## 3. Entropy calculation

Let $f$ be the density of the vector $U$ against fair product signs. Its Walsh coefficient for $S$ is $\mathbb E\prod_{i\in S}B_i$ by independence of the coins given the Wilson field. By Jensen under the law of $U$, followed by Parseval,
$$
        M\log2-\mathsf H(U)
            =\mathbb E\log f(U)
            \le \log\sum_{S\subseteq [M]}
                         \left|\mathbb E\prod_{i\in S}B_i\right|^2 .
$$
Apply (3), the binomial formula and $\log(1+x)\le x$ to get (1). The signs actually have fair one-site marginals by translation. By the binary entropy inequality $\log2-h((1+t)/2)\ge t^2/2$ and conditional entropy subadditivity,
$$
    \tfrac12\sum_i\|\mathbb E[B_i\mid Z]\|_2^2
       \le M\log2-\mathsf H(U\mid Z)
        = M\log2-\mathsf H(U)+I(U;Z).
$$
This proves (2). The estimate is suited to the case where the informative boundary has order $R^3$ while the centers occupy order $R^4$ positions at fixed spacing. It does not require a mixing estimate for the unfiltered $F$.

