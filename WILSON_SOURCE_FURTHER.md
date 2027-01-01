# A pressure bound for the entire reflected correlation tail

[Source estimate](WILSON_SOURCE_LIMIT.md) · [Strip comparison](WILSON_LOCAL_PRESSURE.md) · [Pressure conventions](WILSON_PRESSURE_DYNAMICS.md) · [Checks](scripts/wilson_source_further.py) · [Record](data/wilson_source_further.json)

The same two Wilson strips can test **all dyadic scales**. Place increasingly large blocks in successive disjoint time intervals of each strip. The quadratic source estimate controls linear combinations of the readings in each strip. Gaussian integration then bounds the cost of a weighted dot product under the product of the two strip laws. A single strip information bound pays for the entire sum.

## 1. Statement

Use ordinary isotropic four-dimensional $SU(2)$ Wilson cubes. Assume the [one-reference bound A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md), the Wilson diagonal transfer and interpolation inputs of [the source estimate](WILSON_SOURCE_LIMIT.md), and the resulting [momentum cone](WILSON_MOMENTUM_UPPER.md). Use the same bare coefficient on all comparison boxes at a given cutoff and reference. First take mesh limits at fixed physical side $P$ with $s=PD\in4\mathbb N$ ticks, then take $P\to\infty$. Work on any common extraction with the [one-period pressure](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures) $Y_P(t)/P^3\to t p_1(t)$, where $Y_P$ is log thermal trace in Perron units.

Let $F$ be a real reading of magnitude at most one in a cube of fixed side $a$, centered about a site, with one face against the time reflection plane. It can vary through the limits. Use its limiting finite-energy reflected measure $\nu_F$, as in [the band argument](WILSON_BAND_RIGIDITY.md#1-statement-and-common-extraction). In particular the measure is positive, supported in $E\ge\|\mathbf p\|_\infty$, and has mass at most one. Write
$$
 c_F(t)=\int_{E>0}e^{-tE}\,d\nu_F,\qquad N_F(w)=\nu_F(0<E\le w).
$$
Here the static atom is omitted, even when the reading has mean zero. Uniformly in sufficiently large fixed integer clocks $q$,
$$
 \boxed{\displaystyle
 c_F(q)^2+\int_0^\infty c_F(q+r)^2\,dr
             \le C_a q p_1(2q).}                                 \tag{1}
$$
If $\mathcal S F=0$, where $\mathcal S$ averages signed coordinate permutations through the center with link reversal, the static atom vanishes and one can insert $(1+r)^4$ in the integral. Constants can also depend on the reference bounds.

In particular, for $0<w\le V$ with $V$ fixed,
$$
 \boxed{\displaystyle N_F(w)\le C_{a,V} e^{qw}\sqrt{wq p_1(2q)}.}  \tag{2}
$$
There is an extra factor $w^2$ for $\mathcal S F=0$. Indeed $c_F(q+r)\ge e^{-qw-1}N_F(w)$ for $0\le r\le1/w$. A nonzero [quadratic coefficient](WILSON_BAND_RIGIDITY.md) therefore requires $\liminf_{q\to\infty}q^4 p_1(2q)>0$. At $w=1/q$, (2) improves the bound obtained by applying [the macroscopic strip test](WILSON_LOCAL_PRESSURE.md) directly to a fixed reading by a factor $q^2$ on a fixed-ratio band. These are necessary pressure costs. Neither decay of $p_1$ beyond that threshold nor a positive gap is proved.

## 2. Many coefficients on the adapted grid

Take a reading $H$ with $|H|\le1$, $\mathcal S H=0$ and fixed support side $a$. Let $b=2a$. Use the grid directly from [the source estimate, §2](WILSON_SOURCE_LIMIT.md#2-reduction-to-repeated-cells). With $J$ fixed sufficiently large and divisible by four, and $R$ fixed dyadic, take $m$ the closest multiple of $8RJ$ to $P/b$, $B=256\lfloor s/(256m)\rfloor$ and $n=mB$. Thus $B$ ticks represent a distance tending to $b$ in the ordered limits at fixed $R$.

We need the following quantitative version of the source calculation. Allow a set $I$ of translates on this grid, occupying at most $m/2$ consecutive cells on each axis. For sufficiently large $P$ at fixed $R$, on every subsequential **mesh** limit of these readings at fixed $P$,
$$
 \log\mathbb E \exp\left(\sum_{z\in I}h_z H_z\right)
 \le C\sum_{z\in I}(h_z^2+R^{-\beta}|h_z|+P^{-1}),
 \qquad \beta=6(31/32)^4.                                      \tag{3}
$$
The constants are independent of $R,P,I,h$. Reflected copies also qualify, as do global translations. At fixed $P$ the vector is finite and bounded. Every such limit satisfies (3) for all real vectors $h$.

To verify (3) use the actual $B$ grid, skipping the spacing replacement in the source proof. In its formula (3) the occupied row counts are strictly below $m$, with spare cells for the seam. All normalization errors vanish in the mesh limit at this fixed $P$, even with the entire set $I$ present. For each site, formulas (8) and (11) there give a cost at most $C((1+P^3)/m^4+h_z^2+R^{-\beta}|h_z|)$ for $|h_z|$ below a fixed threshold. The first term is $O(1/P)$ for sufficiently large $P$ at fixed $R$. For larger coefficients strip off the corresponding bounded marks using $|h_z|\le C h_z^2$. The finite parity and transposition decomposition by Hölder only changes constants. There is no need to approximate all the translates on this growing grid by a fixed physical grid.

## 3. Disjoint blocks in two strips

First fix a largest index $k$. Take $L_j=2^j$ for $0\le j\le k$. Define
$$
 X_j=L_j^{-2}\sum_{u=L_j}^{2L_j-1}
         \sum_{z\in\{0,\ldots,L_j-1\}^3}
                     \tau_{B(u,z)}H ,
 \qquad X_*=H,\qquad L_*=1 .                                    \tag{4}
$$
Translations here count ticks. The extra star tests high energies. Different scales use disjoint time indices, including the star at zero. At each scale use spatial translates by $B L_j y$ with $y\in\{0,\ldots,\lfloor m/(4L_j)\rfloor-1\}^3$. Write $M_j=\lfloor m/(4L_j)\rfloor^3$. Distinct blocks in a single strip use disjoint sets of grid cells. For large $P$ they fit the row restriction in (3).

Write $U$ for this vector of spatial translates of $\theta X_j$, and $V$ for the corresponding translates of $\tau_q X_j$, with $\theta$ reflection about time zero and $q$ rounded to grid ticks. The two strips fit with free gaps $q$ on both sides for sufficiently large $P$ at fixed $k,q$, by enlarging into the unused circle. This uses no upper bound on the strip widths in terms of $q$. The cell centers within each vector share a common grid, with time order reversed on the left.

In a mesh limit at fixed $P$, for either $W=U,V$ and any coefficient vector $h$, (3) gives
$$
 \log\mathbb E e^{h\cdot W}\le A\|h\|^2+\epsilon,
 \qquad
 \epsilon=C\,(R^{-2\beta}+P^{-1})\sum_j M_j L_j^4 .             \tag{5}
$$
Indeed each block coefficient $h_i$ is distributed as $h_i/L_j^2$ over $L_j^4$ sites, preserving the square sum, and $L_j^2 R^{-\beta}|h_i|\le(h_i^2+L_j^4R^{-2\beta})/2$. All scale sums include the star unless specified. For fixed $k$, $\epsilon/P^3$ vanishes as $P\to\infty$ followed by $R\to\infty$.

Put weight $t_j$ on every block at scale $j$, with diagonal matrix $T$ of these weights. Under the product of the marginals, condition on $V$, apply (5), introduce an independent standard Gaussian vector $G$, and apply (5) again. This gives
$$
 \mathbb E_{\otimes} e^{U\cdot T V}
 \le e^\epsilon\mathbb E e^{A\|TV\|^2}
 = e^\epsilon\mathbb E_{G,V} e^{\sqrt{2A}G\cdot TV}
 \le e^{2\epsilon}\prod_j(1-4A^2t_j^2)^{-M_j/2}.                 \tag{6}
$$
Thus the log costs at most $2\epsilon+C\sum_j M_j t_j^2$ for $|t_j|\le t_0$ with $4A^2t_0^2\le1/2$. No spatial independence within a strip has been used.

## 4. Paying once for all scales

At finite cutoff apply entropy variation and [D26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md) to obtain
$$
 \mathbb E[U\cdot T V]\le
 \left(2+\frac{2q}{P-2q}\right)Y_P(2q)+\log\mathbb E_{\otimes}e^{U\cdot T V}.
$$
In this display use the actual grid clocks. Pass to a mesh subsequence for the joint vector at fixed $P$. Each coordinate is bounded by $L_j^2$, so both the dot product and its product-law exponential pass to the limit. This justifies using (6) even though the Gaussian test coefficients are unbounded. Divide by $P^3$, use $M_j/P^3\to(4bL_j)^{-3}$, send $P$ to infinity at fixed $R,k$, and then send $R$ to infinity.

By spatial translation invariance the left side before division is $\sum_j M_j t_j\mathbb E[(\theta X_j)\tau_q X_j]$. Let $d\mu_H=e^{-qE}d\nu_H$ and set $w_j=(4bL_j)^{-1}$. In the ordered limits the following numbers bound the respective pairings from below,
$$
 s_*=\mu_H(\text{all}),\qquad
 s_j=2^{-8} L_j^4\mu_H([0,w_j]),\quad 0\le j\le k.              \tag{7}
$$
Indeed the reflected measure of $X_j$ multiplies that of $H$ by
$$
 L_j^{-4}\left|\sum_{u=L_j}^{2L_j-1}e^{-buE}\right|^2
 \prod_{\ell=1}^3\left|\sum_{d=0}^{L_j-1}e^{ib d p_\ell}\right|^2 .
$$
This follows directly from the two transfer amplitudes with the actual physical spacing $B/D$ before limits. On the stated band the heat terms are at least $e^{-1/2}$ and the spatial terms have real part at least $\cos(1/4)$ by the cone. The integrands are nonnegative throughout. One may first test with compact continuous cutoffs on the full energy-momentum space and then exhaust it before restricting the limiting integral to the band. This avoids any continuity assumption at its endpoints or at zero. Only finitely many scales occur here and $B/D\to b$ for every fixed $R$. The limiting lower bounds use the original extraction for $H$, independently of $R$.

Consequently for nonnegative weights
$$
 \sum_j L_j^{-3} t_j s_j
    \le C q p_1(2q)+C'\sum_j L_j^{-3}t_j^2 .
$$
The numbers $s_j$ are uniformly bounded by [the fourth-power estimate](WILSON_SOURCE_LIMIT.md#6-spectral-consequence-and-the-residual-scalar) and the unit mass bound. Choose $t_j=\eta s_j$ with fixed $\eta>0$ small enough for (6) and $C'\eta\le1/2$. Now send $k\to\infty$ to get
$$
 \boxed{\displaystyle
 \mu_H(\text{all})^2+\sum_{j\ge0}L_j^5\mu_H([0,w_j])^2
                  \le C q p_1(2q).}                              \tag{8}
$$
All constants in the main terms are independent of $k$. The ordered removal of $\epsilon$ was for each fixed $k$.

## 5. First differences recover the scalar reading

For general $F$ split into $F_+$ and $F_-$ under reflection in the central time plane. Both pieces have magnitude at most one. On all Borel sets the reflected measures satisfy $\nu_F\le2(\nu_{F_+}+\nu_{F_-})$ by the squared-amplitude formula on a common extraction. The odd part has $\mathcal S F_-=0$. For the even part choose $d=a/2$ and form
$$
 G=(F_+-\tau_{2d} F_+)/2 .
$$
Round $d$ to ticks. In the enlarged centered cube of side $a+2d$, with the same facing time plane, $G$ is odd in time, has magnitude at most one, and
$$
 d\nu_G=\tfrac14(1-e^{-2dE})^2\,d\nu_{F_+}.
$$
This follows by expanding both translated amplitudes before taking limits. Use (8) for $G$ in the enlarged cube and for $F_-$ in the original cube. Since the enlarged cube gives smaller $w_j$, the bounds for $F_-$ hold also with these smaller thresholds.

With $w_j$ now from the enlarged cube, let $a_j=\mu_F((w_{j+1},w_j])$, using $d\mu_F=e^{-qE}d\nu_F$. On that annulus the difference multiplier is at least $c L_j^{-2}$, and on $E>w_0$ it is bounded below by a positive constant. Thus $a_j\le C L_j^2(\mu_G([0,w_j])+\mu_{F_-}([0,w_j]))$. Equation (8) implies
$$
 \mu_F((w_0,\infty))^2+\sum_{j\ge0}L_j a_j^2\le C q p_1(2q).
$$
One can replace $a_j$ by $A_j=\sum_{l\ge j}a_l$ since $L_j^{1/2}A_j=\sum_{n\ge0}2^{-n/2}L_{j+n}^{1/2}a_{j+n}$ and the geometric kernel is summable. This also controls $\mu_F((0,\infty))^2$.

Finally for $h=1$ here and $h=5$ in (8), on $E,E'>0$,
$$
 (E+E')^{-h}\le C_{a,h}\left(1+\sum_{j\ge0} L_j^h
                   \mathbf1_{\max(E,E')\le w_j}\right).
$$
For a maximum at most $w_0$ take the last containing band, and otherwise use the constant. Integrate against the two copies of $\mu_F$ on positive energies. The left side times $(h-1)!$ is exactly $\int_0^\infty r^{h-1} c_F(q+r)^2\,dr$ by Tonelli. This proves (1) and its weighted form, using monotonicity on the initial unit interval. No information on a scalar static atom is inferred by division through the difference.

The [finite checks](scripts/wilson_source_further.py) concern the block geometry, weights, Gaussian calculation and dyadic inequalities. The Wilson transfer and limit arguments are analytic and require the hypotheses of §1.
