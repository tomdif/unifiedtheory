# Spatial differences across many pairs of repeated centers

26 December 2026 · Proof for review · [Single diagonal isolation](WILSON_DIAGONAL_ISOLATION.md) · [Simultaneous grid construction](WILSON_SHORT_CLOCK_RANK.md) · [Column matrices](WILSON_SPATIAL_RETURN_PRODUCTS.md)

## 1. Estimate

Use the one-reference pressure bound (2) and original Wilson transfers in [the long-box argument](WILSON_LONG_TIME_COLUMNS.md), with $s=PD\in4\mathbb N$, time $T=MP$, $1\le M\le P^a$ integer. Write $L=\log(2P)$. Use $|F|\le1$ real of bounded support, $G=\prod_{a'=1}^3((1-U_{a'}^2)/2)^4 F$, and the grid of [the simultaneous estimate §2](WILSON_SHORT_CLOCK_RANK.md#2-the-finite-estimate). The only change is that we take just $Q_*=\lfloor m/32\rfloor$ consecutive cells in the middle of each grid, with $m$ again the largest even integer at most $P/H$, $H>100(w+10)$ fixed and $\ell=\lfloor s/m\rfloor$. In particular $Q_*\asymp P$. For $2\le n\le cP/L$ use all $N=Q_*^{3n}$ ordered tuples. With $K_j(0)$ and $H_n$ from the third link,
$$
              \limsup_{D\to\infty}H_n
                 \le N(C n L)^{3n} .                              \tag{1}
$$
Constants are independent of $n$ and $P$ and may depend on the support bound, $H,a$ and the reference. The proof is uniform in the choice of bounded mark. Both $P,n$ are held fixed in the inner limit. In particular the estimate is for the **mean of the squared norms**, the quantity needed in the return inequality.

## 2. Two lists and a choice of time

Apply [the column estimate (7)](WILSON_PRODUCT_RANK.md#4-the-squared-matrix-norm) at zero delay to each entry of $K_j(0)$. It bounds its thermal second moment by a product expectation on two lists of $2n$ marks, each mark $G$ or its time reflection, with the same spatial centers on the two lists. All the times within either list are within a fixed distance of its origin. Put the late origin at $P/2$ after the early one, rounding if needed. This is admissible for the free time split even for $T=P$. Since the centers span at most $P/32+O(1)$ in each spatial axis, the two lists are separated by at least $P/3$ along both $t+x$ and $t-x$ modulo $P$ for every one of these axes $x$.

In a fixed axis $x$ denote the cell labels of the first list by $q_i$ and put
$$
             r_i=\min_{h\ne i}|q_i-q_h|,\qquad
             R_i=(P/m) r_i.
$$
Let $K_*>1$ be a sufficiently large constant to be chosen independently of $P,n$. Select the indices $I=\{i:r_i\ge 2K_*L\}$. For those marks of the first list only, remove the four differences in $x$. The other differences, including all those on the second list, are absorbed into the marks. Bound the product by one if $I$ is empty.

## 3. A product of complex neighborhoods from two diagonal clocks

Write $l=|I|$. Move the selected marks by $(z_{i,+}+z_{i,-},z_{i,+}-z_{i,-})$ in $(t,x)$, in physical units. For real grid values with $|z_{i,\pm}|\le c_0 R_i$ and $c_0>0$ an absolute small constant, every selected center stays separated from every other center in both diagonal clocks. Within the early list the sum of the two displacement radii in either projection is at most $4c_0$ times the initial spatial center distance in the mesh limit, and the time offsets are bounded. The other list is farther away. Thus the gaps adjacent to selected insertions have length at least $c_1 K_* L$ in physical units after allowance for all supports, on sufficiently fine grids. In particular the clocks have room for a free interval of fixed length above the reference threshold.

Keep the minus variables real on the grid. Continue **all plus variables together** using the positive diagonal transfer in bulk units, with the same closing as in [the single isolation proof §3](WILSON_DIAGONAL_ISOLATION.md#3-a-complex-extension-of-size-proportional-to-the-isolation). Use one cyclic ordering of the moving marks and all intervening groups of unmoved marks, choosing the seam in a fixed free interval between the two lists. The occupied strips have integer powers and kernels dominated by the corresponding ordinary powers. The free gaps change by complex differences of adjacent displacements, with positive real parts even at the strip edges. For the fixed real values of the other variables this agrees with the Wilson integral on the joint grid. Interchanging the two clocks works identically.

Here is a size bound uniform in the number of variables. Denote the diagonal transfer by $K$. For a fixed sufficiently large $b_0$ in physical units, $b=\lceil b_0 D\rceil$, we have
$$
                 \log\operatorname{Tr} K^b\le C P^{4+a}.
$$
Indeed the transverse diagonal period is $TD$ ticks and one can reduce it to $b$ by monotonicity of the unshifted trace per site in that period. The equal diagonal periods $b,b$ admit an axial reading with clock $b$ and period $2b$ after dropping the closing, as in the first link. Undo the volume ratio in the log. Use $b$ real ticks in just **one free gap** for trace norm. All remaining factors cost at most $\max(1,\|K\|)^{s/2}$ together, because kernel domination gives operator norm domination and imaginary powers are contractions. Since $\|K\|^b\le\operatorname{Tr}K^b$, and the original normalization is at least one, either joint continuation is bounded by $\exp(CP^{5+a})$. No trace penalty is multiplied over the corners of the product.

Pass to subsequences at fixed $P,n$ as in the single isolation proof. Cauchy estimates give equicontinuity on the real grids in smaller boxes. Normal families with approximating grid values of the other block give a joint extension **in each block** when the other block is real. For clarity on the size of the combined neighborhood, rescale a smaller real box to the unit cube. For the multivariate Chebyshev coefficient with multiindices $\mu_+,\mu_-$ the two block bounds give
$$
       C^{2l}\exp(CP^{5+a})\,
                      \sigma^{-\max(|\mu_+|_1,|\mu_-|_1)}
$$
by moving all contours of one block at once, with $\sigma>1$ absolute. On the product of ellipses of radius $\sigma^{1/4}$ the sum converges normally with at most an additional $\exp(C l)$ factor. This uses a maximum of **two sums**, so there is no shrinking of the radii by $l$.

Restrict to $z_{i,+}=z_i/2$, $z_{i,-}=-z_i/2$. We have an extension $A$ in the pure spatial displacements, with
$$
    \log |A|\le C P^{5+a}
            \qquad (|\Re z_i|,|\Im z_i|\le\eta R_i,\ i\in I) .       \tag{2}
$$
Here $\eta>0$ is independent of $l$. The original displacements $0,2,4,6,8$ have their exact limiting values since the steps preserve diagonal parity. The proof applies to any subsequence attaining an upper limit in an entry under consideration.

## 4. Corners in the ordinary spatial reading

Set
$$
       b_i=(P/m)\lfloor r_i/(K_*L)\rfloor,\qquad h_i=\eta R_i/2 .
$$
Then $b_i\ge 2H$, and $b_i\le R_i/(K_*L)$. At every choice of signs and heights with $|y_i|\le h_i$ we claim
$$
                        |A(\pm b_i+i y_i:i\in I)|\le1.               \tag{3}
$$
On the grid the corresponding displacements in ticks are $\pm\ell\lfloor r_i/(K_*L)\rfloor$. Every selected mark lands at a grid center, away from its copy and with no other mark in that cell. All the unselected and late marks remain in their cells. The selected marks have positive free gaps in this real arrangement, also in a small product of real neighborhoods about it. Continue by the ordinary $x$ transfer separately for each such arrangement, without crossing the coincident centers at the origin. Put imaginary powers at the interfaces of selected cells. The [simultaneous cell proof (5)](WILSON_SHORT_CLOCK_RANK.md#3-simultaneous-isolation) gives the bound $z_x(P-j/D)/z_x(P)$ for $j=s-m\ell$, for all imaginary heights, and for nearby grid displacements kept within the same cells. This bound tends to one at fixed $P,n$ by the one-reference pressure estimate and log convexity. Between grid displacements apply the strip principle one variable at a time on the product of intervening tick intervals. This yields the same limiting bound in an open product about the real corners. The normal limit there agrees with (2) by agreement on the real grids, using just the even tick displacements if needed. The identity theorem, iterated in the variables, gives (3). The argument does not assert a straight continuation through the coincident copies.

In the product of rectangles of half-widths $b_i$ and half-heights $h_i$ a majorant of $\log|A|$ is
$$
 C\sqrt2 P^{5+a}\sum_{i\in I}
       \cos\left(\frac{\pi\Re z_i}{4b_i}\right)
       \frac{\cosh(\pi\Im z_i/(4b_i))}{\cosh(\pi h_i/(4b_i))}.
$$
Each term is nonnegative on its rectangle. On the product of the boundaries, if even one coordinate is on a horizontal side, (2) suffices. If all are on vertical sides use (3). Iteration of the one-variable maximum principle proves the comparison throughout. Since $l\le 2P$ and $h_i/b_i\ge\eta K_*L/2$, a fixed large $K_*$ gives $|A|\le2$ for all $|z_i|\le b_i/2$ simultaneously. Apply Cauchy in every variable around points of $[0,8]$ with radius $b_i/4$, then the integral formula for the normalized fourth differences. We get a factor at most $4! (4/b_i)^4$ per selected mark. For the original entry the resulting mesh upper bound on the second moment, from this one axis, is
$$
                     C^{2n}\prod_{i=1}^{2n}
                          (1+r_i/L)^{-4}.                          \tag{4}
$$
For $r_i<2K_*L$ the constant absorbs the omitted factors. The common factor 2 from Cauchy's bound is harmless.

## 5. Counting

For the nonnegative second moment multiply the three estimates (4) and take the cube root. The exponent per coordinate is then $4/3$. Apply the [rooted forest argument (7)](WILSON_SHORT_CLOCK_RANK.md#4-summing-the-entries) with
$$
      A_L=\sum_{j\in\mathbb Z}(1+|j|/L)^{-4/3}\le C L .
$$
For $c\le n$ roots the bound per axis, including the choices of forest, is at most $C^{2n}(nL)^{2n-c}Q_*^c$. This is at most $C^{2n}(nL Q_*)^n$ since $nL\le Q_*$ by the choice of the range in §1. The sum over $c$ costs at most another factor $2^n$. Multiplication over the three axes proves (1). At this stage each sum is finite before the mesh upper limit is taken. The fourth order in §1 compensates for using only the cube root here, compared with the power $2/3$ for the single-list estimate.
