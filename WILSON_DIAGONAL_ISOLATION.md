# Isolating a mark even when a remote copy has the same spatial position

26 December 2026 · Proof for review · [Long time columns](WILSON_LONG_TIME_COLUMNS.md) · [Earlier spatial isolation](WILSON_MOMENTUM_PARALLELOGRAM.md#3-an-isolated-mark) · [First cone](WILSON_MOMENTUM_UPPER.md)

## 1. The estimate

Work with the original isotropic Wilson law and the one-reference pressure and positive transfer hypotheses of the first link. Let $s=PD$, $S=TD$ with $s\in4\mathbb N$, integer $P$, $T$ an integer multiple of $P$ and $P\le T\le P^{a+1}$, with $a$ fixed. Take the mesh limit at each fixed $P$. The coordinates below are physical, prior to multiplication by $D$ ticks per unit.

Consider two lists of $l$ bounded local marks. Each mark is a function of links in a box of radius at most $w$, of modulus at most one. In each list the marks lie in a common time slab of bounded width. The second list has the same spatial centers as the first, with the marks allowed to differ. We may choose its time position. Designate a mark in the first list, and a spatial axis $x$. Suppose in this axis its center is at circle distance at least $R$ from every **other** center of its first list, with $1\le R\le P/2$. Fix an integer $d\ge1$. Use
$$
               \Delta_x^d=\big((1-U_x^2)/2\big)^d
$$
on the designated mark, where $U_x$ denotes physical unit translation. The second list is left fixed, including a possible already differenced copy of this mark. The extra factor 2 in the translation step keeps the same diagonal parity for every integer $D$.

There is a placement of the second list, at distance bounded below by a fixed positive multiple of $P$ in **both** time directions for large $P$, such that the expectation $C$ of the product satisfies
$$
        \limsup_{D\to\infty}|C|
                \le C_{l,d,w,a}
                 \min\left(1,\left(\frac{\log(2P)}{R}\right)^d\right).
                                                                    \tag{1}
$$
The constant may also depend on (2) of the first link and on the fixed time widths. The estimate is uniform in the shapes of the bounded marks. One can use the same choice for any ordering of the marks within those bounded slabs, with the indicated centers. The placement is allowed to depend on the two lists of centers. This freedom will come from splitting a total free time between two factors in a positive trace.

Straight isolation in the $x$ reading fails because of the matching center in the late list. We use diagonal continuations to cross this single overlap, and the **ordinary** axial reading a small distance to either side to keep the norm bounded.

## 2. Choice of the second time

The projections in the $(t,x)$ plane onto $t+x$ and $t-x$ both have period $P$ because $P\mid T$. Take the first slab near time zero, the selected mark at $x=0$ after a translation. Choose the late origin $u$ so that along **each** projected coordinate every late center is at circle distance at least $\rho P$ from the selected center, with $\rho=1/(100(l+1))$. For the ideal centers at times $0,u$, the forbidden arcs for $u\bmod P$ have total length at most $4l\rho P$. Choose outside these arcs with $P/4\le u\le3P/4$. The actual bounded offsets and rounding to ticks leave at least $\rho P/2$ for large $P$. The early centers except the selected one are at distance at least $R-O(1)$ in both projections. Taking $R$ above a fixed constant handles the offsets and supports. In particular we may put the late slab wholly away from both ends of the time interval, allowing any bounded padding.

In the ordinary trace of the product **before** differencing the designated mark, translate just that mark by
$$
             (\delta t,\delta x)=(z_++z_-,z_+-z_-).
$$
For real $z_\pm$ on the grid with $|z_\pm|\le c_l R$ and $c_l>0$ small enough, the mark stays isolated in both diagonal clocks. Indeed each projected coordinate changes by twice the corresponding variable. Other marks need not be separated from one another.

## 3. A complex extension of size proportional to the isolation

With one variable on its real grid, continue the other by changing the two gaps on either side of the isolated mark. Enclose all the remaining marks in the complementary diagonal strip, leaving gaps of length at least $c_l R D$ before the motion, decreasing $c_l$ if necessary. Use the same unitary closing along the diagonal spatial period for all the displacements. A change of seam may be made in a free gap or through a fixed strip by using its lift to the diagonal cylinder. The argument with two extended strips in [the long time proof §2](WILSON_LONG_TIME_COLUMNS.md#2-geometry-for-the-first-cone) works also when the complementary occupied strip is longer than half the clock. Here are the details for this case.

Let $K$ be the positive diagonal transfer in bulk units, time length $s/2$ ticks, diagonal spatial period $T$ in diagonal units. For any integer $b$ comparable to $RD$ from below and at most $s/2$, the log of the unshifted trace of $K^{2b}$ is bounded above by a fixed polynomial in $P$. To see this without any divisibility of $b$, first exchange the two diagonal axes as needed. The unshifted diagonal log per volume decreases with either integer diagonal period by the positive transfer power inequality. Reduce the two diagonal periods $2b,TD$ to their common smaller length $v$. The unshifted trace at $v,v$ is bounded above by the axial one at $v,2v$ in ticks, by dropping the closing. Thus the pressure per volume is bounded by a constant by the one-reference assumption once $R$ is sufficiently large. The log bound is $C T P^3$. Both diagonal readings are of the underlying Wilson integral. They use the two-height wall convention, so exchanging the readings leaves the same number $2(2b)TD$ of plane sites. The same comparison bounds the norm of any remaining ordinary positive power with exponent at most $s/2$, by using the unshifted trace at $s/4$.

Consequently include additional real integer free ticks on either side of the selected mark so its occupied strip is at least a small fixed multiple of $RD$ ticks thick. The other strip can likewise be taken this thick. Throughout a smaller real interval the gaps still have positive real parts. Each occupied strip is Hilbert–Schmidt with squared norm at most the unshifted trace at twice its thickness by kernel domination. The remaining imaginary powers are contractions. The original unshifted rectangular normalization is at least one in bulk units. This gives the bound
$$
                         \exp(C P^{4+a})
$$
for either separate continuation. No positive real kernel interpretation of imaginary powers is required.


On a smaller real square these bounds supply equicontinuity on the grid by the separate Cauchy estimates, at each fixed $P$. Extract along any subsequence attaining an upper limit. After further extraction the limit extends separately in either variable with the same bound when the other variable is real, by normal families using approximating grid values of the real variable. To get a joint neighborhood, rescale an interior square to $[-1,1]^2$ and take Chebyshev coefficients. Moving the contour of the larger index to a fixed ellipse gives $C\exp(C P^{4+a})\sigma^{-\max(i,j)}$ with $\sigma>1$ independent of $P,R$. The series converges normally on a product of ellipses of radius $\sigma^{1/4}$. Restrict to $z_+=z/2,z_-=-z/2$. The result $F(z)$ interpolates the displacement in $x$ alone at the limiting real points. In particular shifts $0,2,\ldots,2d$ have their exact limiting values. For some $\eta_l>0$,
$$
            \log |F(z)|\le C P^{4+a}
                   \quad (|\Re z|,|\Im z|\le\eta_l R).              \tag{2}
$$
For slowly growing or bounded $R$ with insufficient room we simply use $|C|\le1$ in (1).

## 4. The two straight readings

Take $h=\eta_l R/2$ and $b=R/(K_0\log(2P))$ with a fixed large $K_0$. Assume $b$ is larger than a sufficiently large constant depending on the support widths, $l$ and $d$. On the two lines $\Re z=\pm b$ the selected mark is separated in $x$ from **all** others, the closest possible one being its copy at the original center. We claim
$$
                       |F(\pm b+i y)|\le1\qquad(|y|\le h).
                                                                    \tag{3}
$$
For real displacements in a small neighborhood of either value use $x$ as transfer time. The gap between the selected mark and any other is then at least $b/2$ in center distance. In the argument of [the isolated-mark proof](WILSON_MOMENTUM_PARALLELOGRAM.md#3-an-isolated-mark), take an even number $m$ of cells between $6P/b$ and $8P/b$, of tick widths $\lfloor s/m\rfloor$, with an unmarked remainder of $j<m$ ticks. By translating the cell grid, avoid cutting any support, leaving room at both ends. Indeed the fraction of forbidden placements is at most $C l(m(wD+1)+j)/s<1$ by the choice of the lower bound on $b$. The selected mark has its own cell. The other marks can be grouped in the remaining cells. This holds for approximating real **grid** displacements. Each cell insertion has Schatten $m$-norm at most the $m$-th root of the unshifted trace at $s-j$, by integrating an alternating cycle of that cell and its adjoint in absolute value. Use the $x$ transfer in Perron units. The imaginary powers for the displacement can be put at the two interfaces of its cell by commutation across free gaps. Trace Hölder and the contraction of the remainder give modulus at most
$$
         z_x(s-j)/z_x(s)\ \le\
         \exp\big((2j/s)(\log z_x(s/2)-\log z_x(s))\big)
                     \longrightarrow 1
$$
for the normalized trace, at any imaginary height and the chosen real grid displacements. The log difference is bounded at fixed $P,T$ by the reference estimate. For heights of real part between these displacements one can use the three-lines bound on the intervening strip of the same spectral power interpolation. The free gaps are strictly positive there and the absolute spectral-power bound is finite throughout at fixed grid. Thus normal families give the axial continuation with bound one in the limit. Agreement on the real interval of overlap, even using only the even-displacement grid, identifies it with (2) by the identity theorem. This proves (3).

On $|\Re z|\le b$, $|\Im z|\le h$ a majorant of $\log|F|$ is
$$
 C\sqrt{2}\,P^{4+a}\cos\left(\frac{\pi\Re z}{4b}\right)
               \frac{\cosh(\pi\Im z/(4b))}{\cosh(\pi h/(4b))}.
$$
This is harmonic, nonnegative on the two vertical sides, and sufficient on the horizontal ones by (2). Take $K_0$ large depending on $a,\eta_l$. Then $|F|\le 2$ in the disc of radius $b/2$ about zero for large $P$. Cauchy's inequality on discs of radius $b/4$ about $[0,2d]$ and the integral formula for the $d$-th difference of step 2 give the desired $C_d b^{-d}$ after division by $2^d$. If $b$ was below the required fixed lower bound, increase the constant in (1). This proves (1) for every upper-limit extraction. It costs a power of $\log P$ and no power of $P$ per differentiation.

