# The scalar obstruction for arbitrary linear plaquette readings

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Marked moment improvement](WILSON_MARKED_RECTANGLES.md) · [Full limit](WILSON_PLAQUETTE_LIMIT.md) · [Earlier cell estimate](WILSON_CELL_CURVATURE.md) · [Momentum window](WILSON_PLAQUETTE_COLLECTIVE.md) · [Checks](scripts/wilson_orientation_curvature.py) · [Record](data/wilson_orientation_curvature.json) · [Lean](UnifiedTheory/Audit/WilsonOrientationCurvature.lean)

We can separate the remaining exception in the single-cell estimate from **all** the spatial weights and orientations on a one-tick row, at the actual coefficient. The linear combination of plaquette types with zero coefficient sum at each base point satisfies a direct low-energy bound, including at zero spatial momentum. A scalar term remains. Its cost is the curvature of the ordinary log partition function.

## 1. Exact setting

Use the ordinary periodic isotropic $SU(2)$ Wilson cube of side $n$ in ticks, $4\mid n$, $n\ge128$, $b\ge1$. Use the same coefficient on every auxiliary box. Write $Z$ for the unmarked integral and
$$
 f_n''=n^{-4}\operatorname{Var}\sum_p W_p,\qquad W_p=\tfrac12\operatorname{Tr}U_p .
$$
All rectangular partition ratios below have the same number $n^4$ of sites. Either bulk convention gives the same ratios. For definiteness let
$$
 H=\max_{\substack{\prod l_i=n^4\\l_i\in(n/4)\mathbb N}}
          \frac{Z(l_1,l_2,l_3,l_4)}{Z(n,n,n,n)}\ \ge1.             \tag{1}
$$
This finite factor is bounded independently of the mesh at each sufficiently large **fixed physical side** $P$ under the [one-reference pressure assumption A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md). Indeed all sides are at least $P/4$, so separate pressure monotonicity and the nonnegative bulk-subtracted denominator logarithm give a bound depending on $P$ and the reference. We assume no bound uniform in $P$.

Allow every spatial plaquette at time zero or one and every temporal plaquette in between. There are nine species at each spatial base point. For weights $w_\alpha(x)$, let $G$ be the ordinary centered sum of their half traces and put
$$
    S(x)=\sum_{\alpha=1}^9 w_\alpha(x),\qquad
    U(G)=\mathbb E|G|^2,\qquad h_\theta=\theta+1/(n-1).
$$
Use the positive **signed-energy** transfer measure at touching reflected rows of [the momentum window, §2](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference), in tick energies. For all $\theta\ge0$,
$$
 \boxed{\displaystyle
 \nu_G(E\le\theta)\le C h_\theta
       \left[U(G)+H\sum_{\alpha,x}|w_\alpha(x)|^2+
                                     f_n''\sum_x|S(x)|^2\right].} \tag{2}
$$
All constants denoted by $C$ are numerical. In particular [the two-edge variance lower bound](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance) gives, for a nonzero reading,
$$
 \frac{\nu_G(E\le\theta)}{U(G)}\le C b^2 h_\theta
       \left[H+f_n''\frac{\sum_x|S(x)|^2}{\sum_{\alpha,x}|w_\alpha(x)|^2}\right].
                                                                    \tag{3}
$$
At fixed $P$, $a=P/n$, $b\asymp\log n$, $\theta=a E_*$, the first term is $O_{P,E_*}((\log n)^2/n)$ under A6. In particular the fraction vanishes for $S=0$ even at a prescribed coefficient where $f_n''$ might be exceptionally large. If $b^2 f_n''=o(n)$ the fraction vanishes for **all** these readings, with no subgrid restriction. The proof uses reflection positivity of the ordinary transfers and the explicit diagonal transfer of [A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md).

## 2. Summable differences on two tori

We need two geometries. The first has ordinary period lattice $\Lambda_0=n\mathbb Z^4$. For the second, pick two axes $i,j$, let $e_\pm=e_i\pm e_j$, and replace their two ordinary periods by $(n/2)e_+$ and $n e_-$. Denote this lattice by $\Lambda_1$. Both have index $n^4$ and are contained in $(n/2)\mathbb Z^4$. Use the ordinary partition $Z_0=Z(n,n,n,n)$ to divide the integrals on **both** geometries, so the second expectation has total mass $Z_1/Z_0$.

Let $C(x)$ be the resulting two-mark integral at displacement $x$, the marks bounded by a fixed number and supported on one elementary cell. The same reasoning applies when an ordinary centered constant was included in either mark. Write $\Delta_v C(x)=C(x+v)-C(x)$. We will use
$$
       \sum_{x\bmod\Lambda}|\Delta_{2e_i}^{\,16}C(x)|\le C_0 H,\qquad
       \sum_{x\bmod\Lambda}|\Delta_{2e_+}^{\,32}C(x)|\le C_0 H,       \tag{4}
$$
where $C_0$ depends only on the bound on the marks. Here and below use diagonal transfer for the **unmarked free gaps**. If the mark needs a face straddling a wall, put that wall inside the marked block, leaving ordinary padding before and after the block.

### A single clock

Take $v=e_l$ or $e_l\pm e_m$. Use respectively height $x_l$ or $x_l\pm x_m$, so a shift by $v$ advances by one ordinary unit or two diagonal heights. The height period is the positive generator of the heights of $\Lambda$ and is a multiple of $n/2$. Use the transverse period lattice given by the kernel of the height inside $\Lambda$. In the diagonal case it has the chord direction and two spectator coordinates, possibly with skew identifications. The Wilson strip factorization and the Gaussian variables of A5 work on that transverse quotient, since the periods within a wall preserve every strip and its chord orientations. The even heights give copies of the same wall. Closing the clock inserts a transverse unitary. Removing that shift leaves an unshifted positive transfer trace of the same volume.

More explicitly, if the height period is $d$, the relaxed period lattice is generated by the transverse periods and $d v$ for an ordinary axis or $(d/2)v$ for a diagonal. This lattice is contained in $(n/4)\mathbb Z^4$. Its unmarked integral is at most $HZ_0$. To see this, read it in an ordinary axis and remove the closing shift using $|\operatorname{Tr}(U K^l)|\le\operatorname{Tr}K^l$ for the positive transfer. Repeat in the other ordinary axes. A period already made rectangular stays rectangular because its direction lies in the next transverse lattice. The successive lattice determinants stay unchanged and every coordinate remains a multiple of $n/4$. This also bounds $Z_1/Z_0$ by $H$.

Let $d_x$ denote the distance of the mark separation in height to the closest height period. For each fixed integer $k\ge1$, when $d_x$ exceeds a sufficiently large constant depending on $k$, we have
$$
                  |\Delta_v^k C(x)|\le C_k H d_x^{-k}.            \tag{5}
$$
Enclose both marks in blocks of the same bounded clock width $w$, with both free gaps $a,b'$ at least $c d_x$. Choose the widths to allow either site parity. The row kernels have absolute value dominated by a constant times $K^w$ pointwise. The shifts of the second block by $v$ change the free gaps to $a+j,b'-j$, leaving the transverse shift unchanged. In a simultaneous basis of the unmarked transfer and the closing shift, the difference multiplies the spectral factors $\lambda_l^a\lambda_m^{b'}$ by $(\lambda_l/\lambda_m-1)^k$. Zero eigenvalues drop out by the positive gaps.

For $u$ a positive integer of order $d_x$ below half of either gap and $u\ge2k$,
$$
            |t-1|^k\le C_k u^{-k}(t^u+t^{-u})\qquad(t>0).
$$
For $t\ge1$ keep the degree-$k$ term of $(1+(t-1))^u$, and otherwise apply the result to $1/t$. At each of the two new pairs of gaps apply Cauchy–Schwarz to the absolute matrix entries. Each squared factor has the form $\operatorname{Tr}(K^{a'}A K^{b''}A^*)$, or the reversed order for the other insertion. Kernel domination and positivity bound it by a constant times $\operatorname{Tr}K^{a+b'+2w}$. The closing phases have modulus one. This proves (5) with exactly the relaxed integral just estimated.

### Transverse translations

Put $r(x)=\max_l\operatorname{dist}(x_l,(n/2)\mathbb Z)$. For large $r$, if the $i$th coordinate has distance at least $r/2$, (5) applies along $e_i$, also to steps of two by the binomial identity. Otherwise take a maximizing coordinate $l$. Both $x_l+x_i$ and $x_l-x_i$ have distance at least $r/2$ to $(n/2)\mathbb Z$. The displacement $2e_i$ is the sum of $e_l+e_i$ and $-(e_l-e_i)$. Expand $\Delta_{v+w}=\Delta_v+\tau_v\Delta_w$ to power sixteen. At least eight differences are in one of these two diagonal directions. Expand the remaining differences as bounded sums of shifts. This gives a bound $C H(1+r)^{-8}$ by (5), enlarging the constant for bounded $r$. Negative steps only translate a difference and change its sign.

For the step $2e_+$ use the same identity with $2e_i,2e_j$ to power 32 and keep at least sixteen differences in one direction. There are at most $16(2R+1)^4$ classes with $r\le R$, by reduction modulo $(n/2)\mathbb Z^4$. Dyadic summation proves (4). No interpolation between lattice points is used.

## 3. Comparing the shifted and unshifted diagonal clocks

Write $A_{ik}$ for the average of the four $ik$ faces of the unit four-cell with given lower corner. Let $i,j,k$ be distinct and let $F=A_{ik}-A_{jk}$. It is even in each coordinate through the cell center and changes sign on exchanging $i,j$. Work on both tori of §2 in the clock of height $x_i+x_j$. Put $N=n/2$. On each height row define
$$
 B_m=n^{-3/2}\sum_{\substack{x\bmod\Lambda\\x_i+x_j=2m\bmod n}}
                         F(x),\qquad m\in\mathbb Z/N .
$$
Here $x$ denotes the lower cell corner. There are $n^3$ sites per such row. Translation by $e_+$ advances one row. On the ordinary torus the shift on closing the clock permutes the transverse sites, so the row sum is periodic even with that shift.

The elementary cell in row zero has heights zero through two and can be inserted in a single diagonal row. Each marked face uses only one of $i,j$, so it uses no unsplit face crossing a boundary wall. Reflection in height one interchanges and reverses $i,j$ and leaves the transverse center fixed. Thus the real marked row operator $A$ for $B_0$ satisfies $A^*=-A$. This follows by reversing that row, with the wall variables of A5 fixed. Its unmarked counterpart $K$ is positive. The closing shift in the ordinary cube is a translation by $n/2$ in the $e_-$ direction, denoted $U$, and commutes with $K$.

Use subscripts $0,1$ for the two geometries and write $h_l(m)$ for the integral of $B_0 B_m$ divided by $Z_0$. For $1\le m<N$ the unshifted numerator is $\operatorname{Tr}(A K^{m-1} A K^{N-m-1})$. The shifted numerator has $U$ on the closing gap. In a simultaneous eigenbasis of $K,U$, the first is a sum of negative squared moduli with nonnegative transfer weights, the second the same sum with phases. Consequently
$$
        |h_0(m)|\le-h_1(m),\qquad
        \sum_{m=1}^{N-1}[-h_1(m)]\le h_1(0).                     \tag{6}
$$
The second inequality is nonnegativity of the unshifted integral of $(\sum B_m)^2$. In particular we have made no diagonal reflection-positivity assumption on the shifted torus.

**The coincident row.** In the respective positive measures divided by $Z_0$, set
$$
       D_l=\|(\tau_{2e_+}-1)^{16}B_0\|_l^2 .
$$
Expanding the adjoint power gives a translated 32nd difference of the point covariance summed over one transverse layer. The two row normalization factors cancel the number of choices of the first point. Therefore $D_l\le C H$ by (4). On the other hand the spectral theorem for the row translation, or power-mean inequality in its finite Fourier expansion, gives
$$
       [2(h_l(0)-h_l(2))]^{16}\le D_l h_l(0)^{15}.               \tag{7}
$$
On the unshifted torus $h_1(2)\le0$, so $h_1(0)\le2^{-16}D_1$. On the original torus either $h_0(0)\le2|h_0(2)|\le2 h_1(0)$ or (7) gives $h_0(0)\le D_0$. This bounds both coincident rows by $C H$.

The second moment of the sum on the even layers is therefore at most $C n^4 H$ by (6), including the $n^{3/2}$ scaling per row. Translate by one ordinary tick for the odd layers and add using Cauchy–Schwarz. Since each face occurs with total coefficient one, we have
$$
  n^{-4}\operatorname{Var}\sum_x (W_{ik}(x)-W_{jk}(x))\le C H.     \tag{8}
$$
Any two of the six orientations are connected by at most two such exchanges.

## 4. A bound on all four-dimensional Fourier modes

Use the unitary four-dimensional Fourier transform of the centered face variables, with factor $n^{-2}$ and phases $e^{ip\cdot x}$. Write $X_\alpha(p)$ for the coefficient of orientation $\alpha$, based at its lower corner, and $s(p)=\max_i|\sin(p_i/2)|$. In this section the expectation is in the ordinary cube. We prove
$$
 \begin{aligned}
 \mathbb E |X_\alpha(p)|^2
     &\le C\min\{ f_n''+H, H/s(p)^2\},\\
 \mathbb E |X_\alpha(p)-X_\beta(p)|^2 &\le C H.                 \tag{9}
 \end{aligned}
$$
At zero the second entry of the minimum is understood as infinity.

For a raw face or a coordinate-even cell mark its Fourier variance is maximized at zero by the ordinary axial transfer, as in [the scalar estimate](WILSON_CELL_CURVATURE.md#2-why-the-zero-fourier-mode-suffices). For a face perpendicular to the clock use its cut insertion, and for a face containing the clock use its symmetric one-row insertion. At zero the sum of the six raw Fourier coefficients has squared norm $f_n''$. Equation (8) bounds the differences, giving the first entry of the minimum for every orientation. Likewise the difference of two **cell-averaged** orientations has Fourier variance at most $C H$ at every momentum.

For the remaining estimate, fix transverse momenta and vary one axial angle $p_i$. The Fourier variance $S(p_i)$ of a raw face has
$$
     S(p_i)\le\frac{2}{\sin^2(p_i/2)} S(\pi/2),\qquad p_i\ne0 .  \tag{10}
$$
Here is a derivation allowing a contact term. The transverse covariance at separations $m=1,\ldots,n-1$ is a positive mixture of $r^{m-1}+r^{n-1-m}$ with $0\le r\le1$. To see it, expand the positive axial transfer weights, pair the values at $m,n-m$ by reflection, and take the ratio of the smaller eigenvalue to the larger. The contact at zero separation is left free. Subtract the nonnegative Fourier variance at angle $\pi$ to cancel that contact. For $r<1$, each mixture term now contributes
$$
 \frac{2(1+\cos p_i)(1-r^n)(1-r^2)}
      {(1-2r\cos p_i+r^2)(1+r)^2}
$$
by summing the geometric series. At $r=1$ it contributes zero at every nonzero angle. Since $1-2r\cos p_i+r^2\ge(1+r^2)\sin^2(p_i/2)$, each difference is at most $2/\sin^2(p_i/2)$ times its value at $\pi/2$. Add back the contact-independent $S(\pi)$ to get (10). The angle $\pi/2$ is available because $4\mid n$.

At $\pi/2$ the first difference operator in (4) has Fourier multiplier of modulus $2^{16}$. Its absolute sum bound therefore gives $S(\pi/2)\le C H$ uniformly in the transverse momenta. Apply (10) in a maximizing axis. This proves the first line of (9).

Finally a cell average multiplies the raw coefficient by
$$
              a_\alpha(p)=\prod_{l\notin\alpha}\frac{1+e^{-ip_l}}{2} ,
$$
where the product is of the two factors $(1+e^{-ip_l})/2$. We have $|1-a_\alpha(p)|\le2s(p)$. Thus the error in replacing a raw coefficient by the cell coefficient has squared norm at most $C H$ by the first line of (9), including zero. Applying the cell difference bound proves the second line. This step keeps track of the different locations of the face centers.

## 5. Returning to the reflected row

Split $G=G_++G_-$ by reflection in the central time plane of the row. The signs give $U(G)=U(G_+)+U(G_-)$. For a definite sign the ordinary correlation at separation $j=1,\ldots,n-1$ equals the signed reflected heat pairing $\pm\int e^{-(j-1)E}d\nu_{G_\pm}$. This follows by reversal of the row operator, including conjugation in the first slot. Since the sum of the heat factors is at least $1/h_\theta$ on $E\le\theta$, variance positivity gives
$$
 \nu_{G_-}(E\le\theta)\le h_\theta U(G_-),\qquad
 \nu_{G_+}(E\le\theta)\le h_\theta n^{-1}
       \mathbb E\left|\sum_{j=0}^{n-1}\tau_j G\right|^2 .         \tag{11}
$$
The odd part sums to zero around the circle, since it consists of differences of the two spatial boundary faces. In the even inequality the equal-time variance has been dropped from the upper bound on the sum of the separated correlations.

Under the sum over time each pair of spatial weights at the two boundaries combines into one. Denote these three combined weights and the three temporal ones by $c_\alpha(x)$. Their sum is $S(x)$ and $\sum |c|^2\le2\sum|w|^2$. In spatial unitary Fourier variables the rightmost variance divided by $n$ is a sum over spatial momenta of
$$
           \mathbb E\left|\sum_\alpha
                      \widehat c_\alpha(\mathbf p) X_\alpha(0,\mathbf p)\right|^2 ,
$$
up to reversing the sign of the argument of the coefficients. This uses translation orthogonality and the factor $n^{-1/2}$ from averaging the time coordinate. Subtract one fixed orientation from every $X_\alpha$ and then add it back multiplied by $\widehat S$. Equation (9), Cauchy–Schwarz over six species and Parseval give
$$
 n^{-1}\mathbb E\left|\sum_j\tau_j G\right|^2
       \le C\left(H\sum |w|^2+ f_n''\sum |S|^2\right).
$$
The reflected spectral projection obeys the triangle inequality on amplitudes. Combining with (11) proves (2). One may also keep the smaller of $f_n''+H$ and $H/s(\mathbf p)^2$ on the term $|\widehat S(\mathbf p)|^2$ before summing.

Thus two independent restrictions apply to a possible surviving linear signal at fixed $P$. The [mixed-difference bound](WILSON_PLAQUETTE_COLLECTIVE.md) restricts the momenta. The present argument leaves only one scalar combination per such momentum. The [prescribed curvature calculation](WILSON_VACUUM_LEADING.md) supplies the scalar estimate under its source assumptions. Nonlinear functions of a whole cut are outside this argument. The [finite tests](scripts/wilson_orientation_curvature.py) and [Lean file](UnifiedTheory/Audit/WilsonOrientationCurvature.lean) cover discrete identities and inequalities. The transfer and limit arguments are analytical.
