# A finite momentum window for collective Wilson plaquettes

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Cell curvature](WILSON_CELL_CURVATURE.md) · [Continuum momentum estimate](WILSON_MOMENTUM_UPPER.md) · [Checks](scripts/wilson_plaquette_collective.py) · [Record](data/wilson_plaquette_collective.json)

On a periodic Wilson four-cube the only plaquette sums that can keep a fixed fraction of their ordinary variance at bounded physical energy are concentrated, in the sense below, near zero lattice momentum. Under the one-reference partition bound, at most $O((\log n)^3)$ independent directions in the full spatial coefficient space can do so, in the sense of singular values. This holds at the prescribed coefficient, with no integration in the coupling or heat-capacity estimate. The spatially constant mode requires a separate argument. [The full covariance limit](WILSON_PLAQUETTE_LIMIT.md) covers it under the additional prescribed susceptibility estimates.

## 1. The pointwise inequality

Use the original homogeneous isotropic $SU(2)$ Wilson measure of lattice side $n\in4\mathbb N$, $n\ge64$, with plaquette weight $e^{-b(1-W_p)}$, $b\ge1$, and $W_p$ the real fundamental half trace. Use probability Haar. Let $Z$ be its partition function and define
$$
             R_n=\frac{Z(n/4,2n,n,n)^2}{Z(n,n,n,n)}.              \tag{1}
$$
All boxes use **the same $b$**. The volumes in the ratio match. Multiplying each partition by a common bulk exponential per site leaves (1) unchanged.

Let $G$ be a centered linear combination, with arbitrary complex coefficients, of distinct plaquette half traces on a spatial cut. One may instead take all plaquettes of an entire one-tick row, including both boundary cuts and all temporal faces between them. Write $r=0,1$ in the respective cases. Label the distinct plaquette types in the chosen support by $\alpha$ and their spatial locations by $\mathbf x$. There are at most nine types. Write $w_\alpha(\mathbf x)$ for the coefficients. Combined cell readings use their resulting plaquette coefficients.

For the spatial characters $\mathbf p\in(2\pi/n)(\mathbb Z/n)^3$, let
$$
   s(\mathbf p)=\max_j|\sin(p_j/2)|,\qquad
   \widehat w_\alpha(\mathbf p)=n^{-3/2}
                  \sum_{\mathbf x} w_\alpha(\mathbf x)e^{i\mathbf p\cdot\mathbf x}.
$$
Use signed **tick** energies in the periodic transfer, with the positive measure $\nu_G$ at touching reflected rows as specified in §2. A static contribution and negative transitions are included in the band $E\le\theta$. Write $U(G)=\mathbb E|G|^2$ in the ordinary law.

If every nonzero coefficient in spatial Fourier space satisfies $s(\mathbf p)\ge q$, $0\le q\le1$, then for every $\theta\ge0$,
$$
 \boxed{\displaystyle
     \nu_G(E\le\theta)
       \le \min\!\left(1,C b^2 n^4 R_n e^{n\theta-nq/4096}\right)U(G).}       \tag{2}
$$
This is a finite-regulator bound for every $b$ in the stated range. The only partition-function cost is (1). In particular it applies to a label right at the Nyquist frequency $\pi$, to momenta on the coordinate planes, and to a fully symmetric scalar four-cell. No reflection sign of the reading is required.

For general coefficients let $G_<,G_\ge$ be their Fourier restrictions to $s<q$ and $s\ge q$. Then
$$
         \nu_G(E\le\theta)\le U(G_<)
                   + C b^2 n^4 R_n e^{n\theta-nq/4096} U(G_\ge).      \tag{3}
$$
Both norms and band weights split orthogonally by translation invariance. These estimates are for the periodic four-torus, including its thermal normalization. They do not assert a vacuum projection estimate after taking infinite time on an unrelated spatial box.

## 2. The positive mixed difference

Let $K$ be the ordinary time transfer including the spatial half weights, with Gauss projection on physical cut functions. It has positive eigenvalues $\lambda_a$ on the physical space. Indeed in temporal gauge the kinetic product has strictly positive character multipliers, the magnetic weights are strictly positive, and averaging site gauges is the invariant projection. Write $J_F$ for multiplication by a spatial mark if $r=0$, or the ordinary one-tick kernel with mark $F$ inserted in the row integral if $r=1$. Reversing the clock and conjugating the mark gives $J_F^*$. For an integer free gap $0\le j\le n-2r$ use
$$
 C_F(j,\mathbf x)
 =\frac{\operatorname{Tr}(J_F^* K^j J_{\tau_{\mathbf x}F} K^{n-2r-j})}
          {\operatorname{Tr}K^n}
 =\int e^{-jE+i\mathbf p\cdot\mathbf x}\,d\nu_F(E,\mathbf p).
$$
The two marks have starting times separated by $j+r$. In a simultaneous translation and transfer basis the weights are $|(J_F)_{ab}|^2\lambda_b^{n-2r}/Z$, with $E=-\log(\lambda_a/\lambda_b)$ and $\mathbf p$ the difference of the two translation characters in the convention above. The weights are positive. At $j=0$, ordinary Cauchy–Schwarz gives $\nu_F(\mathbb R\times\mathbb T^3)\le U(F)$, with equality for a cut mark. The same expansion gives all the band forms on the coefficient space.

For now $F$ is one centered plaquette mark. It is bounded by two. Fix a spatial axis $e$ and put $T=n/2-r$. For small integers $i,j$ consider
$$
            C(i,j)=C_F(T+i+j,(i-j)e).
$$
Let $\Delta_i,\Delta_j$ be the forward differences in these indices. For $1\le m\le n/2048$,
$$
 \begin{aligned}
  \Delta_i^m\Delta_j^m C(0,0)
   &=\int e^{-T E}|1-e^{-E+ip_e}|^{2m}\,d\nu_F\\
   &\ge e^{-(T+m)\theta}(2q)^{2m}
               \nu_F(E\le\theta,\ |\sin(p_e/2)|\ge q).            \tag{4}
 \end{aligned}
$$
Here $|1-e^{-E+ip_e}|^2=(1-e^{-E})^2+4e^{-E}\sin^2(p_e/2)$. Using **both diagonal differences** produces this nonnegative multiplier and retains the frequency $\pi$. A spatial difference of step two would vanish at that frequency.

## 3. Separate derivative bounds in the two diagonal clocks

We give the finite geometry behind the [diagonal transfer (A4)–(A5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md) and the [two-block estimate (K893)–(K894)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_locality.md). For $d_\pm=(1,\pm1)$ in the chosen time-space plane take height $h=x_0+x_e$. Keep transverse links on the height walls. A plaquette in the plane has two paths $u,v$ between its middle-height vertices. Orient them along the same chord, so the half trace is $u\cdot v$. With a standard four-dimensional Gaussian $A$,
$$
             e^{-b(1-u\cdot v)}
             =\mathbb E e^{\sqrt b A\cdot u-b}e^{\sqrt b A\cdot v-b}.
$$
Keep $A$ on the middle wall. All other plaquettes lie in a strip or on a wall. Split wall weights in halves and integrate connecting links. Reflection in a wall exchanges the two consecutive positive strip kernels as adjoints, fixing the chord direction. Identifying walls two heights apart by $d_+$ gives a positive semidefinite operator $D$ with nonnegative kernel. The strip kernels are Hilbert–Schmidt at fixed regulator by the Gaussian integrability of exponentials of linear growth. Reflection of the spatial coordinate gives the other clock.

The planar periods can be generated by $n d_-$ and $(n/2)(d_++d_-)$. Thus $Z(n,n,n,n)=\operatorname{Tr}(U D^{n/2})$ with a unitary closing shift $U$ by $n/2$ transverse diagonal steps. The shift cannot be dropped in an equality. At the shorter **unshifted** period $n/4$ the generators $(n/4)d_+$ and $n d_-$ can instead be taken as $(n/4,n/4)$ and $(0,-2n)$. Ordinary transfer positivity bounds the trace by dropping that ordinary shift. Hence
$$
   Z(n,n,n,n)\le (\operatorname{Tr}D^{n/4})^2,\qquad
            \operatorname{Tr}D^{n/4}\le Z(n/4,2n,n,n),\qquad R_n\ge1 .
$$

In the $+$ clock the two mark origins have height difference $n/2+2i$ independent of $j$. Put each mark in a block from four heights below to four heights above its origin. Each uses four diagonal transfer steps, enclosing all links even for the reflected row, and its kernel is bounded pointwise in modulus by $2D^4$ by the positive strip integral. For fixed integer $j$ changing $i$ moves a block by whole $d_+$ steps. Its transverse position is fixed, and the free gaps are $n/4-4+i$ and $n/4-4-i$. Work on an unrolled period with the seam outside the blocks. In the $-$ clock the roles of $i,j$ interchange.

Continue the varying index by complex powers in these two gaps. For each fixed integer index of magnitude at most $n/16$ the continuation in the other index is bounded by $4R_n$ on the disks of radius $n/16$ about every real point of magnitude at most $n/16$. Indeed the real gaps stay positive. They sum to $G_0=n/2-8\ge n/4$. Trace Hölder with exponents $G_0$ divided by each real gap, and operator norms for the marked blocks and shift, bounds the unnormalized trace by
$$
          4\|D\|^8\operatorname{Tr}D^{G_0}
                         \le 4(\operatorname{Tr}D^{n/4})^2 .
$$
This also justifies holomorphy by spectral approximation inside the strip. In particular pure differences of order $l$ over an integer interval inside $[-n/16,n/16]$ are bounded by
$$
                    4 R_n\,l!\,(16/n)^l                         \tag{5}
$$
by Cauchy's estimate and integration of the $l$th derivative over $l$ unit intervals. No joint analytic continuation on a two-dimensional lattice is being assumed.

## 4. A finite Fourier estimate turning pure differences into mixed ones

Fix $m$ as in (4). Let $h=\lfloor n/(512m)\rfloor$, so $h\ge4$. On the integer line set
$$
   \chi=1_{[-\lfloor n/64\rfloor,\lfloor n/64\rfloor]}
         * B_h^{*2m},\qquad
   B_h=(2h+1)^{-1}1_{[-h,h]}.
$$
The cutoff is in $[0,1]$, equals one on $[-m,m]$, and vanishes outside $[-5n/256,5n/256]$. Up to order $2m$,
$$
          \|\Delta^l\chi\|_\infty\le (2/(2h+1))^l
                                               \le (1024m/n)^l ,
$$
by putting each difference on a new box and using its $\ell^1$ norm. Set $H(i,j)=\chi(i)\chi(j)C(i,j)$ on the support and zero elsewhere on an $n$ by $n$ periodic array. Every pure difference stencil meeting the support lies within the domain of (5), since $5n/256+2m<n/16$. The finite difference product rule, which translates factors inside this stencil, gives
$$
 \|\Delta_i^{2m}H\|_\infty,\ \|\Delta_j^{2m}H\|_\infty
   \le4R_n\sum_{l=0}^{2m}{2m\choose l}
          (1024m/n)^{2m-l}(32m/n)^l
   \le4R_n(2048m/n)^{2m}.
$$
For every pair of discrete Fourier frequencies, the modulus of the mixed multiplier is at most the arithmetic mean of the two pure multiplier moduli. Parseval with counting norm and the bound of a single entry by the full norm now give
$$
   |\Delta_i^m\Delta_j^m C(0,0)|
   =|\Delta_i^m\Delta_j^m H(0,0)|
                         \le 4nR_n(2048m/n)^{2m}.                  \tag{6}
$$
This step doubles the useful exponent from the pure analytic estimate without requiring the two diagonal motions to share one transfer representation.

If $nq\ge8192$ choose $m=\lfloor nq/4096\rfloor$. The ratio $2048m/(2nq)$ is at most $1/4$, and $2m\log4\ge nq/4096$. Combine (4) and (6), and take the union over the three axes. For $nq<8192$ use the ordinary norm bound by four. In both cases,
$$
             \nu_F(E\le\theta,\ s(\mathbf p)\ge q)
                  \le C n R_n e^{n\theta-nq/4096}.                 \tag{7}
$$
This uses only the single centered mark, without any mesh-dependent smearing.

## 5. Arbitrary coefficients and the remaining subspace

For a single type $\alpha$, the spatial sum multiplies the matrix element of the centered mark by $n^{3/2}\widehat w_\alpha(\mathbf p)$. For multiple types use Cauchy–Schwarz over the at most nine contributions. Equation (7) and $\sup|\widehat w_\alpha|^2\le\sum_{\mathbf x}|w_\alpha(\mathbf x)|^2$ give
$$
        \nu_G(E\le\theta)
           \le C n^4 R_n e^{n\theta-nq/4096}
                  \sum_{\alpha,\mathbf x}|w_\alpha(\mathbf x)|^2 .
$$
To obtain (2) use the [ordinary variance inequality for distinct Wilson plaquettes](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance). Its bound $U(G)\ge c b^{-2}\sum|w|^2$ is pointwise in $b$. Briefly, a bounded coloring makes pairs of opposite selected edges conditionally independent across faces of each color. Conditional variation of the two edges on tangent hemispheres of radius $b^{-1/2}$ isolates the unique bilinear face after centering separately in both variables. The tangent spaces intersect in dimension at least two, so each selected pair contributes at least $c b^{-2}|w|^2$. The density comparison has absolute cost by the Wilson Hessian bound. This is the variance part alone of that argument.

For clarity, an explicit partition hypothesis suffices for the physical conclusion. Take $n=P/a$ at fixed sufficiently large physical side $P$, $4\mid n$, $b=O(\log n)$, and assume $R_n=O_P(1)$. The [one-reference excess assumption (A6)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) implies this when $P/4$ exceeds the reference length. Indeed the per-site pressure decreases in each period by the positive transfer power sums, is at least the bulk pressure, and on the reference cube exceeds it by $O(a^4)$. Thus the bulk-subtracted numerator has bounded logarithm and the bulk-subtracted denominator is at least one. The finite formula (2) remains available if only a larger bound on $R_n$ is known.

At $\theta=aE_*$ for fixed $E_*$ and $q=4096(M+6)\log(n)/n$, (2) gives an upper bound $O_{P,E_*,M}(n^{-M})$ for every fixed $M>0$ on the high-momentum subspace. There are $O_M((\log n)^3)$ remaining Fourier labels, since $|\sin(p_j/2)|\ge |p_j|/\pi$ on the principal interval. By the min-max principle, on the ordinary variance space the positive band form has at most $O_M((\log n)^3)$ eigenvalues larger than the displayed upper bound. This counts directions in the plaquette source space. The dimension of the full transfer band need not satisfy this estimate. In a mixed source, nonvanishing relative weight forces a nonvanishing fraction of the ordinary variance into the remaining labels by (3).

The low labels include every fixed physical momentum at fixed physical volume. No bound here rules out a signal in the fully symmetric constant mode. The result locates a possible collective response at the prescribed $b$ but leaves the physical mass gap open.

## 6. A loss that holds even at zero momentum

One conclusion independent of (1) and of any partition bound holds for all spatial coefficients, including a constant. At one free tick the reflected and original rows are disjoint. Let $B_0$ be the clock-reversed $G$ on the first row and $B_1$ the forward $G$ on the second. Their ordinary norms agree, and the two sets of plaquette labels are disjoint. Apply the same lower variance inequality to their difference, which uses squared coefficient sum $2\sum |w|^2$. This gives
$$
  U(G)-C_G(1,0)=\tfrac12\mathbb E|B_0-B_1|^2
                  \ge c b^{-2}\sum_{\alpha,\mathbf x}|w_\alpha(\mathbf x)|^2.
$$
The correlation is real and nonnegative by §2. Its integral on the signed band has multiplier at least $e^{-\theta}$, so
$$
  \boxed{\displaystyle
   \nu_G(E\le\theta)\le e^\theta\left[
     U(G)-c b^{-2}\sum_{\alpha,\mathbf x}|w_\alpha(\mathbf x)|^2\right].}
$$
If $U(G)\le C_0 b^{-2}\sum|w|^2$ this excludes a fixed positive fraction of the ordinary variance from the band for $\theta\to0$. The estimate also passes to the stationary vacuum for spatial-cut sums by first sending the time period to infinity in the variance and one-step correlation at fixed spatial geometry. It does not give an all-coefficient upper bound on $U(G)$ or exclude the rest of the response.

The [finite checks](scripts/wilson_plaquette_collective.py) test the gap geometry, the cutoff and Fourier estimate, and the positive mixed multiplier including negative energies and Nyquist modes. They do not verify the partition assumption or compute a Wilson spectrum.
