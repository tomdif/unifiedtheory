# Excluding low-energy Wilson signals at specified spatial momentum

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Three-cut test](WILSON_REFLECTED_INCREMENT.md) · [Explicit band constants](WILSON_BAND_UPPER.md) · [Difference test](WILSON_SIGNAL_THRESHOLD.md) · [Finite checks](scripts/wilson_momentum_upper.py) · [Lean](UnifiedTheory/Audit/WilsonMomentumUpper.lean)

This is an exponential upper bound on a part of the **actual local** Wilson spectrum. It uses the one-reference pressure hypothesis and two positive diagonal transfers. It does not assume a relativistic spectral condition, continuum rotations, clustering or a mass gap.

## 1. What the bound excludes

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson law on a cube of $s=PD\in4\mathbb N$ ticks, with $D$ ticks per physical unit. Take the mesh limit first at each fixed $P$. Use [the one-reference bound A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) at the actual coefficients, uniformly in this order of limits. All auxiliary boxes at that cutoff and reference keep the same coefficient.

Take an arbitrary real reading $|F|\le1$ supported at positive times through $w$ and in a spatial box of radius $w\ge1$. The reading can change at each cutoff and volume. It can use the whole slab within this box. For the time reflection $\theta$ about zero write
$$
 \mathbb E[(\theta F)\tau_{(T,\mathbf x)}F]
       =\int e^{-TE+i\mathbf p\cdot\mathbf x}\,d\nu_F(E,\mathbf p).
$$
For strictly positive gaps this uses a positive cut-off measure $\nu_F$ of total mass at most one. Use the transfer expansion of [D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md) in a simultaneous eigenbasis for the three spatial translations. The weights are absolute squares times the Boltzmann factors at zero gap. The energies are signed differences in physical units. Each momentum is the difference character represented in $[-\pi D,\pi D)$, with step $2\pi/P$. Zero transfer eigenvalues can be omitted across positive gaps. For the first derivation keep every vertex of the reading strictly above time zero. A mark touching the reflection plane can be shifted one tick inward. On finite energies this multiplies the zero-gap weights by $e^{-2E/D}$, so for $E\le v$ the original mass is bounded by $e^{2v/D}$ times that of the shifted mark. This transfers the estimate back to the original boundary convention. A contact term at $E=+\infty$ can be retained at zero gap as in [the band proof](WILSON_BAND_UPPER.md). The estimate concerns the pairing, with no uniform bound on unweighted level counts.

For $0\le v<k$ fixed define
$$
 g(\alpha)=\frac1\pi\operatorname{arsinh}(\sin\pi\alpha),\qquad
 \Phi(k,v)=\max_{0\le\alpha\le1/2}\{k g(\alpha)-v\alpha\}.
$$
Then for all sufficiently large $P$,
$$
 \boxed{\displaystyle
 \limsup_D\sup_F\nu_F\{E\le v,\ \|\mathbf p\|_\infty\ge k\}
       \le 12\exp[-P\Phi(k,v)+C_w k\log P].}                     \tag{1}
$$
The reference constants are implicit in $C_w$. In particular $\Phi(k,v)>0$, since $g'(0)=1$. No loss of a fixed factor in $v/k$ is needed. With $r=v/k$ the maximizer is
$$
 \alpha_*=\frac1\pi\arccos\!\left(\frac{\sqrt2\,r}{\sqrt{1+r^2}}\right).
$$
Indeed $g'(\alpha)=\cos(\pi\alpha)/\sqrt{1+\sin^2(\pi\alpha)}$ decreases from one to zero. The expression in (1) also works when $v/k$ is fixed and $k$ decreases with $P$, with the same geometric threshold on $P$. For $k=K/q$ and $v=V/q$, $0\le V<K$, the leading exponent is $-(P/q)\Phi(K,V)$. One may allow the patch size to grow if $(1+w)\log P=o(P)$, replacing $C_w$ by $C(1+w)$.

Every limiting local measure is therefore supported in $E\ge\|\mathbf p\|_\infty$. This rules out a persistent low-energy signal at any fixed nonzero spatial momentum **below that threshold**. It allows excitations with both momentum and energy tending to zero. Section 5 estimates the weight that can remain in this last region.

## 2. Two diagonal motions and the joint domain of continuation

Fix a spatial coordinate $x$. Use $b=16(w+R+1)$ with $R\ge1$ larger than the reference threshold. Here $b$ is a geometric length, independent of the bare coefficient. For the displacement of the second mark write
$$
          (T,x)=(z_++z_-,z_+-z_-).
$$
Allow each $z_\pm$ to range over the strip $b<\Re z_\pm<P/2-b$ when the other is real. First work at fixed $P$ and on the tick grid.

**Separate strips.** Use [A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md) and [K893–894](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_locality.md). In the $+$ reading the two center heights differ by $2z_+$ modulo $P$, independently of $z_-$. There are two marks with height radii at most $2w$ up to rounding. Enclose them in even-height blocks with fixed padding. Varying $z_+$ varies the two free diagonal gaps by opposite amounts with positive real parts throughout the strip. The transverse shift and each internal insertion remain fixed. The closing shift is unitary. The total free time in two-height steps is at least $s/4$ for large $P$, also for growing $w=o(P)$. Interchange the diagonals for the other reading. The common bound is
$$
 M_P\le \exp(C(1+P^3)).
$$
Indeed K894 costs at most the square of the bulk-normalized unshifted trace at $s/4$. Dropping the shift in the ordinary reading in K893 puts this on comparable rectangular sides. Use [D58](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/tiles.md) and monotonicity from a smaller cube. The unmarked denominator in bulk units is at least one.

At fixed $P$ this suffices to extract a common continuous limit on all compact subsets of the real product by the separate Cauchy bounds and interpolation. At each fixed value of one real argument, take grid approximants and a normal family in the other argument. Uniqueness on the real interval gives separate holomorphy with the same bound. The two parity classes needed to obtain *every* spatial tick are treated below.

**Continuation from the two strips.** Map either strip to $|\Im \xi|<\pi/2$ by
$$
 \xi=\Xi(z)=\log\tan\left(\frac{\pi(z-b)}{P-4b}\right).
$$
The tangent sends the vertical strip to the right half-plane and the real interval to the positive real axis. Write $f(\xi,\eta)$ for the transformed data. They extend jointly to
$$
                      |\Im\xi|+|\Im\eta|<\pi/2 .                  \tag{2}
$$
Here is a quantitative verification. On the real plane multiply by $\exp(-\xi^2-\eta^2)$. In its Fourier transform with angular frequencies $(u,v')$ shift the contour in just the coordinate of larger absolute frequency, in the decaying direction. Each such shift is allowed for any amount less than $\pi/2$. The Gaussian bounds the integral on these contours by $C M_P$ uniformly. Taking the limit in the bound gives
$$
                 C M_P e^{-(\pi/2)\max(|u|,|v'|)} .
$$
Fourier inversion converges normally in (2). On a subdomain with margin $\delta>0$ it costs at most $C M_P\delta^{-2}$ before undoing the Gaussian. Thus for $|\Re\xi|+|\Re\eta|\le C\log P$ and $\delta\ge c/P$ the log cost stays $O(1+P^3)$. Using both separate bounds before Fourier inversion is what permits the slope one at the origin in (1).

## 3. From a finite strip to a bounded exponential moment

Set $T=\alpha P$ for fixed $0<\alpha\le1/2$ and put $N=P-4b$. For fixed $P$ use the nearest tick to $T$ at cutoff. For $|\Re x|\le b$ define
$$
 h_0=\frac N\pi\operatorname{arsinh}
                  \left(\sin\frac{\pi(T-3b)}{N}\right),
                  \qquad h_1=h_0-1 .
$$
Take $P$ sufficiently large that $T>3b$ and $h_1>0$. At $z_\pm=(T\pm x)/2$ we have
$$
 |\Im\Xi(z_\pm)|=
 \arctan\!\left(
    \frac{\sinh(\pi|\Im x|/N)}
         {\sin(\pi(T\pm\Re x-2b)/N)}
          \right).
$$
Both denominators are at least $\sin(\pi(T-3b)/N)$ since $T\le P/2$. At $|\Im x|\le h_1$ the numerator is smaller by at least $\pi/N$. Both angles are consequently below $\pi/4$ with margin at least $c/P$. The real parts of the strip coordinates are $O(\log P)$ from the same tangent formula. By (2) the resulting function $G_T(x)$ on this rectangle has log modulus at most $C(1+P^3)$.

**Ordinary transfer on the vertical edges.** For real shifts in an open neighborhood of $x=b$ the two spatial projections are disjoint. The ordinary transfer in the $x$ direction gives a holomorphic function of the free gaps, of limiting modulus at most one for all imaginary parts on this vertical edge. Here are normalization details. At fixed $P$ choose an even integer $m$ so $P/m$ is between $b/3$ and $2b/3$. Put each mark in a centered row of $\ell=\lfloor s/m\rfloor$ ticks. Each marked operator $J$ is dominated pointwise by the unmarked $K^\ell$ in this direction. Thus $\operatorname{Tr}(JJ^*)^{m/2}\le\operatorname{Tr}K^{m\ell}$, where the left trace is of the power. Use Schatten exponent $m$ for each mark and exponents proportional to the inverses of the two real gap lengths, whose total is $s-2\ell$. Imaginary powers on the positive support are contractions. This bounds the modulus by
$$
 \frac{(\operatorname{Tr}K^{m\ell})^{2/m}
       (\operatorname{Tr}K^{(s-2\ell)/(1-2/m)})^{1-2/m}}
       {\operatorname{Tr}K^s}.
$$
The clocks differ from $s$ by boundedly many ticks at fixed $P$. The convexity argument of [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md) makes the ratio tend to one. Use the other ordering at $-b$. The ordinary continuations agree with (2) on the edges by equality on real intervals and analytic uniqueness. The strict margins allow a neighborhood of either edge.

**All tick parities.** The real translations from the two integer diagonal displacements initially cover the spatial ticks with the same parity as the time tick. For the other parity, shift the second mark by one time tick before doing the same construction, using the remaining, opposite-parity time displacement in the two diagonals. The support slack absorbs the extra tick. For either choice the total real time displacement is the same prescribed tick. The ordinary spatial transfer just used supplies one interpolation for both spatial parities near $b$, since only the separation between the two spatial rows changes there. Hence both limits coincide on the entire rectangle. In particular there is convergence to the same real function along **any** sequence of spatial ticks approaching a point inside the real interval.

The large intermediate factor can now be removed. Apply the maximum principle for $\log |G_T|$ on this rectangle with harmonic majorant
$$
 C\sqrt2(1+P^3)
 \cos\!\left(\frac{\pi\Re x}{4b}\right)
 \frac{\cosh(\pi\Im x/(4b))}{\cosh(\pi h_1/(4b))}.
$$
It dominates the top and bottom and is nonnegative on the sides. With $h=h_1-16b\log P$ we obtain
$$
            |G_T(\pm i y)|\le 2\quad(0\le y\le h),\qquad
            h\ge P g(\alpha)-C b\log P.                          \tag{3}
$$
The last comparison uses the Lipschitz bounds on $\sin$ and $\operatorname{arsinh}$. We use (3) only when $h>0$.

## 4. From complex shifts to a spectral upper bound

For clarity, the positive measure cannot simply be evaluated at a complex shift before taking the mesh limit. On one axis let $\omega_D$ be the momentum marginal of $e^{-T_D E}\nu_F$ at the actual rounded time $T_D$. Its total mass is at most one by boundedness. Its Fourier transform at real ticks converges locally near zero to $G_T$ along the extraction just made.

These measures are tight at fixed $P$. Indeed average $1-\cos(px)$ on ticks $x=j/D$, $0\le j\le\lfloor D\delta\rfloor$. For $K\le|p|\le\pi D$, the absolute mean of the complex phases is at most $\pi/(K\delta)$ by the finite geometric sum and the chord inequality. For $K\delta\ge2\pi$ the average difference is at least $1/2$. Its integral becomes arbitrarily small by continuity at zero, first choosing small $\delta$ and then fine mesh. This uses all ticks. Keeping only the even ticks would leave a possible alias at the cutoff edge.

Take a weak limit $\omega$. Its Fourier transform agrees with $G_T$ near zero. Each even moment equals $(-1)^n G_T^{(2n)}(0)$. For instance integrate
$(2-2\cos(pu))^n/u^{2n}$ and use the centered finite difference of the analytic function. Fatou first proves finiteness, then domination by $|p|^{2n}$ gives equality. The Taylor series at zero of the even part, evaluated at an imaginary argument, now has nonnegative coefficients. Its radius is at least $h$. To verify this last point, if the radius were $r<h$, the even part would be analytic near the positive real point $r$ in the variable $y$ by (3). All its derivatives there would be the monotone limits of the series derivatives from below. Expanding at $r$ and interchanging the nonnegative sums at $r+\varepsilon$ for small $\varepsilon>0$ would converge beyond the alleged radius. Hence by monotone convergence
$$
 \int\cosh(hp)\,d\omega(p)
      =\tfrac12(G_T(ih)+G_T(-ih))\le2 .
$$
This gives $\omega\{|p|\ge k\}\le4e^{-hk}$. The set is closed, so the same upper bound holds for the upper mesh limit along this extraction. Use a further extraction of any sequence approaching the upper limit, including nearly maximizing readings. The arguments apply to all three axes simultaneously. On $E\le v$ the real-clock weight is at least $e^{-T_Dv}$. We obtain
$$
 \limsup_D\sup_F\nu_F\{E\le v,\ \|\mathbf p\|_\infty\ge k\}
                     \le 12 e^{Tv-hk}.
$$
Taking $\alpha=\alpha_*$ and using (3) proves (1). For strictly negative differences without a momentum restriction, $c_F(T)\le1$ directly gives $\nu_F(E\le-\epsilon)\le e^{-T\epsilon}$ for each available real $T$. These two estimates imply the claimed support by a countable exhaustion of open regions with strict slack.

## 5. How much weight can remain near zero momentum?

The preceding argument supplies a lower cutoff on energy at fixed nonzero momentum. A different bound prevents positive-energy weight from concentrating on a spatial set of zero Lebesgue volume, including the point $\mathbf p=0$. We give the details since neither one of these two statements alone controls a whole shrinking cube.

The [second proof](WILSON_BAND_UPPER.md) obtains (4) from §§1–4 alone, with explicit constants and ordinary second moments. For the following independent comparison use the additional [small-box interpolation input N30–31](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/nuclear/translation.md) and the spatial units of [N35–39](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/nuclear/fourth.md). Thus $P$ is an integer in these units, and translations by one such unit use an integer multiple of four original ticks. Fix the support $w$. The conclusion holds on these compatible extractions. The following bounds are for every limiting measure $\nu$ of the above pairings, with constants uniform in all readings of this size. For each fixed $V>0$ and Borel set $A\subset\mathbb R^3$ one has
$$
 \boxed{\displaystyle
     \int_{0<E\le V,\ \mathbf p\in A} E\,d\nu
                 \le C_{w,V}\,|A|.}                               \tag{4}
$$
The volume $|A|$ is three-dimensional Lebesgue measure. In particular, for $0<v\le V$ and measurable $A$,
$$
 \nu\{0<E\le v,\ \mathbf p\in A\}
 \le C_{w,V}\!\int_{A\cap[-v,v]^3}\frac{d^3p}{\|\mathbf p\|_\infty}
 \le C'_{w,V}\min\{v^2,|A|^{2/3}\}.                              \tag{5}
$$
This supplies a quantitative upper bound at **all** small momenta. It is an estimate on the projection to momentum space. It permits a measure singular in energy at fixed momentum.

**Proof of (4).** The per-character estimate N39 applies to real readings in the box split into their sixteen center-reflection parities. We spell out the passage from that estimate to the original signed-difference measure. Center the box at the origin, enlarging it to include the reflected support. In the notation of N35 let $H$ be fixed above the separation threshold, $d=H+2$, $\beta=(2d+1)/(2d+3)$ and $u=e^{-E}$. The positive time expansion for a parity piece has weight
$u^{T-H}+u^{P-H-T}$ against the absolute energy-difference measure. The summable spatial kernel of N37 combines the three times $d,d+1,d+2$ with coefficients $(1,-(1+\beta),\beta)$. Evenness in time and cancellation of the constant and quadratic Taylor coefficients give its spatial decay $O((1+|\mathbf x|)^{-4})$. Its nonnegative multiplier satisfies
$$
 u^{d-H}(1-u)[(1-\beta u)-u^{P-2d-2}(u-\beta)]
    \ \ge\ (1-\beta)u^{d-H}(1-u)(1-u^{P-2d-2}).
$$
For $\varepsilon<E<V+1$ and $P$ sufficiently large depending on $\varepsilon$, the right side is at least $c_{w,V} E$, with the constant independent of $\varepsilon$. Fourier inversion of the summable kernel bounds the integral of this multiplier by $C_w/P^3$ at **each** character of spatial unit translations.

More explicitly, at positive differences this absolute-difference coefficient comes from the ordered energy pairs with forward exponential, weighted at $H$. The reversed order gives the second exponential. For definite parity under time reversal the two insertion matrices are transposes up to sign, and the spatial reversals symmetrize the difference momentum. Thus the ordered positive part at $H$ is controlled without any cancellation of negative differences. Restore the original reading by the inequality $|\sum_{i=1}^{16}a_i|^2\le16\sum_i|a_i|^2$ on each transfer matrix element with the same padded box. Undo the weighting at $H$ by at most $e^{H(V+1)}$. These steps can be taken before extraction by using continuous test functions of $E$ supported inside the indicated interval. This avoids a boundary-atom assumption.

A character at unit translations groups full momenta congruent modulo $2\pi$ in each coordinate. Positivity bounds every member of the group by the same estimate. Therefore each *full* momentum has energy-weighted mass at most $C_{w,V}/P^3$ on the indicated interval in the mesh limit. On compact sets we can sum this bound against any continuous nonnegative spatial test and use the Riemann sums with step $2\pi/P$. The ordered limit is bounded by a constant times its Lebesgue integral. Exhaust $(0,V]$ with energy tests supported inside $(0,V+1)$, letting $\varepsilon$ decrease after the volume limit. This proves (4).

By (1), on $0<E\le v$ we have $\|\mathbf p\|_\infty\le E\le v$. The point $\mathbf p=0$ has no positive-energy mass by (4), first away from $E=0$, then by exhaustion. Divide the energy-weighted estimate by $\|\mathbf p\|_\infty$ elsewhere to obtain (5). The integral over the full cube is $24\int_0^v r\,dr=12v^2$. For $0<|A|<\infty$ split at radius $|A|^{1/3}$ to obtain the other bound.

**Consequences.** On any band $[u,v]\subset(0,V]$ the weight with $\|\mathbf p\|_\infty\le k$ is at most $8C_{w,V} k^3/u$. The total weight in $0<E\le v$ with $\|\mathbf p\|_\infty\le\eta E$ is at most $C''_{w,V}\eta^3 v^2$ for $0<\eta\le1$, by summing on the bands $v/2^{j+1}<E\le v/2^j$. Conversely a weight $\gamma$ on $[u,v]$ must occupy a momentum set of volume at least $u\gamma/C_{w,V}$ **inside** $[-v,v]^3$. Isolated positive-energy zero-momentum contributions or a set of momentum points of zero volume cannot carry it. No analogous conclusion is asserted for static contributions at $E=0$.

## 6. Returning to the reflected score

For the paired score of [the three-cut test, (4)](WILSON_REFLECTED_INCREMENT.md) take step one and even order $m\ge4$ fixed. On the limiting local measure its contribution at $\|\mathbf p\|_\infty\ge k$ is at most $2^{-m} e^{-qk}$, since the mass is at most one. With no momentum restriction the same calculation and (5) give
$$
 x_m(q)=\int e^{-qE}\left(\frac{1-e^{-2E}}{2}\right)^m d\nu
                \le C_{w,m} q^{-m-2}\qquad(q\ge1).               \tag{6}
$$
Indeed on $0<E\le1$ the multiplier without $e^{-qE}$ is at most $E^m$. On $j/q<E\le(j+1)/q$ bound the mass by $C_w((j+1)/q)^2$ and sum $e^{-j}(j+1)^{m+2}$. The tail above one is exponentially small. In particular the fourth-order score is $O_w(q^{-6})$. The total power here is also consistent with the [companion second-difference bound N34](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/nuclear/fourth.md). Formula (5) retains the momentum dependence lost in a bound on the total score. The constants use a **fixed** support size.

There is a precise obstruction to using (1) and (4) alone for a gap. On $0<|\mathbf p|_2\le1$ consider the probability measure
$$
       d\nu_0=\frac{d^3p}{2\pi|\mathbf p|_2}\,
                         \delta_{|\mathbf p|_2}(dE).
$$
It obeys the momentum support and energy-weighted volume bounds. Its mass through energy $v\le1$ is $v^2$ and its score has $q^{m+2} x_m(q)\to 2(m+1)!$ by rescaling and dominated convergence. It has weight at arbitrarily small positive energies. This is a test of the inequalities, with no claim that this measure comes from the Wilson action.

The still missing upper bound concerns a positive-volume continuum of modes with $\|\mathbf p\|_\infty\le E$. Exponential suppression of the score on *every* fixed momentum complement does not make the exponent uniform as $k\downarrow0$. A gap in the reconstructed theory also requires the common local approximation and density hypotheses discussed in the three-cut test.

## 7. Verification

The [finite program](scripts/wilson_momentum_upper.py) checks the two strip geometries, parity coverage, optimization, finite Fourier inequalities, the momentum shell integral and the gapless example. The [Lean module](UnifiedTheory/Audit/WilsonMomentumUpper.lean) checks selected finite implications. The analytic continuation, spectral extraction and infrared exclusion for the remaining modes are outside these finite checks.
