# A restriction on small translations if the area term survives

[Area term](WILSON_LOCAL_CLOCK.md#7-size-of-the-outstanding-estimate) · [Rational shifts](WILSON_SKEW_AREA.md) · [Wide boxes](WILSON_BULK_TRACE.md) · [Checks](scripts/wilson_shift_restriction.py) · [Record](data/wilson_shift_restriction.json)

If $D_\infty>0$, the ordinary thermal momentum character **cannot have a persistent linear cusp in its normalized negative logarithm** on the family of nearby boxes below. More generally its worst relative losses on successive dyadic angle bands have square-summable slopes in the ordered limits. There is also a strict loss at an equal displacement and clock. The argument combines a change of frame with the logarithm of a holomorphic trace on a slit disk. It allows zeros and does not assume rotational invariance or an angular limit.

## 1. Assumptions and statements

Use the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson integral and the common coefficient and physical mesh extraction with the one-cube bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md). Take both axial and diagonal rectangles in one plane as in [A21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/power.md#1-two-choices-for-the-starting-direction). The frame steps have physical lengths $1,\sqrt2$ respectively in units of the axial mesh. Use physical lengths throughout, making rational choices in frame step units, with the finite divisibilities needed at each fixed geometry. First take mesh limits, including subsequences for the analytic traces below, then send the physical scales to infinity. Subtract the same original bulk per physical four-volume everywhere.

Write $A_F=\lim_{s\to\infty}s^2p_{1,F}(s)$ for the coefficient with just one finite period in frame $F$, all three other lengths sent to infinity. In particular $A_{\rm axial}=D_\infty$. We will prove
$$
                A_F/2\le (21/22)A_G                         \tag{1}
$$
in either order of the frames $F,G$. Thus a nonzero coefficient implies a quantitative deficit at shift equal to time. Indeed a clock $X$ with shift $X$ in frame $G$, circumference $kX$ with $k$ even, is the unshifted rectangle of clock $\sqrt2 X$ in $F$ and circumference $kX/\sqrt2$. For transverse area $V$ with both transverse periods much larger than $X$, the limit of $-\log\chi/(kV)$ is $A_G-A_F/2\ge A_G/22$ as $k,X\to\infty$. Here $\chi$ is the thermal expectation of the translation, the ratio of shifted to ordinary partition at the indicated clock.

For the small-angle assertion put $A=A_F>0$, $B=A_G$. In particular take $F$ axial to study the ordinary physical momentum. Choose any sequence of even integers $k\to\infty$, lengths $X\to\infty$ in frame $G$, and two axial spectators both tending to infinity relative to $X$, of product $V$. Index this sequence by $j$. In frame $F$ use the following **matched** spatial size, clock and displacement,
$$
   L=\frac{kX(1+w)}{\sqrt2},\qquad
   T=\frac{\sqrt2 X}{1-w},\qquad x=wT,\qquad
               \frac{k(1-w)}2\in\mathbb Z .                    \tag{2}
$$
The mesh divisibilities are imposed for the finitely many such angles used at each $j$. No spatial displacement is made in the two spectator directions. For $\delta_m=2^{-m}$ put
$$
   S_{m,j}=\sup_{\delta_m/2\le |w|\le\delta_m}
              \frac{-\log\chi_j(w)}{A k V\,\delta_m},
$$
using only (2), with empty supremum zero. A vanishing mesh-limit character initially allows infinity. We prove
$$
   \boxed{\displaystyle
      \sup_{N\ge3}\limsup_{j\to\infty}
                         \sum_{m=3}^N S_{m,j}^2\le 4\cdot10^6 .} \tag{3}
$$
The constant is deliberately loose. In any simultaneous subsequential limit of the band suprema, the slopes tend to zero. A lower estimate $-\log\chi_j(w)\ge c k V |w|$ for some $c>0$ at even **one** matched angle per band on infinitely many fixed bands, attained together in the limit, would therefore force $D_\infty=0$. This is a sufficient condition only. The order of limits in (3) matters. There is no estimate here for an arbitrary mesh-dependent angle, or for varying the angle at one exactly fixed box and clock.

## 2. Rectangular estimates in both orientations

The positive transfer on diagonal walls is [A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights). In an untouched spectator direction the spatial quotient has both diagonal periods, and the ordinary positive transfer works on that periodic graph. Thus all four unshifted readings have nonnegative spectrum. By [A21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/power.md#1-two-choices-for-the-starting-direction) and monotonicity they admit the same bulk and bounded extraction above a fixed threshold, and the two infinite planar limits at fixed spectators agree. Convexity of each log in its clock and local boundedness extend the limits to real lengths on the interior.

In either coordinate system [A76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) applies with any one finite direction and any one infinite direction. Indeed its unshifted cross proof uses the positive power sums in the two variables and the common two-infinite-direction subtraction. If the two axes have different step lengths, separately rescale to physical units. Equivalently in its A69–76 proof the two planar pressures exchange their labels upon interchange of the axes. The largest real time exponent at spatial length $l$ is then the spatial-direction function $h_{\rm space}(l)$, and this same function occurs in the off-arc bound. Its value at the fixed earlier length contributes only a constant to A75, which disappears on division by the long length. Both sides of A76 then involve the clock-direction function. No equality of the two functions is required. Any further infinite periods are obtained by monotone limits.

Consequently $s^2p_{1,F}(s)$ is nonincreasing and nonnegative. For $s$ large and each of the other three lengths at least $P\ge s$ we have, uniformly,
$$
   0\le p_{4,F}(s,L,u,v)-p_{1,F}(s)\le C/P^2 .                   \tag{4}
$$
For clarity, the diagonal four-cube is $O(s^{-2})$ in pressure by shortening the first diagonal length to $s/2$ and applying A21 and the axial cube bound in [the wide-box proof](WILSON_BULK_TRACE.md#2-a-two-sided-remainder). Shorten the three long axes to $P$. In each of the three derivatives of the log partition with respect to one long length $y$ at $(s,y,y,y)$ use the upper bound by the infinite-length slope in that direction. The corresponding three-finite pressure differs from $p_{1,F}(s)$ by at most $2(s/y)^2$ times the cube pressure at $s$, by A76 on the two remaining long directions. Integrate the sum of the three bounds after subtracting $sy^3p_{1,F}(s)$ from the log, starting at $y=s$. This gives (4). Dropping the translation at displacement $X$ in the observation before (2) already gives $A\le2B$ and, in reverse, $B\le2A$.

## 3. A single real family and its complex bound

In frame $G$ take the clock and spatial generators
$$
         (Xz,X),\quad(0,kX),\qquad z=\frac{1+w}{1-w}.
$$
Let $f_j(w)$ be the log modulus of the bulk-subtracted partition divided by $kV$. For complex $z$ use the power sum in this clock with the fixed closing unitary. The real-part bound by the unshifted trace gives locally bounded holomorphic mesh extractions on the disks used here, by the earlier-clock bound and ordinary power-sum interpolation. For real shifted clocks we also use [A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift). The bulk subtraction is the exponential of a linear term in $z$. In particular $f_j$ is subharmonic. In the formulas below errors vanish uniformly on each indicated compact set as $j\to\infty$. By (4),
$$
 f_j(w)\le \frac{B}{\Re z}+o(1),\qquad
 f_j(0)\to A/2 .                                                   \tag{5}
$$
For real $w$, exchange the two axes in $G$. Subtract $k$ copies of the first generator from the second, up to sign, to get a new circumference $kXz$ with clock $X$. Dropping the shift gives $f_j(w)\le Bz+o(1)$. Together,
$$
        f_j(w)\le B\frac{1-|w|}{1+|w|}+o(1).                        \tag{6}
$$
At the angles (2), in frame $F$ the short vector becomes $(X(z+1),X(z-1))/\sqrt2$. Subtract $k/(z+1)$ copies from the long generator $(kX,-kX)/\sqrt2$ and reverse its sign. This gives the pure period in (2), with $LT=kX^2z$. Thus on this grid
$$
 f_j(w)=A(1-w^2)/2+\frac{\log\chi_j(w)}{kV}+o(1).                    \tag{7}
$$
Indeed $L/(kT)=(1-w^2)/2$. The bounds (6) and $f_j(w)\le A(1-w^2)/2+o(1)$ hold throughout $[-1/2,1/2]$. In (6) one may first use rational $z$, and for (7)'s upper bound use the next grid angle at distance at most $2/k$. Apply A3 in the original $z$ clock with earlier unshifted $z=1/4$ and replace the later value by its continuous upper bound. The coefficient of the earlier bounded term tends uniformly to zero. Use a slightly larger compact interval for the grid endpoints. This argument needs no continuity of a limiting shifted pressure.

## 4. Slit comparison and the strict deficit

We use the elementary harmonic measure calculation of [A26–27](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/power.md#4-the-center-estimate). Put
$$
 v_j(q)=\tfrac12[f_j(\sqrt q)+f_j(-\sqrt q)] .
$$
This is subharmonic, from the even holomorphic product. On $|q|=\rho^2$, (5) gives $v_j\le B(1+\rho^2)/(1-\rho^2)+o(1)$ by averaging the two reciprocal real parts. Slit the disk along $[e^2,\rho^2]$, $0<e<\rho$. Under $\xi=\sqrt{(e^2-q)/(1-e^2q/\rho^4)}$ the domain becomes the right half disk of radius $\rho$ with observation point $e$. The outer arc has mass $4\arctan(e/\rho)/\pi$ and the slit, parametrized by $\xi=iy$, has density and angle
$$
 d\mu_e=\frac e\pi\left(\frac1{e^2+y^2}-\frac{\rho^2}{\rho^4+e^2 y^2}\right)dy,
 \qquad w_e(y)=\sqrt{\frac{e^2+y^2}{1+e^2y^2/\rho^4}},
 \qquad |y|<\rho.                                                   \tag{8}
$$
These follow from the disk Poisson formula by reflection across the diameter. Subharmonic comparison applies also at zeros by truncating log modulus from below and then decreasing the truncation.

On the slit (6) gives $v_j\le B[1-2w_e/(1+\rho)]+o(1)$. The integral of $w_e$ against (8) is at least
$$
 \frac{2e}{\pi}
 \frac{\operatorname{arsinh}(\rho/e)-1/2-e/\rho}{\sqrt{1+e^2/\rho^2}},
$$
by using the lower bound on the reciprocal square root for the nonnegative kernel, then bounding the subtracted kernel by $1/\rho^2$ and $\sqrt{e^2+y^2}\le e+|y|$. Comparison at zero yields $A/2\le B(1-\Delta)$ with
$$
 \Delta=\frac{4e}{\pi}\left[
 \frac{\operatorname{arsinh}(\rho/e)-1/2-e/\rho}
 {(1+\rho)\sqrt{1+e^2/\rho^2}}
 -\frac{2\rho}{1-\rho^2}\right].
$$
At $\rho=1/4,e=1/25$ this exceeds $1/22$, proving (1). The [arithmetic check](scripts/wilson_shift_restriction.py) uses only rational inequalities for this comparison.

## 5. A weighted integral at the unshifted point

Now use $\rho=1/2$. Put $g_j(w)=f_j(w)/A-\Re(1-w^2)/2$ and on the real segment set
$$
       h_j(w)=\min(1,\max(0,-g_j(w))).
$$
The even average of $g_j$ tends to zero at the center, is bounded above by $4+o(1)$ on the outer circle by $B\le2A$, and is bounded above by $-[h_j(w)+h_j(-w)]/2+o(1)$ on the slit. For each fixed $e$ apply (8) at the center and take the upper limit in $j$. After multiplying by $\pi/e$, the integral of the even average of $h_j(w_e)$ against the parenthesized kernel in (8) has upper limit at most $16/\rho$. Restrict the integral to $b\le w_e\le1/4$ for fixed $0<b<1/4$ and let $e\downarrow0$. On this interval the positive inverse $y=y(w)$ and its derivative tend uniformly to $w$ and $1$. Both signs of $y$ occur, so
$$
 \limsup_j\int_{b\le |w|\le1/4}h_j(w)(w^{-2}-\rho^{-2})\,dw
 \le 16/\rho .
$$
In particular
$$
             \limsup_j\int_{b\le |w|\le1/4}h_j(w)\frac{dw}{w^2}
                    \le 50 .                                      \tag{9}
$$
The truncation $b>0$ precedes all limits. Merely integrating the real upper bound with its uniform $o(1)$ down to zero would be invalid.

## 6. Controlling a whole dyadic band

For $-1/3\le u<w\le1/3$ A3 gives, eventually,
$$
                    h_j(w)\le h_j(u)+200(w-u).                       \tag{10}
$$
Indeed when $h_j(u)<1$ we have $f_j(u)/A\ge-1$. The earlier unshifted reading at $z=1/4$ is at most $9A$ eventually. In the A3 lower estimate the multiplier of their difference is $(z(w)-z(u))/(z(u)-1/4)\le18(w-u)$. The subtracted quadratic costs at most another $w-u$. When $h_j(u)=1$ the claim is automatic.

Take any point in a band of width parameter $\delta=\delta_m$, and put $s=h_j(w)/\delta$. On the interval immediately to its left of length $\min(\delta/4,s\delta/400)$ the loss is at least $s\delta/2$. Throughout this interval $\delta/4\le |u|\le5\delta/4$. Its contribution to (9) is at least $\min(s^2/1300,s/13)$. These enlarged bands overlap at most three times. Use any finite list $3\le m\le N$, take $b=\delta_N/4$, and take suprema of $s$ separately on each band. The upper limit of the sum of these minima is at most $150$. For each fixed band its limiting upper slope is therefore at most $1950$. To remove the clipping for small $m$ we give one additional bound.

For $0\le w\le1/8$, A3 from $z=1$ with earlier $z=1/4$ gives
$$
 f_j(w)/A\ge 1/2-12\frac{2w}{1-w}+o(1).
$$
For negative **matched** $w$ the exchange in §3 gives the identical family with $X$ replaced by $Xz$ and $w$ replaced by $-w$. Its anchor is still ordinary since $k$ is even. Applying A3 there gives the same lower bound with $|w|$. This exchange only requires the rational grid and its exact finite divisibilities. The errors are uniform by (4) because $Xz$ stays comparable to $X$. Consequently the unclipped loss in (7), divided by $A$, has upper bound $24|w|/(1-|w|)+o(1)$. This is less than one for $|w|\le1/32$ eventually. Hence $S_{m,j}$ for each fixed $m\ge5$ is bounded by the corresponding supremum of $s$ plus $o(1)$. On the two other bands $S_{m,j}\le 4/\delta_m+o(1)$.

On every finite list, take a subsequence attaining the upper limit of the sum of squares, then a further subsequence on which the finitely many suprema of $s$ converge. For each limiting slope $s\le1950$, $s^2\le 13\cdot1950\min(s^2/1300,s/13)$. This gives the bound
$$
      13\cdot1950\cdot150+16(8^2+16^2)<4\cdot10^6 ,
$$
proving (3).

## 7. What this excludes

For example, on the matched family, a proposed limiting angular cancellation rate proportional to $|w|$ near zero is incompatible with a positive area coefficient. The same argument excludes a rate bounded below by a constant times $|w|/\sqrt{\log(1/|w|)}$ on each sufficiently small dyadic band. It allows a smooth quadratic onset. In fact a formal rotation-invariant pressure $p(T,x)=A/(T^2+x^2)$ in both frames gives $-\log\chi/(kV)\to A(1-w^2)w^2/[2(1+w^2)]$ on (2), consistent with both results. This comparison is only a pressure formula. No Wilson realization is claimed.

The slit comparison refines the angular estimates [K1325–27](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_envelopes.md) in a different regime, with growing spectators and linked angles. It uses no assumption on the density of complex zeros such as [K1286](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_angle.md). Establishing the requisite lower loss, or ruling out the allowed smooth behavior by a different Wilson estimate, remains open. Even $D_\infty=0$ would not alone prove the physical gap.

Run `python3 -B scripts/wilson_shift_restriction.py` to reproduce the [record](data/wilson_shift_restriction.json). The script checks the matching geometry and rational bounds in the proof. It does not test the weak-coupling measure.
