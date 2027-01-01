# From a periodic trace bound to Wilson loop decay with one logarithm

24 December 2026 AST · Proof for review · [Neutral and ordinary tests](WILSON_NEUTRAL_PURITY.md) · [Transfer input at fixed spacing](WILSON_ANGULAR_TRANSFER.md) · [Gemini Route A, Wave 20](mass_gap_swarm_20261221/route_a_pressure/WAVE20_PILLAR4_Z2_VORTEX_PRESSURE_AND_TOMBOULIS_AUDIT.md)

**Update, 29 December.** The [spectator growth argument](WILSON_FLUX_AREA_PROPAGATION.md) and [static transfer](WILSON_STATIC_AREA_CONSEQUENCES.md) remove the logarithm in (2) under (1).

## 1. Statement

Assume for the **ordinary**, all-electric-sector $SU(2)$ Wilson transfer at a fixed nonnegative bare coefficient that
$$
       U(T;n,n,n)\le e^{-gT}\quad(n\ge2t_*,\ T\ge n/2),           \tag{1}
$$
where $t_*$ is a positive integer and $g>0$. Here $U$ is the sum of excited powers in Perron units. This is stronger than a spectral gap for local vacuum correlations. It follows for example from [the lattice estimate](WILSON_ANGULAR_TRANSFER.md#7-result-in-lattice-units) with $t_*=1800,\ g=0.03933723$ through $b=0.8255$, under its stated inputs. The [connected-interval neutral test](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling) would also give (1). No dynamical estimate at arbitrary $b$ is assumed known.

Let $W(R,S)$ be the expectation of the normalized fundamental trace around a coordinate rectangle of integer sides $R,S\ge1$ in the periodic infinite-volume limit. Put $A=RS$. Then
$$
      \liminf_{A\to\infty}\frac{\log A}{A}\,[-\log W(R,S)]
                     \ \ge\ \frac{g^2}{24},                      \tag{2}
$$
with $-\log0=+\infty$. This is uniform in the aspect ratio at fixed bare coefficient. It gives decay faster than any fixed perimeter exponential on squares. The logarithm prevents deducing a strictly positive limiting area coefficient. We do not assume exponential mixing under arbitrary boundary conditions, the stronger type of input used in [Chatterjee's confinement theorem](https://arxiv.org/abs/2006.16229).

Here is a finite inequality. Choose an even integer $M$ with
$$
 M\ge\max(4t_*,4R,4S,4gA,256/g,16),\qquad
 k=\max\left(t_*,\left\lceil[4\log(2gM)+2]/g\right\rceil\right).
$$
Then
$$
       0\le W(R,S)\le 2e^{-gA/(6k)}+32e^{-3gM/8}
                        \le34e^{-gA/(6k)} .                     \tag{3}
$$
Taking the least such $M$ gives $M=O_g(A+t_*)$ and $\limsup k/\log A\le4/g$. This proves (2) from (3).

## 2. Suppressing a selected flux on a rectangle

Use a periodic volume with periods $X,Y,B,C$ all in $[M,2M]$. Let $Z_{xy}$ be the partition with a single center twist through the first two directions. Set $a=2k$. We have $4k\le M$ since $4\log(2x)+2\le x/8$ for $x\ge256$ by the endpoint and derivative, with room for rounding when $M\ge16$. In particular $gk\ge2$. Put $r=2M/k$. Then $2r^2\le e^{gk/2}$ as in [the flux comparison](WILSON_NEUTRAL_PURITY.md#5-a-short-clock-in-the-direction-of-a-flux).

Starting at clock $k$ and spatial lengths $2k,2k,2k$, use [the spatial estimate (8)](WILSON_NEUTRAL_PURITY.md#4-amplification-and-continuity-from-zero-coupling) twice. It gives $\log z(k;a,B,C)\le r^2 e^{-gk}$. Hence $U(k;a,B,C)\le e^{-gk/2}$ and by taking powers $U(Y;a,B,C)\le e^{-gY/2}$. Starting instead at clock $a$ and spatial lengths $2a,2a,2a$, three such changes give
$$
      \log z(a;Y,B,C)\le(r/2)^3e^{-2gk}<1/2 .
$$
The numerator $(Z-Z_{xy})/2$ projects onto the odd bit of flux in the other direction of the pair, whether $x$ or $y$ is read as time. Swap $a$ and $Y$ in the **ratio** of this numerator to $Z$. Returning to the $a$ reading, the sum of the selected powers in Perron units is at most $2e^{-gY/2}\le e^{-gY/3}$. Now take powers from $a$ to $X$. We have proved
$$
      0\le\frac{1-Z_{xy}/Z}{2}\le \exp[-gXY/(6k)] .              \tag{4}
$$

## 3. A finite Wilson loop and the periodic limit

Take $X=2^jR,\ Y=2^l S$ to be the first such multiples at least $M$, and $B=C=M$. Thus all periods are even and in $[M,2M]$. Choose the twist stack linking the rectangle. The [Tomboulis–Yaffe inequality as stated by Kanazawa, Theorem 1 and the doubling condition on page 9](https://arxiv.org/pdf/0808.3442#page=5) gives
$$
    \mathbb E_{X,Y,B,C}\tau(U_{\partial R\times S})
             \le 2\left(\frac{1-Z_{xy}/Z}{2}\right)^{A/(XY)}
             \le 2e^{-gA/(6k)}.                                  \tag{5}
$$
For the notation in (5), the holonomy is taken around the boundary of the rectangle. The expectation is nonnegative by reflection across a bisector, summing the reflected open-path matrix coefficients. Both site and link reflections are positive for the Wilson weight, the latter by its positive character expansion. The divisibility choice permits the repeated reflections in the cited inequality without a residual strip.

A separate approximation is necessary because sending $X,Y$ to infinity first in (4) loses the exponent. For any three spectator lengths in $[M,2M]$, start at time $M/2$ and side $M$. The spatial estimate (8) gives $\log z(M/2)\le4^3 e^{-gM/2}$. In particular
$$
          U(t)\le e^{-gt/2}\qquad(t\ge M/2)
$$
by $gM\ge256$, the elementary exponential bound and taking powers. For any bounded local reading $|F|\le1$ of width $h\le M/4$ in a chosen clock, write $B_F$ for its normalized insertion on those $h$ ticks. The transfer kernel obeys $|B_F|\le T^h$ pointwise for $T$ in Perron units. Thus $\|B_F\|\le1$. At any period $n\in[M,2M]$ the expectation differs from its vacuum pairing by at most
$$
                   U(n-h)+U(n)\le2e^{-3gM/8}.
$$
This follows by removing the rank-one Perron term from the complementary power and bounding its remainder in trace norm. The same pairing applies at any new period in $[M,2M]$ with unchanged spectators. The Wilson loop has width at most $M/4$ in all four directions. A zero-width reading is multiplication on one slice, so the comparison also applies in the two spectator directions.

Change the four lengths one at a time to $2M$. The cost is at most $16 e^{-3gM/8}$. Continue through consecutive doublings and sum to get the second term in (3). These comparisons also show convergence along all large periodic cubes to the same answer for any fixed bounded local reading. Indeed any large side lies between consecutive dyadic sides, and the same bound compares it to the next one. Finally $3gM/8\ge gA/(6k)$ follows from $M\ge4gA$ and $gk\ge2$. This proves (3).

At varying cutoff the same finite estimate is in physical units if $g$ is bounded below by a constant times the mesh and $g t_*$ remains bounded. A growing-loop estimate for the bare trace does not construct renormalized continuum line operators. The gap hypothesis (1) remains the hard input in that regime.

