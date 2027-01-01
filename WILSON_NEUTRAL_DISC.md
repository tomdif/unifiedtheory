# A shorter neutral purity test by changing the spatial period

25 December 2026 AST · Proof for review · [Finite-size comparison](WILSON_FINITE_ENTROPY.md) · [Earlier explicit-size test](WILSON_EFFECTIVE_NEUTRAL.md) · [Scalar verifier](scripts/wilson_neutral_disc.py) · [Record](data/wilson_neutral_disc.json)

## 1. One input, uniform in the coupling

Use the periodic isotropic four-dimensional $SU(2)$ Wilson action with a fixed coefficient $b\ge0$ on every box of a comparison. For each spatial cube of side $L=2s$ write $\Lambda$ for the ordinary largest time-transfer eigenvalue and $N(t)$ for its neutral trace, with all three electric center characters trivial. Define
$$
        F_L=1-\frac{N(2s)}{N(s)^2}.
$$
Write $\gamma^0(M)$ for the gap in lattice ticks on the neutral space at spatial side $M$, and $z_M^0(t)$ for its Perron-normalized trace.

**Claim.** There is an absolute $L_0$ such that, at every even $L\ge L_0$ and every $b\ge0$,
$$
 \boxed{\qquad F_L\le2^{-224}
       \quad\Longrightarrow\quad
       \gamma^0(M)\ge 0.86/L\quad(M\ge L).\qquad}                  \tag{1}
$$
Also $z_M^0(t)-1\le\exp(-0.86t/L)$ when $M\ge2\lceil0.91 L\rceil$ and $t\ge M/2$. All local gauge-invariant observables on nonwrapping patches lie in the neutral space.

This considerably relaxes the error in [the earlier effective test](WILSON_EFFECTIVE_NEUTRAL.md). This proof uses compactness. The [finite interpolation argument](WILSON_INTEGER_DISC.md) subsequently gives the explicit choice $L_0=2^{1024}$ for (1). Its proof uses boxes up to aspect five in the moment comparison, and arbitrarily long auxiliary clocks for spectral estimates. In particular there is no requirement that the input be checked at other volumes or any other coupling. If the input held along a refining sequence with $L\to\infty$ and lattice spacing $a$ satisfying $a L\le R$, the lower bound would be $0.86/R$ in physical units on the indicated neutral spectra. Establishing the input, constructing the continuum theory and verifying the limit properties are separate problems.

## 2. Two readings of a neutral partition

We will prove that for all sufficiently large such $L$ one symmetric trace $D$, either $Z$ or $Z^*$, has
$$
                   z^D_L(L)-1<0.000006.                            \tag{2}
$$
Here $Z$ is the ordinary partition and $Z^*$ sums the eight magnetic backgrounds at zero electric label. Both are symmetric in all four periods, have unit spectral multiplicities in any clock, include the neutral trace and have the ordinary Perron value as their maximum. We use [the twist identities](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes) and [the quarter weights](WILSON_NEUTRAL_PURITY.md#2-the-two-symmetric-traces). These apply to either trace at every fixed cutoff. In particular $N\le Z\le8N$, $Z^*\le8Z$. A repeated maximum in $Z^*$ would preclude (2) for that choice.

On a sequence of even $L\to\infty$ satisfying (1)'s input, allow the coupling to vary. Set
$$
 \xi=(2^{224}-1)^{-1},\qquad B=8(1+\xi),\qquad e=4\xi^2 .
$$
Since the Perron-normalized weights are at most one, $N(s)/\Lambda^s\le1/(1-F_L)\le1+\xi$ and $N(L)/\Lambda^L\le1+\xi^2$. Vary the first two lengths, in directions $x,y$, and retain two spectators of length $L$. At grid points $qL,rL$ integral put
$$
 A_L(q,r)=\frac{Z^x(qL,rL,L,L)}{\Lambda^{qrL}},
$$
where $Z^x$ is the projection to center-neutral states when $x$ is the clock. With spectra in decreasing order and multiplicities retained,
$$
 A_L(q,r)=\sum_i c_{i,L}(r)^q=\tfrac14\sum_i b_{i,L}(q)^r.            \tag{3}
$$
In the second reading, of the three twists averaged in $Z^x$, the $xy$ twist projects onto one even electric bit and the other two are four static backgrounds. At $q=1$ this list includes all ordinary electric characters whose $x$ bit is zero. The maximum in the first reading is always the ordinary Perron value in the indicated normalization.

We use four bounds, valid on the original grid.
* $c_{i,L}(r)\le1$ for $r\ge1$, and $b_{i,L}(q)\le1$ for $q\ge1$. Indeed the positive ordinary spatial power inequality followed by the long-clock limit gives the bound for the ordinary maximum. A magnetic maximum cannot exceed it by erasing twists. More generally $c_{1,L}(t)\le c_{1,L}(r)^{t/r}$ for $t\ge r$.
* $A_L(1,1/2)\le B$ by comparison with the ordinary partition, which can be rotated to clock $s$. Thus for $q\ge1$ and $r\ge1/2$, $A_L(q,r)\le A_L(1,r)^q\le B^q$.
* At the short clock the **quarter weights** give the stronger estimate
$$
        A_L(1/2,r)\le 4^{r-1}(1+\xi)^r=:J_r,\qquad r\ge1.          \tag{4}
$$
Indeed raise the list of total mass $4A_L(1/2,1)$ to the power $r$ before dividing by four. The estimate allows individual entries larger than one.
* At $r=1$ the first two terms of the axial list satisfy $c_{1,L}(1)=1$ and $c_{2,L}(1)\le\xi^2$.

### Passage to real periods

Extract a subsequence with both readings on the cross consisting of complex $q$ with $\Re q>1$ at real $r>1/2$, and complex $r$ with $\Re r>1/2$ at real $q>1$. We detail the extraction because no input on a rectangle with both short periods is available.

For any real $r>1/2$ approached by grid lengths the lists $c_{i,L}$ have sum at most $B$. For any real $q>1$ approached by grid lengths the lists $b_{i,L}$ have sum of square roots at most $4 B^{q_L}$. Extract sorted lists on countably many dense slices, using nearest grid lengths, and also at $r=1$ and $q=1$. Zeros may be appended or dropped. The power series converge locally uniformly on the open half-planes by the respective tail bounds. For example an ordered list of sum at most $B$ has each entry after index $n$ at most $B/n$, so its tail at real part $1+\delta$ is at most $B(B/n)^\delta$. These arguments also allow the evaluating exponent to vary with the mesh. The values agree at dense real intersections because (3) is exact there before taking limits.

For another real slice, any subsequential list limit agrees with the already extracted other readings on their dense set of real slices, by the same moving-exponent argument. Uniqueness of holomorphic extension therefore gives convergence to a single function there. This also gives continuity in the real slice parameter, locally uniformly in the complex variable, by normal families and uniqueness. For $r\ge1$ we have the additional axial square-root bound (4), so that the axial list sum at $q=1$ agrees with the transverse reading at $q=1$ for those $r$, including $r=1$. Sorted nonzero terms and their multiplicities are uniquely recoverable by taking large powers successively. In particular all the maximum inequalities pass to the limits. For $b_i=b_i(1)$ we can retain the labels of the finitely many types of sectors, extracting them separately, with no mass loss at $r=1$ since $\sum_i\sqrt{b_i}\le4B$. Denote the limiting function by $A$.

## 3. Controlling the second level as one side grows

Let $c(r)=c_1(r)$ in (3), with $c_2(r)$ here denoting the **second weight**. For every real $t>1$ set $d=1/(2t-1)$. We claim
$$
             \sqrt{c(t)c_2(t)}\le V_t:= B^{1-d}\xi^d .             \tag{5}
$$
This is a use of the [concentrated analytic disc](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#3-a-concentrated-clock) with a different domain for each variable. The asymmetry in the domain lets us place the spatial anchor strictly below one.

Put
$$
 H(q,r)=(A(q,r)^2-A(2q,r))/2 .
$$
In the $q$ reading this is the positive sum $\sum_{i<j}(c_i(r)c_j(r))^q$. Thus at real $r>1/2$ and $\Re q\ge h>1$,
$$
 |H(q,r)|\le H(h,r)^{\Re q/h}.
$$
In the other reading, $q>1$ real and $\Re r>1/2$, the two terms before subtraction give $|H(q,r)|\le B^{2q}$. Both readings give the same locally bounded function on the cross. In particular the [local continuation and logarithmic mean argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/disc.md#3-continuation-along-the-boundary) applies. To recall its justification, on an interval inside the real variable, Chebyshev coefficients are uniformly bounded on compact subsets of the other complex variable and decay geometrically on real subintervals by a common Bernstein ellipse. The two-constants estimate off such a slit gives local geometric decay also near any fixed complex point. This supplies compatible holomorphic germs near the cross. For a continuous closed analytic disc with boundary in the cross, contract both coordinates linearly toward their real center. At every real contraction parameter the boundary remains in the cross. The negative Fourier coefficients of its boundary values vanish for small contractions and hence everywhere by real analyticity in the contraction parameter. The constant coefficient remains the value at the center by the same argument. The one-variable logarithmic mean inequality therefore applies.

Here are details of the disc and its cost. Choose $1/2<p<1$, $d_p=(1-p)/(t-p)$, $a=\sqrt{1-d_p^2}$ and
$$
 w=(1+z)/(1-z),\quad P=\sqrt{a^2+d_p^2w^2},\quad Q=\sqrt{d_p^2+a^2/w^2},
 \quad g_m(y)=(m+1)y/(m+y).
$$
Use roots positive on the real diameter. For $0<\eta<1$ and $T\eta>h$, the coordinates are
$$
 q=T[\eta+(1-\eta)g_m(P)],\qquad r=p+(t-p)g_m(Q).
$$
Their center is $(T,t)$. They extend continuously to the circle, using the limits of $g_m$ at infinity. On the arc $I$ where $|\Im w|\ge a/d_p$, space is real. Off this arc time is real. For normalized angular measure $\nu$, the restriction of $\Re g_m(P)\,d\nu$ to $I$ tends to $d_p$ times a point mass at $z=1$. Indeed the total integral is one, the integral on the complement tends to
$$
 \frac1\pi\int_{-a/d_p}^{a/d_p}\frac{\sqrt{a^2-d_p^2 y^2}}{1+y^2}\,dy=1-d_p ,
$$
and there is uniform convergence of the real part to zero on closed portions of $I$ away from 1. On $I$ the spatial coordinate stays in a fixed compact interval and converges uniformly to $p+(t-p)Q$, with value 1 at $z=1$.

Apply the logarithmic mean divided by $2T$. On $I$ use the first bound with the continuous majorant $\max(-D,\log H(h,r)/(2h))$ for the coefficient of $\Re q/T$. Elsewhere use $(q/T)\log B$. The lower bound at the center is $\frac12\log(c(t)c_2(t))$ by retaining the leading pair. For a zero product (5) already holds. Send $m\to\infty$, $\eta\downarrow0$ with $T\eta>h$, and $D\to\infty$. This gives the upper bound $d_p\log H(h,1)/(2h)+(1-d_p)\log B$. Send $h\to\infty$ using $c(1)c_2(1)\le\xi^2$, then $p\downarrow1/2$. This proves (5), including the case of a missing second level at the anchor.

## 4. A scalar power comparison

Write $p(t)=A(1,t)$ for $t\ge1$. Its transverse list has $b_1=1$, $\sum_{i>1} b_i=3+\epsilon$ with $0\le\epsilon\le e$. Hence $p(t)\ge1/4$. At the target periods $t$ in §§5–6,
$$
   c(t)\ge\tfrac14-J_t\sqrt{V_t}>0,\qquad
   c(t)\ge\tfrac14-J_t V_t/\sqrt{\tfrac14-J_t\sqrt{V_t}}>0.249.
$$
The first inequality uses $c_2(t)\le V_t$ and (4), the second uses $c_2(t)\le V_t^2/c(t)$ with the first lower bound. In particular
$$
                    p(t)-c(t)\le J_t V_t/\sqrt{0.249}.              \tag{6}
$$

Rescale just the terms after the vacuum, $z_i=3b_{i+1}/(3+\epsilon)$, in decreasing order. Thus $0\le z_i\le1$ and $\sum z_i=3$. Write $S_r=\sum z_i^r$, $T=\sum_{i>3}z_i$ and $\bar p(r)=(1+S_r)/4$. By the mean value theorem $0\le p(r)-\bar p(r)\le re/4$. For $1<r<t\le2r$ put $a=t/r$. Since $c(t)\le c(r)^a\le p(r)^a$, we get
$$
 \begin{split}
  D(r,t)&=1+S_t-4((1+S_r)/4)^a\\
   &\le4J_t V_t/\sqrt{0.249}+2te=:E(t) .                           \tag{7}
 \end{split}
$$
Here $p(r)\le1+e/4\le2$ bounds the base for the derivative in raising to power $a$. We use the small right side to rule out a split among more than three large nonvacuum terms in the transverse list.

## 5. The first comparison at aspect five

Use $r=19/4,t=5$, so $a=20/19$. The [arithmetic replay](scripts/wilson_neutral_disc.py) gives $E(5)<0.00042$. We show
$$
 S_r\le2.55\quad\Longrightarrow\quad D(r,5)\ge0.00046.               \tag{8}
$$

First suppose $S_r/3=y\le y_0=(3/4)^{r-1}$. With probabilities $z_i/3$, apply Jensen to $z_i^{r-1}$ raised to power $h=4/(r-1)$, so $S_5\ge3y^h$. The function
$$
              1+3y^h-4((1+3y)/4)^a
$$
decreases on $[0,y_0]$. In fact $h>a>1$ and the ratio of the two positive derivative magnitudes increases, remaining below one at $y_0$. The value there exceeds $0.00056$.

For $3y_0<S_r\le2.55$ start with finite lists. Minimize $S_5$ at fixed sum and $S_r$ on the nonnegative simplex, temporarily dropping the upper bound one. A minimum exists. Restrict to its positive coordinates. Equal coordinates would give $S_r=3(3/k)^{r-1}$ for an integer $k$, impossible in this interval. Otherwise the two constraint gradients are independent and each positive coordinate is a root of
$$
               5z^4-\lambda r z^{r-1}-\mu=0 .
$$
There are at most two positive roots because the derivative has at most one positive zero. With two roots the derivative at the smaller root is strictly negative. That root occurs only once, since varying two such copies in opposite directions would be tangent to both constraints and give a negative second variation of the Lagrangian. This uses the ordinary second-order necessary condition at a regular interior point of the chosen face. Hence there are $k$ copies of $x$ and one copy of $3-kx$ strictly between zero and $x$. As $x$ runs between $3/(k+1)$ and $3/k$ the $r$-power sum increases between $3(3/(k+1))^{r-1}$ and $3(3/k)^{r-1}$. Thus $k=3$ and $0.75\le x\le0.967$ since $3(0.967)^r>2.55$.

For $y=3-3x$ and $S=3x^r+y^r$ the remaining lower estimate is
$$
          1+3x^5+y^5-4((1+S)/4)^a>0.00046 .
$$
The second derivative in absolute value is bounded by
$$
    240+4a(a-1)\cdot4(3r/4)^2+a\cdot12r(r-1)<2000,
$$
using $0\le x,y\le1$, $(1+S)/4\ge1/4$. The interval check uses midpoint value and derivative, with $1000$ times the squared half-width for the remainder on 2048 cells, giving a common lower bound $0.00048059$. For countable lists one can consolidate a sufficiently small tail into a single term tending to zero. The same minimum argument for $3y_0<S_r\le2.55$ works on an open neighborhood of the upper endpoint since $3(0.967)^r>2.55$. Pass to the limit, using the first estimate at the lower endpoint. This proves (8).

It follows that $3-S_r<0.45$. Since $z_4\le3/4$, the tail alone contributes at least $(1-y_0)T$ to this deficit, so $T<0.7$. For three coordinates in $[0,1]$ with sum $3-T$ their power sum is at most $2+(1-T)^r$ by convexity. The remaining power sum is at most $T^r$. Consequently
$$
                  3-S_r\ge 1-(1-T)^r-T^r .
$$
The right side is concave and exceeds $0.45$ at both $0.12$ and $0.7$. Hence $T<0.12$.

## 6. Returning to shorter rectangles

Suppose $T\le R\le0.12$, $2<r<t<2r$, $a=t/r$. For $y=(1,z_1^r,z_2^r,z_3^r)$ and $d_0=4-\sum y_i$ the sum of squared deviations about the mean is at least $d_0^2/12$. Indeed the first deviation from one vanishes, so the other three squared deviations from one sum to at least $d_0^2/3$ before subtracting $d_0^2/4$. The second derivative of $x^a$ is at least $a(a-1)$ on $(0,1]$. Taylor's inequality about the mean therefore gives
$$
 \sum_i y_i^a-4\left(\tfrac14\sum_i y_i\right)^a
                         \ge a(a-1)d_0^2/24 .
$$
Also $d_0\ge 1-(1-T)^r\ge T[1-(1-R)^r]/R$ by convexity and then concavity of the deficit. Adding the tail to the mean costs at most $aT^r$ since $\bar p(r)\le1$. The tail in $S_t$ is nonnegative. We obtain
$$
    \left[\frac{a(a-1)}{24}\left(\frac{1-(1-R)^r}{R}\right)^2
                     -aR^{r-2}\right]T^2 \le D(r,t)\le E(t).       \tag{9}
$$

Every row of the following table checks the positive bracket at the previous tail bound and multiplies it by the square of the new bound. The product exceeds $E(t)$ with outward rounding. The same $T$ occurs throughout.

| $r$ | $t$ | Previous $R$ | Bracket lower | New upper on $T$ |
|---:|---:|---:|---:|---:|
| 3.5 | 4 | 0.12 | 0.01396283 | 0.008 |
| 2.8 | 3.1 | 0.008 | 0.01493165 | 0.00008 |
| 2.5 | 2.7 | 0.00008 | 0.01283748 | 0.000004 |
| 2.4 | 2.55 | 0.000004 | 0.00857274 | 0.0000012 |
| 2.375 | 2.5 | 0.0000012 | 0.00668256 | 0.00000085 |

## 7. Selecting the symmetric trace

On the original four-cube use direction $y$ as time. Denote the limiting normalized weights of each ordinary electric character of weight zero through three by $p,u,v,w$, respectively. Here $1\le p\le1+\xi^2$. The three nonempty temporal star weights are
$$
 A=p+u-v-w,\quad B'=p-u-v+w,\quad C=p-3u+3v-w.
$$
These are twist integrals divided by the same power of $\Lambda$. Single-edge erasure on a leaf implies $A\ge B'\ge C\ge0$, giving $w\le u$ and $v\le(u+w)/2\le u$. Positivity of $B'+C$ gives $v\ge2u-p$.

The three ordinary nontrivial characters with the $x$ bit zero have weights $u,u,v$. Their terms all occur in the transverse list. Its first four terms consist of the vacuum and the three entries corresponding to $z_1,z_2,z_3$, each at least $1-T$ before rescaling back. All other terms total at most $(1+e/3)T$.

* If none of the three characters has a leading term, then $u\le(1+e/3)T$ and $z-1\le7T+8e$ by $v,w\le u$.
* Otherwise $u\ge1-T$ and $v\ge1-2T-\xi^2>(1+e/3)T$. Each of these three characters must therefore have one of the three large terms. In particular $2u+v\ge3-T$. Put $d=p-u$, $h=p-v$, $k=p-w$. Then $k\le d+h$ and $k\ge3h-3d$ by $B',C\ge0$. Thus $h\le2d$ and $A=-d+h+k\le2h\le2d+h\le T+3\xi^2$. Every nonzero twist is bounded by a single-edge twist by erasure at the other two axes and symmetry. In $Z^*$ keep the eight purely temporal terms as the neutral trace and bound the remaining 56 by $A$ before division by eight. Thus $z^*-1\le7T+22\xi^2\le7T+8e$.

It follows that the smaller limiting excess is at most $7T+8e<0.000006$. The additional twist integrals and both symmetric traces can always be included in the extraction since they are bounded by $8Z$ on this cube. If (2) failed at arbitrarily large $L$, a sequence of such failures would give the opposite inequality in the limit. Thus (2) holds uniformly for all sufficiently large $L$.

## 8. Propagating the gap

Take the successful trace at a finite $L$ satisfying (2) and $n=\lceil0.91 L\rceil$. For $L\ge1000$ we have $0.91\le n/L\le0.911$. At time $s=L/2$ its excess over the vacuum is at most $8B-1<64$. Log convexity of the excited trace between $s$ and $L$ gives
$$
                  U^D(n;L,L,L)<(0.000006)^{0.82}64^{0.18}<0.000111.
$$
In each of three spatial directions enlarge $L$ to any $k\in[L,2n]$ while holding the other two periods fixed. Write $v=L/n\ge1000/911$, and $U,U'$ for the old and new normalized excited traces at time $n$. The cross-period identity and the unit spatial power comparison give
$$
 v\log z^D(n;k)-\log z^D(L;k)
 \le (k/n)\log z^D(n;L)-\log z^D(k;L)\le2\log(1+U).                \tag{10}
$$
For a proposed $0<h<1$, if $U'\ge h$ then the largest normalized thermal probability is at most $1/(1+h)$. Concentrating all mass allowed by that cap into one entry and the rest into a second maximizes the sum of $v$-powers. Thus the left side is at least $v\log(1+h)-\log(1+h^v)$, increasing in $v$. The three successive upper bounds $0.00035,0.00122,0.00495$ pass (10) strictly using $v=1000/911$. This argument works even if the unknown incoming trace is larger than one.

For $L\le M\le2n$ this bounds the neutral gap by at least $1/n$ since $0.00495<e^{-1}$. For side $2n$ the purity at time $n$ is at least $(1+0.00495)^{-2}>0.99$. Apply [the finite entropy theorem](WILSON_FINITE_ENTROPY.md#1-statement) in its $0.99$ row, valid for either symmetric trace, to get rate $0.785/n>0.86/L$ on every larger cube with the stated trace estimate. The neutral sector is contained in either successful trace. This proves (1).

The [verifier](scripts/wilson_neutral_disc.py) checks the scalar inequalities at both 192 and 320 bits against [the stored record](data/wilson_neutral_disc.json). It does not evaluate the physical input $F_L$. The analytic continuation and the limiting compactness argument are mathematical steps outside the executable checks.

