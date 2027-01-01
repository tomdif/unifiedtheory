# Products of neutral levels when a spatial period is shortened

29 December 2026 · Analytic proof for review · [Longer periods](WILSON_NEUTRAL_DISC.md) · [Magnetic shifts](WILSON_MAGNETIC_SHIFT.md) · [Single-cube application](WILSON_SHIFTED_NEUTRAL_TRACE.md) · [Models](scripts/wilson_neutral_product_models.py) · [Finite comparisons](UnifiedTheory/Audit/WilsonNeutralProductBounds.lean)

## 1. The comparison

Use the isotropic periodic four-dimensional $SU(2)$ Wilson law with identical bare coefficient on all auxiliary boxes at each cutoff. Let $L\to\infty$ be even, $\ell$ the ordinary Perron value on spatial side $L$, and $N^x$ the ordinary transfer projected to the three even center bits when $x$ is time. Fix two spectator lengths $L$ and vary the $x,y$ lengths. Normalize by the same bulk term throughout,
$$
       A_L(q,r)=\frac{N^x(qL,rL,L,L)}{\ell^{qrL}},\qquad
       S_L(q,r)=\frac{\operatorname{Tr}_0(T_{rL,L,L}^{qL} R_{rL/2})}
                       {\ell^{qrL}} .
$$
The subscript zero is electric neutrality in the ordinary magnetic background. $R$ translates in $y$. Use grid lengths with $qL$ integral and $rL$ even for $S_L$.

Let $0<p<1/2$ with $pL$ integral. Suppose the **only** short-clock bound assumed here is
$$
           A_L(p,1)\le H,\qquad B\ge8H,\quad H\ge1.                         \tag{1}
$$
The limits below are on subsequences. In the axial reading use descending spectral weights $c_i(r)$ in units of time $L$, including the vacuum. They are the limits of $(\lambda_i(T_{rL,L,L}|_0)/\ell^r)^L$, with multiplicities and with zeros appended if needed. Let $\lambda_i=c_i(1)$, so $\lambda_1=1$.

**Product estimate.** For $p<t<1$, set $d=(t-p)/(1-p)$. Extracting on a common grid as in §3, for every finite $k\ge1$,
$$
 \boxed{\quad
    \prod_{i=1}^k c_i(t)\le
              B^{k(1-d)}\left(\prod_{i=1}^k\lambda_i\right)^d .
       \quad}                                                               \tag{2}
$$
For $t>1$ the same conclusion holds with $d=(1-p)/(t-p)$. The important case here is a **shortened** period. For $t<1$, write $c=c_1(t)\ge1$. If $d>2p$, one obtains
$$
 \begin{split}
       A(1,t)&=\sum_i c_i(t)
         \le c+B^{2(1-d)}\sum_{i>1}\lambda_i^d,\\
       \sqrt c &\le 1+\sum_{i>1}\lambda_i^{t/2}
                +2B^{3(1-d)/4}
                          \sum_{j\ge1}(\lambda_{2j}\lambda_{2j+1})^{d/4}.
 \end{split}                                                                \tag{3}
$$
The first expression is also the limit in the transverse reading at $q=1$. The second estimate uses grid approximations to $t$ with $rL$ divisible by four. The original $L$ need only be even.

The problem with just taking limits in $S_L(1/2,t)$ is that (1) gives no direct upper bound on $A_L(1/2,t)$ when $t<1$. A finite bound on the surviving eigenvalues alone would leave open a contribution from a growing number of vanishing levels. In §5 we identify the **signed** sum using both readings. No uniform absolute bound on that short rectangle is assumed.

## 2. Three finite identities

On the integer grid the [two neutral readings](WILSON_NEUTRAL_DISC.md#2-two-readings-of-a-neutral-partition) are
$$
     A_L(q,r)=\sum_i c_{i,L}(r)^q=\tfrac14\sum_i b_{i,L}(q)^r .              \tag{4}
$$
In the transverse reading with $y$ as time the two flips involving $x$ and the spectators become static signs. The $xy$ flip selects the even $x$ electric bit. Thus there are four static choices, each with unit multiplicities before the division. All $b_{i,L}(q)\le1$ at $q\ge1$. This follows by taking long ordinary clocks in the spatial pressure inequality, and erasing magnetic signs. The same comparison gives $c_{1,L}(r)\le1$ at $r\ge1$ and $c_{1,L}(r)\ge1$ at $r\le1$, since the ordinary Perron vector is neutral.

There is a different symmetry for the shifted closing,
$$
                 S_L(q,r)=S_L(r/2,2q).                                        \tag{5}
$$
Indeed in the $xy$ plane the first two periods are $u=(qL,rL/2)$ and $w=(0,rL)$. Keep $u$ and replace $w$ by $2u-w$. The new spatial period is $(2qL,0)$. The original neutral projection is the average of the eight sign classes trivial on spatial pairs in the basis with $u$ first. The spatial span **modulo two** is unchanged. Thus the eight classes and their equal coefficients are preserved. In either presentation the spatial background is zero. The gluing calculation of [the shifted closing](WILSON_MAGNETIC_SHIFT.md#3-rotating-the-closing) with $m=0$ therefore gives (5). In the unshifted rotation the spatial span changes, explaining the factor $1/4$ in (4).

Finally the grid bounds used below are
$$
 \begin{split}
    A_L(1,p)&\le B,\qquad
    A_L(q,p)\le B^q\quad(q\ge1),\\
    A_L(p,r)&\le J_r:=4^{r-1}H^r\quad(r\ge1).
 \end{split}                                                                \tag{6}
$$
For the first inequality rotate the unprojected upper bound to time $pL$, and use $Z\le8N$ from [positivity of the sign integrals](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes). For the next two inequalities raise each nonnegative list in (4) to the indicated power. We have $A_L(1,r)\le B$ for $r\ge p$ by $b_{i,L}(1)\le1$.

## 3. Limits on intersecting half-planes

One may start with any sequence satisfying (1) and any specified sequence approaching $t$ as above. Choose countable dense sets of $q,r$, including $1,1/2,t$ as applicable, closed under the exchanges in (5). Approximate by grid points compatibly, taking $qL$ integral, $rL$ even, using the specified sequence for $t$ and its mate. This can be done by choosing each pair of approximations $r,2(r/2)$ together. If a constraint calls for two sequences approaching the same real point, include both. Below only the signed list at the specified $t$ requires divisibility by four. Take subsequences of ordered lists, including signs inside ties, on those countably many slices. On the cube retain the electric and magnetic labels in the transverse list as well.

For real $r>p$ the first axial power sum is bounded by $B$. For real $q\ge1$ the transverse $p$-power sum is bounded by $4 B^q$. These bounds give convergence locally uniformly of the respective sums on $\Re q>1,\ \Re r>p$ on the selected slices. For example a sorted nonnegative list with $\alpha$-sum at most $C$ has tail at real exponent $\beta>\alpha$ beyond the first $n$ of at most $C(C/n)^{\beta/\alpha-1}$. The bound also treats moving exponents in compact subintervals and signed lists.

As in the [earlier extraction](WILSON_NEUTRAL_DISC.md#passage-to-real-periods), agreement on the real intersections gives a common function $A$ on the cross
$$
 (\{\Re q>1\}\times(p,\infty))\ \cup\
 ((1,\infty)\times\{\Re r>p\}) .
$$
For any other real slice, a further list limit is determined on a dense real interval by the already extracted other reading. Holomorphic uniqueness fixes the sum and large powers successively fix the nonzero weights. The same argument with normal families gives continuity in each real slice parameter locally uniformly in the other complex parameter. At $r\ge1$ the stronger $p$-sum bound $J_r$ on the axial list includes $q=1$ as an interior exponent.

**The edge $q=1$ for $p<r<1$.** The transverse function obtained by extracting $b_i(1)$ is holomorphic for $\Re r>p$. As real $q\downarrow1$, the transverse functions $A(q,r)$ are locally uniformly bounded there by (6). At real $r\ge1$ they tend to the function from $b_i(1)$ by the axial bound $J_r$ and (4). The identity theorem and normal families give this convergence throughout the half-plane. At any fixed real $r>p$, the axial power sums as $q\downarrow1$ converge to $\sum_i c_i(r)$, using $\sum_i c_i(r)\le B$. Hence
$$
          A(1,r)=\tfrac14\sum_i b_i(1)^r=\sum_i c_i(r).                     \tag{7}
$$
This excludes loss of mass at this edge. It does not yet identify the short signed sum.

## 4. The disc for all exterior powers

The exterior-power comparison and reciprocal-disc method for ordinary traces are from [the earlier spectral comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#3-a-concentrated-clock). Here we need them for the neutral trace, including the restricted range of time exponents and the signed limit below.

For fixed $k$ use the elementary symmetric function
$$
 H_k(q,r)=[z^k]\exp\left(\sum_{j=1}^k
                 (-1)^{j-1}A(jq,r)z^j/j\right).
$$
At real $r>p$ it is a positive sum of $q$ powers of all distinct $k$-fold products. For $\Re q\ge h>1$ its modulus is at most $H_k(h,r)^{\Re q/h}$. For real $q>1$ and $\Re r>p$ it has modulus at most $B^{kq}$. Indeed $|A(jq,r)|\le B^{jq}$ there. Replacing all signs by plus in the exponential produces the coefficient of $(1-B^q z)^{-1}$ to the required order.

We give details of the continuation used here, following the [concentrated disc argument](WILSON_NEUTRAL_DISC.md#3-controlling-the-second-level-as-one-side-grows). Locally bounded compatible holomorphic slices on this cross have holomorphic germs near it. For example on a closed real interval in $q$, take Chebyshev coefficients of the functions on the complex $r$ side. They are locally bounded holomorphic functions of $r$ and are $O(C\rho^{-j})$ at index $j$ on any compact real subinterval inside that side, using a common Bernstein ellipse in $q$. To transfer exponential decay to a small neighborhood of any desired complex $r$ point, enclose it and such a real interval in a bounded domain in the half-plane. Slit the domain at the interval. Apply the two-constants bound for the log modulus, with the harmonic measure of the slit bounded below on a smaller compact neighborhood. The harmonic measure is positive in the interior by the maximum principle and tends to one at interior points of the slit. This gives exponential decay there too, possibly with a smaller exponent. Summing on a smaller ellipse gives the germs, with agreement on overlaps by uniqueness. The same construction applies after exchanging coordinates.

For a continuous closed analytic disc with real center whose boundary stays in the cross under straight contraction toward the center, the logarithmic mean inequality holds for $H_k$ on the boundary. Indeed evaluate $H_k$ along the contracted boundary. Its negative Fourier coefficients vanish for small contractions and the constant coefficient equals the center value. All these identities continue in the real contraction parameter by the local germs and compactness of each boundary. The final boundary function thus extends to a holomorphic function of the disc parameter continuous up to the circle, by Poisson summation, with the prescribed center. This suffices for the logarithmic inequality.

Take $p<p'<t<1$ and $d'=(t-p')/(1-p')$. Put
$$
 w=\frac{1+z}{1-z},\quad a=\sqrt{1-(d')^2},\quad
 P=\sqrt{a^2+(d')^2w^2},\quad Q=\sqrt{(d')^2+a^2/w^2},
 \qquad g_m(y)=\frac{(m+1)y}{m+y}.
$$
Use the roots positive on the real diameter. They have positive real part in the disc. With $0<\eta,\alpha<1,\ T\eta>h$, choose
$$
 q=T[\eta+(1-\eta)g_m(P)],\qquad
 r=p'+\frac{t-p'}{\alpha+(1-\alpha)g_m(Q)}.                              \tag{8}
$$
The reciprocal in the second coordinate allows the anchor $r=1$ to lie **above** the real center $t$. The regularizer $\alpha$ keeps the closed disc finite at $Q=0$. The center is $(T,t)$. On the boundary arc $I$ where $|\Im w|\ge a/d'$, $r$ is real and greater than $p'$. On the complementary arc $q$ is real. At the endpoints use continuity. The half-plane bounds are preserved by contraction.

With normalized angular measure $\nu$, $\Re g_m(P)d\nu$ restricted to $I$ tends to $d'$ times a unit mass at $z=1$. Indeed the total integral is one, the real part tends uniformly to zero on closed portions of $I$ away from the pole, and the complementary integral tends to
$$
       \frac1\pi\int_{-a/d'}^{a/d'}\frac{\sqrt{a^2-(d')^2y^2}}{1+y^2}\,dy
              =1-d'.
$$
The last evaluation follows by $y=(a/d')\sin u$. On $I$, $r$ converges uniformly to the expression with $g_m(Q)$ replaced by $Q$. At the pole this tends to $1$ as $\alpha\downarrow0$.

Apply the logarithmic mean divided by $T$. At the center retain the product of the first $k$ entries to power $T$. On $I$ bound the integrand by $(\Re q/T)\max(-D,\log H_k(h,r)/h)$, elsewhere by $(q/T)k\log B$. At fixed $\alpha,D,h$ let $m\to\infty$, then let $\eta\downarrow0$ with $T\eta>h$, and finally let $\alpha\downarrow0$, $D\to\infty$. This gives
$$
       \log\prod_{i\le k}c_i(t)
           \le (1-d')k\log B+(d'/h)\log H_k(h,1).
$$
Zero products are interpreted by a limit. Send $h\to\infty$, using the leading $k$-fold product, then $p'\downarrow p$. This proves (2). For $t>1$, use $d'=(1-p')/(t-p')$ and $r=p'+(t-p')g_m(Q)$ instead, with the same boundary computation.

## 5. The shorter signed sum

For real $r>p$ retain signs $\sigma_i(r)\in\{\pm1\}$ of the half shift in the axial extraction on the even grid. If signs differ inside a tie only the total signed multiplicity enters a power sum. At the specified $t$, (2) implies
$$
     \sum_{i>1} c_i(t)^q
         \le B^{2q(1-d)}\sum_{i>1}\lambda_i^{dq}\qquad(q>p/d).             \tag{9}
$$
Indeed remove $c\ge1$ from the product of the first $m+1$ levels and use $m+1\le2m$. If two decreasing nonnegative lists satisfy every prefix product comparison then their positive power sums satisfy the same comparison. On finite prefixes take logs. The sum of positive parts above any threshold is the maximum of the partial sums minus the corresponding multiples of that threshold. Integrate against $q^2e^{qx}dx$ in the threshold $x$ to compare the exponentials. Zero entries are allowed with log equal to minus infinity. Increase the prefixes. This proves (9) and, at $q=1$, the first estimate of (3) using (7).

To continue the signed sum, first take real $q\ge1/2$ and complex $r$ with $\Re r>2p$. The rotated reading of (5) gives the holomorphic functions
$$
               G(q,r)=\sum_i\sigma_i(2q)c_i(2q)^{r/2}.
$$
At real $2q\ge1$ the bound $J_{2q}$ controls these sums locally uniformly in $r$ and in bounded real $q$ intervals. For real $r\ge1$ the original reading
$$
                     \sum_i\sigma_i(r)c_i(r)^q                                \tag{10}
$$
agrees on dense real intersections and is holomorphic for $\Re q>p$, by (6). Consequently $G$ is continuous in real $q$ down to $1/2$, locally uniformly in complex $r$. To see this, take any real sequence of selected $q$'s converging to a point of $[1/2,\infty)$. All normal-family limits must agree on the dense real $r\ge1$ by (10), including at the selected endpoint. This defines the extension from the dense set.

The Chebyshev argument in §4, using the common axial bound for real $1<r<2$, now shows that $G(q,t)$ is real analytic for $q>1/2$. For real $q>1$ it agrees with (10) at $r=t$ by (5) and the axial first-power bound. By (9) the series (10) there is holomorphic on $\Re q>p/d$, which includes $1/2$. Therefore they agree down to $q=1/2$, using continuity at the endpoint. In particular
$$
       \sqrt c+\sum_{i>1}\sigma_i(t)\sqrt{c_i(t)}
          =1+\sum_{i>1}\sigma_i(1)\lambda_i^{t/2}.                           \tag{11}
$$
The vacuum signs on both sides are positive. This argument identifies a value by analytic continuation without interchanging a potentially uncontrolled absolute sum and the finite-lattice limit.

## 6. Bounding the terms with negative sign

At the specified shorter spatial period divisible by four, odd momentum indices are different from their own negatives. Reflection in that coordinate pairs all levels of negative shift sign at equal energy. The pairing persists in the limiting ordered sublist by the first-power bound. Write the negative sublist as $w_1,w_1,w_2,w_2,\ldots$. Keeping the first $2m$ of those entries and the vacuum in (2) gives
$$
 \prod_{j=1}^m w_j^2
     \le B^{3m(1-d)}
                \prod_{j=1}^m(\lambda_{2j}\lambda_{2j+1})^d .
$$
The prefix comparison again gives $2\sum_j\sqrt{w_j}\le2B^{3(1-d)/4}\sum_j(\lambda_{2j}\lambda_{2j+1})^{d/4}$. This and (11) prove (3).

The estimates concern limiting spectra under (1). The [application](WILSON_SHIFTED_NEUTRAL_TRACE.md) uses strict slack to return to sufficiently large finite lattices. It does not assume convergence of a continuum field theory.
