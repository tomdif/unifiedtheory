# Recovering opposite-cut information from finite labels on the periodic ring

[Link reveal, §§10–12](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall) · [Thermal information, (6)](WILSON_BULK_TRACE.md#5-energy-counts-and-information-on-the-two-complete-cuts) · [Wall labels](WILSON_WALL_SAMPLING.md) · [Stationary comparison](WILSON_PRESSURE_WALL.md) · [Maxwell control](WILSON_MAXWELL_OBSTRUCTION.md)

For the ordinary Wilson action the mutual information of complete opposite cuts can be recovered, to vanishing additive error, by observing a finite label on each of two short strips **in the same periodic ring**. The labels use only spatial box walls. The result controls the information in rare observations, where total variation alone would not suffice. For an upper test, (6a) also gives a periodic wall comparison without a pressure hypothesis, using the uncompressed walls on both sides. Section 5 relates these estimates to the one-link fitted entropies under a hard restriction.

The proof uses a bounded earlier trace at fixed physical size. It does not prove small information there. Sections 6–7 give a quantitative obstruction to deducing smallness from the short lattice clocks, including the first correction to the Wilson thermal coefficient.

## 1. Statement

Use the four-dimensional periodic isotropic $SU(2)$ Wilson law, all sectors, spatial side $n$ ticks, period $2s$, $s/n$ tending to a fixed positive constant and $b\asymp\log n$. Let $P$ be the stationary transfer on invariant cut functions in Perron units, $z(j)=\operatorname{Tr}P^j$. Write $X,Y$ for the opposite cuts at 0 and $s$. They can be taken modulo gauge since the cut likelihood is separately invariant and the gauges carry no mutual information.

Take the deterministic label $J$ of [the wall sampling estimate (1)–(2)](WILSON_WALL_SAMPLING.md#1-statement) with its $2t=2\lceil b^{1/16}/2\rceil$ and $\delta=n^{-6}$. Put $w=t+h$, where $h$ is the width of the [wall record](WILSON_WALL_STRIP.md#1-the-statement). Apply the same label to the walls of $[t,t+h]$ and $[s+t,s+t+h]$, **both in forward order**. Call the resulting variables $J_1,J_2$. The rule may depend on the regulated law. Each output uses $O(n^3 b^{-3/16}\log^2 b)=o(n^3)$ bits under the short trace bound in that estimate. This counts output length only.

Assume the quoted wall and sampling estimates and
$$
                         z(s-w)\le B<\infty .                       \tag{1}
$$
For instance use a common reference pressure bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions) strictly below the shortest physical length in (1). The reference and comparisons must use the same actual bare parameter. Monotonicity of the pressure and subtraction of at least the bulk for the Perron slope then give (1) on a fixed compact range of these geometries. There is no uniformity in arbitrarily large physical size here.

Let $\epsilon\le n^{-3+o(1)}$ be the error in the wall estimate. Write $\tau=\sqrt{w/s+\epsilon+\delta}$. We claim
$$
 \boxed{\quad |I(X;Y)-I(J_1;J_2)|\le C_B\,\tau\log(e/\tau)
                                      =n^{-1/2+o(1)}\quad}          \tag{2}
$$
for large $n$, with the last rate understood as an upper bound. Both informations are taken on the actual ring. The two labels use links beyond the initial cuts, so the assertion has an absolute value.

For $n=4s$ an upper limit on $I(J_1;J_2)$ strictly below $-\tfrac12\log(0.9369)$ would suffice for the [one-size conclusion](WILSON_ENTROPY_SEED.md#1-results) via (2) and the ordinary affinity inequality. For a physical implication use a bounded physical size under the [field hypotheses](WILSON_ENTROPY_SEED.md#8-applying-the-criterion). As usual we take the mesh limit at each fixed size first.

## 2. Two auxiliary laws on complete strips

As reference take two **independent stationary** strips of width $w$, including their initial and final cuts $(X,X')$, $(Y,Y')$. Work with gauge orbits. Write $G_j$ for the density kernel of $P^j$ in the stationary cut law. With expectations under this reference put
$$
 a=G_{s-w}(X',Y),\qquad b_*=G_{s-w}(Y',X),\qquad c=G_s(X,Y),
 \qquad Z=z(2s),\quad Z'=z(2s-2w).
$$
The density of the actual strips is $ab_*/Z$ by the transfer product around the ring. The stationary Perron endpoint factors cancel on gluing. Conditional on $X,Y$, the two factors are independent with conditional means $c$, by the Markov property. Also $\|a\|_2^2=\|b_*\|_2^2=Z'$ and $\|c\|_2^2=Z$. Thus the law with density $c^2/Z$ has the same initial cut pair as the actual strips, followed by independent local channels on either side. Its mutual information between the strips equals $I(X;Y)$. The total variation distance of these laws is at most
$$
 d_1=\tfrac12(1+\sqrt{Z'/Z})\sqrt{Z'/Z-1},                         \tag{3}
$$
by expanding $ab_*-c^2$ and applying Cauchy–Schwarz with $\|a-c\|_2^2=\|b_*-c\|_2^2=Z'-Z$.

The second auxiliary density is $g^2/Z_g$ where $g=\mathbb E[c\mid J_1,J_2]$ under the independent reference, $Z_g=\|g\|_2^2\ge1$. Under this density the mutual information between strips equals the information of the labels since the conditional laws given the labels are independent and local. Its affinity with $c^2/Z$ equals $\sqrt{Z_g/Z}$ by orthogonal projection. Hence their total variation distance is at most $d_2=\sqrt{1-Z_g/Z}$.

To bound the projection loss let $U_J f=\mathbb E[f(X)\mid J_1]$ under stationarity. Project on the two sides successively. The projections commute and their joint loss is at most the sum of the individual squared losses. Expanding $G_s$ in an orthonormal basis $f_i$ of eigenfunctions with positive eigenvalues $\lambda_i$ gives
$$
  Z-Z_g\le 2\sum_i\lambda_i^{2s}(1-\|U_J f_i\|_2^2)
   \le 2[Z-z(2s+2h+4t)+(2\epsilon+\delta)Z].                      \tag{4}
$$
Indeed the label estimate gives $\|U_J f_i\|_2^2\ge(\lambda_i^{h+2t}-\epsilon)_+^2-\delta$. No assertion about a stationary posterior on the actual ring is needed.

For $v>u>r>0$, $z(u)-z(v)\le(v-u)z(r)/(e(u-r))$ by $1-e^{-x}\le x$ and $x e^{-x}\le1/e$. With $r=s-w$ in (3)–(4) and $Z\ge1$ we obtain $d_1+d_2\le C_B\tau$. This would give total variation control by itself. The next step is needed because the label alphabet grows with the cutoff.

## 3. A uniform information tail

Here is a direct order-$3/2$ estimate also applicable to the projected law. For a joint probability density $f$ against a product reference with marginal densities $f_1,f_2$, let $A$ be the integral operator with kernel $\sqrt f$. Then
$$
        \int\frac{f^{3/2}}{\sqrt{f_1f_2}}\le \|A\|_1,                \tag{5}
$$
where the norm is the sum of singular values. Ignore rows or columns of zero mass. The kernel $f/\sqrt{f_1f_2}$ is a contraction by Cauchy–Schwarz for its joint law. Truncating its entries from above preserves this bound by nonnegativity, and on probability reference spaces the truncated kernels are Hilbert–Schmidt. Pair with $A$ by trace duality and take monotone limits. For the ordinary opposite cuts this recovers the exponent $1/2$ of [the general estimate (6)](WILSON_BULK_TRACE.md). Positivity as an operator is unnecessary for (5).

Consider on the two strips the four densities
$$
    f_a=a^2/Z',\quad f_b=b_*^2/Z',\quad f_c=c^2/Z,\quad f_g=g^2/Z_g.
$$
For the first two the norm in (5) is at most $z(s-w)/\sqrt{Z'}$ because lifting the cut arguments to their own strip is isometric. For $f_c$ use $z(s)/\sqrt Z$. For $f_g$ use $z(s)/\sqrt{Z_g}$ since each conditional projection acts by a contraction on its side. Thus all four bounds are at most $B$.

For each side take as new reference the average of its four marginals. Against the product of these two references the $3/2$-power integrals of the four new densities are at most $4B$, since each original marginal is at most four times the average. For the actual law use
$$
             ab_*/Z\le (Z'/Z)(f_a+f_b)/2 .
$$
Its $3/2$-power integral is at most $4B(Z'/Z)^{3/2}$. The same bounds hold on passing separately to the labels or to either marginal by Jensen. These bounds concern the **common** product reference. Using a different product in each entropy comparison would need additional justification.

## 4. Continuity at growing alphabets

For two densities $f_0,f_1$ under one probability measure with $\int f_i^{3/2}\le C$, $C\ge4$, let $d\le1/4$ be their variation distance. Then
$$
 \left|\int f_0\log f_0-\int f_1\log f_1\right|
       \le h_2(d)+2d\log(C/d^{3/2}),                               \tag{6}
$$
where $h_2$ is binary entropy in nats and the bound is zero for $d=0$. Decompose the laws into their common minimum and the two remaining densities, of masses $1-d,d$. The relative entropy of either mixture lies between the weighted mean of the two constituent relative entropies and that mean minus $h_2(d)$, by the chain rule with the mixture label. Each normalized remainder $r$ has entropy cost between zero and $2\log\int r^{3/2}\le2\log(C/d^{3/2})$ by Jensen.

Mutual information equals the entropy cost of the joint law against any product reference minus both marginal costs. Apply (6) to these three terms, using §3 and contraction of variation. Compare the actual **labels** to the labels under $f_g$, with distance at most $d_1+d_2$. Compare the **strips** under $f_g$ and $f_c$, with distance at most $d_2$. The equalities of informations in §2 now give (2). This controls the sum over a whole cut without a factor for the number of basis states, bins or exposed links.

### A one-sided estimate with no earlier pressure hypothesis

For an upper test one can instead use the full wall records, now on **both sides** of each cut. Use the same spatial walls on $[-h,0]$ and $[0,h]$, and translate this union by $s$ for the other record. Call the two raw records $R,S$, with $s>2h$. Use the good-strip cross-ratio bound $\omega=n^{-3+o(1)}$ and failure probability $\eta=n^{-\omega(1)}$ decaying faster than any fixed inverse power, as in [the periodic wall comparison](WILSON_WALL_BIT.md#correlations-of-the-predictions). Then, without (1),
$$
 -n^{-6+o(1)}\le I(R;S)-I(X;Y)
       \le 2\log\frac{z(2s-4h)}{z(2s)}.                           \tag{6a}
$$
The left side means a lower bound by the negative of a quantity at most $n^{-6+o(1)}$. Thus an upper estimate on this wall information loses only the small **left** error for the test. The price is that these full records can be larger than the original cut. Gauge orbits give identical informations by separate gauge invariance on disjoint sets of vertices.

For the lower bound condition on $R$ and separate the remaining free links of $X$ from the exterior beyond $[-h,h]$, including the outer boundary cuts. Integrate the other hidden links in each half-strip. When both halves are good their conditional kernels $K(x,u)$ have log cross ratio at most $\omega$ between the free inner and outer endpoint coordinates. Replacing each by $K(x,u_0)K(x_0,u)/K(x_0,u_0)$ at arbitrary reference coordinates gives a product law after normalization. The conditional density relative to that product lies in $[e^{-4\omega},e^{4\omega}]$. The conditional information of $X$ and the exterior is therefore at most $(e^{4\omega}-1)^2$, using relative entropy to the product and then chi-squared. On a bad record one still pays at most $Cb n^3$ in relative entropy. Indeed replacing the free central links by the identity **in the action** affects only their incident plaquettes, at cost at most $Cb n^3$ in the log density. This separates the central variables with product Haar law and the other links, with another such cost on normalization. The two failure probabilities sum to at most $2\eta$. Consequently $I(X;Y\mid R)$ and $I(R;Y\mid S)$ are each at most $(e^{4\omega}-1)^2+Cb n^3\eta$. Now use $I(X;Y)\le I(R;S)+I(X;Y\mid R)+I(R;Y\mid S)$.

For the upper bound use the complete strips of width $2h$ centered at $X,Y$. Under two independent stationary reference strips let $X_\pm,Y_\pm$ be their respective outer cuts and put $a=G_{s-2h}(X_+,Y_-)$, $b_*=G_{s-2h}(Y_+,X_-)$, $c=G_s(X,Y)$. Again $a,b_*$ are conditionally independent given $X,Y$ with means $c$, since the forward and backward stationary paths are independent given their central cut. The actual strip density is $ab_*/Z$ and the auxiliary density $c^2/Z$ keeps the same central pair with independent stationary extensions. Their relative entropy, actual against auxiliary, is at most $2\log[z(2s-4h)/Z]$. Indeed under the actual law the expectation of $a/c$ equals $\mathbb E_{\rm ref}a^2/Z=z(2s-4h)/Z$ by integrating $b_*$ conditionally. Apply Jensen to the two logs. This relative entropy dominates the excess information of the complete strips over their central pair by the chain rule, since subtracting the two marginal extension costs gives precisely that excess. Data processing proves (6a). The same proof on the forward strips of §2 bounds $I(J_1;J_2)-I(X;Y)$ above by $2\log[z(2s-2w)/Z]$.

## 5. Hard restrictions and the fitted one-link information

Use the notation of [the restricted slab test, §12](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs). Write $P_0$ for the unrestricted ring, $Q$ for its law on $(X,Y)$ and $Q^G$ for the same pair after requiring the restriction on both half-rings. With $A=P^s$ and the retained kernel $0\le G\le A$ in the same coordinates put
$$
 r=G/A,\quad p=\mathbb E_Q r^2,\quad
 e^2=\mathbb E_Q(1-r)^2=\|A-G\|_2^2/\|A\|_2^2,\quad
 D=D(Q^G\Vert Q).
$$
Thus $dQ^G/dQ=r^2/p$ and $p\ge(1-e)^2$. The ratio $r$ is unchanged on conjugating to stationary coordinates. For the degree in that test and $I=I_Q(X;Y)$,
$$
 \boxed{\quad F_d\le D+\zeta+\frac{I+2e\sqrt{2I}}p .\quad}           \tag{7}
$$
In particular the right side can use the upper bound $I(J_1;J_2)+C_B\tau\log(e/\tau)$ from the original ring. This estimate deals with the change of the fitted moments when histories are discarded. It still needs a bound on the retained information.

To check (7), let $i=\log[dQ/d(Q_X\otimes Q_Y)]$. The unpinned fitted entropy in the chain rule exceeds the unpinned true entropy by at most $D(Q_X^G\Vert Q_X)+\zeta$, by using the unrestricted approximants of §12. The pinned error is nonnegative. Expanding $I_{Q^G}$ against the unrestricted product law therefore yields
$$
 F_d\le D+\zeta+\mathbb E_{Q^G}i-D(Q_Y^G\Vert Q_Y).
$$
The information density can be negative, but
$\mathbb E_Q e^{-i}=1$ gives $\mathbb E_Q(i_-)^2\le2I$ from $e^{-x}-1+x\ge(x_-)^2/2$. Since $1-r^2\le2(1-r)$, removing the negative contributions raises the numerator $\mathbb E_Q r^2 i$ by at most $2e\sqrt{2I}$.

For clarity the small cut-entropy penalty here can be bounded by $D\le-\log(1-2e^2)$ when $2e^2<1$. Indeed $r^2\log r^2\le3r^2-4r+1$ for $0\le r\le1$ by differentiation. Taking the expectation gives $D\le1-(1-2e^2)/p-\log p$, maximized at $p=1-2e^2$. This is the cut penalty. The full retention cost $\kappa=-\log p$ in the original test can be larger.

With no restriction, $|F_d-I|\le\zeta$. Consequently (2) recovers the entire fitted sum up to $\zeta+o(1)$ without evaluating the conditional one-link densities at all. If $e\to0$ at fixed physical size then $F_d$ on the restricted ring has the same property. Indeed $p\to1$ and the restricted cut density is at most $1/p$ times the original. The $3/2$ bound of §3 for $f_c$ applies to the initial cuts, so (6) gives $I_{Q^G}-I=o(1)$. Now use (19) of the restricted test.

## 6. What the earlier pressures do control

At any even integer period $m$ write $Y(m)=\log z(m)$ and $I_m$ for the ordinary opposite-cut information. By [the pressure and entropy bounds (6)](WILSON_BULK_TRACE.md#5-energy-counts-and-information-on-the-two-complete-cuts),
$$
                 Y(m)\le I_m\le Y(m)-mY'(m)\le 2Y(m/2)-Y(m).      \tag{8}
$$
The last bound follows from convexity, using spectral powers for the derivative. In the short-clock regime of [the thermal estimate](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review), $m=b^{\gamma+o(1)}$ with $0<\gamma<1/4$, $V=n^3$, $A_0=\pi^2/15$,
$$
             A_0-o(1)\le (m^3/V) I_m \le 4 A_0+o(1).              \tag{9}
$$
Indeed $m^3Y(xm)/V\to A_0 x^{-3}$ for fixed $x>0$ by rounding and monotonicity. Its derivative at one converges by squeezing the convex functions between secants. In contrast, on a fixed physical shape (1) gives $I_{2s}\le2\log B$. Neither result shows that the latter constant is small.

A consequence of a **successful** seed clarifies the order of the missing estimate. Suppose for some $n_0$ the [one-size purity condition](WILSON_ENTROPY_SEED.md#1-results) holds at this same coefficient, with the required starting tick count. Put $g=1/(60n_0)$. On any spatial cube of side $L$ divisible by four with $L/2\ge7(2n_0)/6$, the complete-cut information at the target period $L/2$ satisfies
$$
                    I_{L/2}\le4096\,e^{-gL/4}.                    \tag{10}
$$
To see this take $u=L/4$. At time $u$ on the spatial cube of side $2u$, the second row of [the trace estimate, §7](WILSON_ENTROPY_SEED.md#7-an-upper-bound-for-all-slab-readings) gives $Y_{\rm old}(u)\le32 e^{-gu}$. Enlarge each spatial side from $2u$ to $4u$ at the same time. In one enlargement,
$$
 Y_{\rm new}(u)\le2Y_{\rm new}(u)-Y_{\rm new}(2u)
                  \le4Y_{\rm old}(u)-Y_{\rm old}(4u).
$$
The last inequality uses the spatial power bound on the numerator and exchange of time with the changed spatial length in the denominator. The Perron subtractions cancel separately on each side. Three enlargements and (8) give (10). Thus a seed would suppress even the full Shannon information on all sufficiently enlarged targets. This does not supply the initial seed.

## 7. A gapless gauge model with both short-clock coefficients

Consider **three independent copies** of the compact Maxwell lattice integral in [§§2–4 of the gauge comparison](WILSON_MAXWELL_OBSTRUCTION.md#2-lattice-measure-and-exact-unfolding), with one fixed stiffness $\beta>0$. It has local gauge invariance, axis exchange, a positive transfer in each direction, the common bulk subtraction and a bounded reference pressure at fixed physical lengths. Its cut includes the closed spatial integer faces. It uses Abelian fields with a closure constraint. The stiffness is fixed, and $b$ below indexes sizes and clocks only. We compare pressure and information estimates, without identifying its action or one-link conditionals with the Wilson ones.

For a spatial cube of side $n$ in ticks let $\omega(p)=2\operatorname{arsinh}(\sqrt{4\sum_i\sin^2(p_i/2)}/2)$ and $\Theta(a)=\sum_{j\in\mathbb Z}e^{-a j^2}$. Formula (6) of that comparison gives the exact Perron log trace
$$
 Y_{\rm M}(m)=-6\sum_{p\ne0}\log(1-e^{-m\omega(p)})
          +9\log\Theta(m/(2\beta n))+9\log\Theta(2\pi^2\beta m/n).
$$
Here $p$ runs over the spatial momentum grid. For $1\le m\le n$,
$$
 \frac{Y_{\rm M}(m)}{n^3}
  =-6\int_{[-\pi,\pi]^3}\log(1-e^{-m\omega(p)})\,\frac{d^3p}{(2\pi)^3}
      +O_\beta\left(\frac1{n^2m}+\frac{1+\log(n/m)}{n^3}\right).      \tag{11}
$$
Indeed the two theta terms use $\Theta(x)\le1+\sqrt{\pi/x}$. In the cell around zero and its fixed number of immediate neighbors the logarithmic singularity costs $O(n^{-3}(1+\log(n/m)))$, including nonzero samples there. Elsewhere the Hessian of the integrand is bounded by $C|p|^{-2}e^{-c m|p|}$ in principal coordinates. This follows by differentiating and using $\omega\ge c|p|$, bounded gradient and $|\nabla^2\omega|\le C/|p|$. Midpoint cancellation on each cell gains $n^{-2}$ and the sum of cell volumes times this Hessian bound is $O(1/m)$ by radial shells.

Take $n\ge2\lfloor\sqrt b/\log^{40}(2+b)\rfloor$ as in the thermal calculation. For $m=b^{\gamma+o(1)}$, $0<\gamma<1/4$, the error in (11) is within the $\widetilde O(m/b)$ accuracy of [the Wilson trace formula (2a)](WILSON_THERMAL_COUNT.md#2-the-first-lattice-correction). For $0<\gamma<1/6$ the two coefficients therefore agree,
$$
           \frac{m^3}{n^3}Y_{\rm M}(m)
                =\frac{\pi^2}{15}+\frac{8\pi^4}{315m^2}+o(m^{-2}).
$$
This uses the same dispersion integral as in that formula. The theta factors do not affect either coefficient.

Nevertheless at $n=4s$ a **single nonconstant oscillator** already violates the purity target. Set $\omega_1=2\operatorname{arsinh}(\sin(\pi/n))$ and $q=e^{-2s\omega_1}\to e^{-\pi}$. Its geometric spectrum contributes exactly $(1-q)/(1+q)$ to the purity. All other factors can only lower the product. Thus
$$
 \limsup \Pi_s\le \tanh(\pi/2)<0.918<0.9369,\qquad
 \liminf I_{2s}\ge-\log(1-e^{-\pi})>0.044.
$$
The information bound follows from the first inequality in (8), or directly by pairing the normalized square root of the joint density with the two marginal square roots. The failure persists if all the electric and magnetic theta factors are omitted from the spectral comparison. It does not depend on topological degeneracy or an unbounded number of species. The physical oscillator energy is $2\pi/L$ on a spatial cube of physical length $L$.

The obstruction shows why the pressure data used here, including the first lattice correction, leave the smallness of the Wilson information unresolved. A proof using genuinely non-Abelian conditional dynamics could distinguish these theories. No such estimate or proof of a Wilson gap is given here.
