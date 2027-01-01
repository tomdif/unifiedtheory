# Chordal link comparison, an explicit gap and a bound on the whole trace

[Single-link argument](WILSON_LINK_INFLUENCE.md) · [Response window](WILSON_RESPONSE_WINDOW.md) · [Wave 8 tubes](mass_gap_swarm_20261221/route_b_affinity/WAVE8_SHARP_W1_AND_MULTI_STAR.md) · [Wave 9 sensitivity](mass_gap_swarm_20261221/route_b_affinity/WAVE9_JOINT_BLOCK_AND_4D_BRIDGE.md) · [Row checks](scripts/wilson_link_diameter.py) · [Record](data/wilson_link_diameter.json) · [Star comparison](WILSON_STAR_GAP.md)

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson integral, all sectors, probability Haar, with weight $e^{\beta\operatorname{Re}U_p}$ per face in unit quaternions. Write $V$ for the spatial volume in sites, $P$ for the transfer divided by its largest eigenvalue, $z_s=\operatorname{Tr}P^s$ and $\gamma$ for the gap in lattice units. For $0\le\beta\le0.413$ a longer line-shaped block improves the gap. A shorter one controls the trace at smaller times. Combining the two gives a stronger bound on low-energy signals.

| Line length $k$ | Minimum spatial side | Gap $\alpha$ | Spatial row ceiling | Temporal row ceiling |
|---:|---:|---:|---:|---:|
|120|123|0.060|0.999983312|0.999905094|
|256|259|0.105|0.999933574|0.999685775|
|512|515|0.120|0.999934521|0.999606039|

* For every spatial triple in a row and integer $s\ge2(k+4)$,
$$
 \boxed{\displaystyle \gamma\ge\alpha,\qquad
   \log z_s\le192\beta s V e^{-\alpha(s/2-k-3)}.}                 \tag{1}
$$
* In an even ring of length $m\ge2(k+4)$ on a spatial cube of side $2m$, the [ordinary response](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove) satisfies
$$
 \boxed{\displaystyle
 W_m=m\sqrt{\operatorname{Cov}(M_0,M_{m/2})}
       \le192m^4 e^{-\alpha(m/4-(k+3)/2)} .}                     \tag{2}
$$
For $m\ge10000$ the right side with $k=512$ is below $10^{-98}$. This whole coefficient interval contributes zero to all three excess tests in the window argument.
* On the four-cube of integer side $L\ge10000$ put $g_*=0.089$. Every real reading $|F|\le1$ on a slab of width $w$ with $0\le2w<L$ satisfies
$$
 \boxed{\displaystyle
 \nu_{F-\mathbb E_L F}((-\infty,g_*))
         \le 4 e^{-g_*(L-2w)} .}                                \tag{3}
$$

The chordal coefficient and the line-shaped block come from the Route B calculations linked above. We give a direct proof of the coefficient by a flux on the ball, derive the block comparison for Lipschitz functions, and verify the **actual time weights** of the responses inside the block. Charging every response for the diameter of the whole block would lose most of the rate. To estimate the trace we compare step means on two periods, which allows arbitrary boundary laws on a common open slab. The proof does not use the conditional estimates in Route C.

The point here is the explicit rate and trace control. [Wave 10](mass_gap_swarm_20261221/route_b_affinity/WAVE10_BEYOND_HAAR_AND_HDBULK.md) considers higher couplings for the gap via a further block argument. The fixed interval in (1) does not reach the diverging bare coefficients of the continuum problem.

## 1. One flux suffices for the chordal estimate

Distances on unit quaternions are Euclidean chords. Write $\mu_h(d\omega)\propto e^{h\cdot\omega}d\sigma(\omega)$ on $S^3$. For unit $u$, put
$$
   Z(H)=\int_{S^3}e^{H u\cdot\omega}d\sigma(\omega),
   \qquad m(H)=Z'(H)/Z(H),
$$
where $\sigma$ is area measure. If $f$ is chord-Lipschitz with constant one, $H=|h|$ and $|e|=1$, we claim
$$
  \left|\partial_e\int f\,d\mu_h\right|
       \le m(H)/H\le1/4.                                        \tag{4}
$$
Use the continuous limit at zero. This is the part of [W9-1B §1.2](mass_gap_swarm_20261221/route_b_affinity/WAVE9_JOINT_BLOCK_AND_4D_BRIDGE.md) needed here. The proof below avoids estimating a Steklov spectrum.

Take $h=Hu$ and write $y=r\omega$ on the unit four-ball. Integrating the divergence of $e^{H u\cdot y}u$ gives
$$
        Z'(H)=H\int_0^1 r^3 Z(Hr)\,dr .
$$
Since $Z$ is even and nondecreasing for positive arguments, this proves the second bound in (4). Differentiation after the change of variable $s=Hr$ gives $Z''(s)+3Z'(s)/s=Z(s)$.

Define a smooth vector field
$$
         F(y)=\frac{Z(Hr)u-Z'(Hr)\omega}{Z(H)}.
$$
Smoothness at zero follows by the even power series for $Z$. The weighted divergence $\operatorname{div}(e^{h\cdot y}F)$ is zero. Indeed the two terms containing $H Z'(Hr)u\cdot\omega$ cancel, and the remaining numerator after removing the weight is $HZ(Hr)-HZ''(Hr)-3Z'(Hr)/r$. The outward component on the sphere is $u\cdot\omega-m(H)$. For $e=c u+v$, $v\perp u$, the field $F_e=cF+v$ thus has zero weighted divergence and normal component $e\cdot\omega-\mathbb E_{\mu_h}(e\cdot\omega)$. At each radius the angular law under this weight is $\mu_{Hr u}$. It has mean $m(Hr)u$, so the cross term with $v$ integrates to zero, and
$$
   \mathbb E|F_e(r\omega)|^2
     = c^2\frac{Z(Hr)^2}{Z(H)^2}\big(1-m(Hr)^2\big)+|v|^2\le1 .
$$

Extend $f$ by $\inf_\omega(f(\omega)+|y-\omega|)$ on Euclidean space and smooth by convolution with positive probability mollifiers. These extensions converge uniformly on the sphere and have gradient norm at most one. Integration by parts gives the centered covariance with $e\cdot\omega$ as the limit of integrals of the gradient dotted with $F_e$ against $e^{h\cdot y}dy/Z(H)$. By the angular bound the absolute value is at most the ball mass $m(H)/H$. This covariance is exactly the field derivative. For $e\perp u$ the linear test $f=e\cdot\omega$ attains the first bound since $F_e=e$. In particular $1/4$ is sharp.

Integrating along the field segment bounds the expectation difference by $|h-h'|/4$. In the Wilson measure a staple product changes by precisely the chord displacement of a single varied factor, since multiplication and inversion are isometries. Thus each shared plaquette contributes at most $g=\beta/4$ to the matrix of single-link Lipschitz influences. With the [time weights of the single-link comparison](WILSON_LINK_INFLUENCE.md#2-comparison-with-exponential-time-weights), the one-link test would already give a positive exponent for $18g<1$. We next improve this by resampling tubes.

## 2. One tube and its exterior

Use a straight segment of $k$ consecutive vertices from a row of the table along any lattice axis. Its block consists of **all incident links**. On the ordinary lattice it has $7k+1$ links. The construction below is local, so it also works in an unwrapped time interval and on spatial periods at least $k+3$. For a function $F$ let $c_i(F)$ be its Lipschitz constant in coordinate $i$ with all others held fixed, taking the supremum over those other coordinates. Let $T$ replace the block by its conditional Wilson law and act on functions by averaging.

In the canonical tube along axis zero, the $k-1$ internal axial links form a tree. The remaining $6k+2$ legs consist of six signed transverse legs at each level and the two outward axial legs at the ends. The graph with adjacency matrix $A$ on the legs has these edges:

1. At each level, two transverse legs of different axes are adjacent. Each pair gives one face with two exterior links.
2. Consecutive levels join equal signed transverse legs. Their face has one exterior link and one internal axial link.
3. Each outward endpoint leg joins all six transverse legs at that end, with two exterior links per face.

These exhaust the incident plaquettes by inspecting the two directions at each internal vertex. The graph is six-regular. Exterior links have multiplicity one, with total $24k+6(k-1)+24=30k+18$. The [checker](scripts/wilson_link_diameter.py) also enumerates their distinct midpoints. For example at one vertex $x$ with signed directions $u,v$, the two outside midpoints are $x+u+v/2$ and $x+v+u/2$. On a longitudinal face they are replaced by the one midpoint at the signed transverse neighbor plus half an axial step.

Fix an exterior link $f$ whose unique incident block face pairs legs $a,l$. One may set the internal axial links and $l$ to one by gauge changes on the $k$ internal vertices. This is a tree rooted at the external end of $l$. Haar measure in these variables becomes product Haar on the vertex frames and remaining legs. Indeed the transformation from the tree links to the successive frames is triangular along the rooted tree, with each step a translation or inversion. The other link transformations at fixed frames preserve Haar. Every incident weight now depends only on the remaining legs and the fixed exterior. The frames are independent Haar and are integrated when evaluating $F$, preserving the bound $c_i(F)$ for each remaining leg. This also handles functions depending on the original tree links. The gauge choices at internal vertices change no exterior link.

Each face now couples at most two legs, with one factor per leg, and changing $f$ changes just a single field term at $a$. For the two reduced laws with exterior difference $\delta$ in the chord at $f$, the expectation difference of a common test $F_0$ of the reduced variables is bounded by
$$
         g\delta\sum_{i\ne l}[(I-gA_{\widehat l})^{-1}]_{ia} c_i(F_0).
                                                                    \tag{5}
$$
Here the hat deletes $l$. To check this directly, let $H,H'$ be the two uniform single-leg heat-bath averages on the $r=6k+1$ remaining variables, with respective invariant laws $\pi,\pi'$. By (4) the coordinate constants of $H F_0$ are bounded componentwise by
$$
          \big[(1-1/r)I+(g/r)A_{\widehat l}\big] c(F_0).
$$
For the updated coordinate the dependence disappears, and changing any other coordinate first costs its direct variation and then the conditional law variation. Also $|(H-H')F_0|\le(g/r)\delta c_a(F_0)$. Write $(\pi-\pi')F_0=(\pi-\pi')H F_0+\pi'(H-H')F_0$ and iterate. The residual tends to zero since the displayed matrix has row sums at most $1-(1-6g)/r<1$ and the oscillation is at most twice the sum of coordinate constants. The geometric series gives (5).

Average (5) and its version deleting $a$. Write $G=(I-gA)^{-1}$ and set $M_{if}=0$ on internal axial links. For legs the resulting coefficient is
$$
 M_{if}=\frac g2\left[
    G_{ia}\left(1-\frac{G_{la}}{G_{aa}}\right)
    +G_{il}\left(1-\frac{G_{al}}{G_{ll}}\right)\right].           \tag{6}
$$
For example the column with $l$ deleted, extended by zero, is $G_{ia}-G_{il}G_{la}/G_{ll}$, by multiplying by $I-gA$ off $l$. This also proves that $M$ is nonnegative and entrywise nondecreasing in $g$ by the deleted Neumann series. We may use $g=413/4000$ in the comparison throughout the stated interval.

For an exterior $f$ the variation of $TF$ includes the original variation of $F$ in $f$. Thus
$$
 c_f(TF)\le c_f(F)+\sum_{i\text{ in block}} M_{if} c_i(F).
                                                                    \tag{7}
$$
For unrelated outside links use $M=0$. For links inside the block $c_i(TF)=0$. The deletion can be chosen separately for each varied exterior coordinate because the operator $T$ is always the same conditional expectation.

## 3. Exponential weights on the actual link midpoints

In the infinite lattice a fixed link belongs to $k+1$ blocks along its axis and $2k$ along each other axis, for $7k+1$ in all. Let $t_i$ be midpoint time. For either sign, for any fixed link $i$,
$$
    \frac1{7k+1}\sum_{\text{blocks containing }i}\sum_f
          M_{if}\, e^{\pm\alpha(t_f-t_i)} <0.99999 .             \tag{8}
$$
Here the exterior sum and $M$ use the block being counted. We give the details of the finite certificate for this strict inequality.

For canonical leg $i$ write $p_i$ for its midpoint and $u_i$ for its axis. For each possible time coordinate $\tau$ of the canonical block compute
$$
     r_{i\tau}=e^{\mp\alpha p_{i\tau}}
                  \sum_f M_{if} e^{\pm\alpha p_{f\tau}} .
$$
For a temporal target in (8) the numerator is $\sum_i r_{i,u_i}$. For a spatial target it is $\tfrac13\sum_i\sum_{\tau\ne u_i}r_{i\tau}$. To see the multiplicities, take all 24 coordinate permutations of the canonical block. They list every physical direction six times. Each link of the permuted block parallel to the target determines a unique translation onto it. In the temporal case each canonical leg maps to that direction six times. In the spatial case each leg and each different time coordinate have two such permutations. Internal axial links contribute zero. The same counts hold with finite spatial periods in the stated range.

The [certificate](scripts/wilson_link_diameter.py) uses scale $S=2^{40}$ and computes lower bounds $h_{ia}/S$ on $G_{ia}/G_{aa}$. Keep $h_{aa}=S$ and check off the diagonal
$$
              h_{ia}\le g\sum_{j\sim i} h_{ja}.
$$
The true ratio has equality, and the comparison follows by the contraction $6g<1$. The integers are between zero and $S$ and the largest numerator in the signed 64-bit calculation is at most $6\cdot413 S<2^{63}$. For each $\tau$ and sign, initialize a source vector to zero. For each exterior link pairing $a,l$ add
$$
   \frac g2 e^{\pm\alpha p_{f\tau}}(S-h_{la})
$$
at $a$, and add the exchanged expression at $l$. Round the complete vector upwards to integers $v$. Check a nonnegative integer supersolution $U\ge v+gAU$ by integer arithmetic. Thus $U_i/S$ bounds the inner sum in $r_{i\tau}$ from above by (6). Exponentials and the final sums use outward Arb bounds. Both signs give the ceilings in the [table](data/wilson_link_diameter.json). For memory efficiency the hitting columns are handled in batches, each extended by zero outside a neighborhood of its targets. Zero entries outside satisfy the subsolution inequality automatically. For numerical stability the exponents can use a shifted origin common to numerator and denominator, which cancels exactly. The iteration counts just produce candidates. The verified one-sided inequalities are sufficient.

## 4. Comparing two laws on a common slab

Unwrap the lattice in time. Use all links with midpoint time $|t|<R$ and call the sublist $|t|<R-k-2$ the core. The time origin can be at a half tick. Consider two laws on this slab which are invariant under the block heat baths for every block whose links and exterior lie inside the slab. These can for example be marginals of Gibbs laws on different temporal periods, or conditional laws with data pinned outside. Every block containing a core link is admissible since all its incident midpoints and exterior are within $k+2$ ticks of the link.

Write $P_0$ for the uniform average of all $J$ admissible block heat baths. Use the weight
$$
      H(t)=2e^{-\alpha(R-k-2)}\big(e^{\alpha t}+e^{-\alpha t}\big).
$$
Outside the core it is at least two. For every test depending only on the core, (7) and (8) give
$$
 \sum_i H(t_i)c_i(P_0 F)\le
 \left(1-\frac{7k+1}{J}(1-0.99999)\right)\sum_i H(t_i)c_i(F).
                                                                    \tag{9}
$$
Indeed for each core coordinate the old cost disappears in all $7k+1$ updates containing it. The replacement contributions are (8) separately on each exponential. Only the input test in (9) needs to depend on the core.

Let $D$ be the supremum of absolute differences of expectations for real core tests with weighted sum of constants at most one. It is finite by compactness and the positive minimum weight. For a general Lipschitz function $G_0$ on the slab take its supremum over the noncore variables. This core function has coordinate constants at most the corresponding constants of $G_0$. The residual has range in $[-2\sum_{i\text{ outside core}}c_i(G_0),0]$. Thus the difference of expectations of $G_0$ is at most $\max(D,1)\sum_i H(t_i)c_i(G_0)$. Apply this to $G_0=P_0 F$ and use invariance and (9). Taking the supremum proves $D\le1$ since the factor in (9) is strictly below one. This argument imposes no contraction on incompletely covered links at the boundary. The application always has a nonempty core.

## 5. Step means, transfer and trace

Write $M_i$ for the sum of temporal real plaquettes at step $i$ plus half the spatial plaquette sums on its two ends. Denote its mean in a ring of length $s$ by $\mu_s$. Put the origin at the center of step zero and take $R=s/2-1/2$. For $s\ge2(k+4)$ the links supporting $M_0$ are in the core, at $|t|\le1/2$. The open interval fits in each of the $s$ and $2s$ rings. All retained blocks have identical update rules on the common list. For even $s$ all links supporting the opposite step are outside the slab. Thus §4 applies both to the comparison of these two periods and to two boundary values of the opposite step's links in the $s$ ring.

A real plaquette is one-Lipschitz in each of its four links. The total coefficient in $M_0$ is $6V$, so $\sum_i c_i(M_0)\le24V$. On its support $H\le4e^{-\alpha(s/2-k-3)}$. Hence
$$
   |\mu_s-\mu_{2s}|\le96V e^{-\alpha(s/2-k-3)} .
$$
The same bound holds for the oscillation of the conditional mean of $M_0$ given the opposite links. Multiply by $6V$ for the covariance upper bound. Its nonnegativity is the [two-insertion identity](WILSON_LOCAL_SUPPRESSION.md#2-the-entropy-gradient-at-one-integer-clock). Taking $V=(2m)^3$ at $s=m$ proves (2).

For the gap use a ring of length $2l$ and condition on the spatial cut at time $l$. Put the origin at time zero and take $R=l-1/2$. For any fixed Lipschitz function $F$ of the spatial cut, its covariance with the opposite copy is $O_{F,V}(e^{-\alpha l})$ by §4. If $\phi$ is the positive Perron eigenfunction and $\psi$ any orthogonal real unit eigenfunction of eigenvalue $\lambda>0$ in Perron units, choose $F=\psi/\phi$ with $\phi$ normalized. These functions are smooth on the compact slice by the smooth transfer kernel, $\phi$ has positive minimum, and geodesic distance is at most $\pi/2$ times the chord. Thus $F$ is Lipschitz. The [positive spectral expansion](WILSON_LINK_INFLUENCE.md#3-the-whole-transfer-spectrum) gives a lower bound $\lambda^l/z_{2l}$ since the centered matrix element between those states equals one. Taking roots at fixed volume proves the gap assertion for all sectors.

For the trace use the ordinary partitions $Z_s$. The cost $2\log Z_s-\log Z_{2s}$ vanishes at zero coupling, has derivative $2s(\mu_s-\mu_{2s})$, and equals $2\log z_s-\log z_{2s}\ge\log z_s$. Integrate the comparison of the two periods at each intermediate coefficient. This proves (1) without an estimate on the number of excited states.

Finally let $s\ge L/2$, $L\ge10000$ and take $r=\lfloor\eta s\rfloor$ with $\eta=31/120$. Use $k=256$ and $\alpha=0.105$ for the trace. The [scalar check](scripts/wilson_link_diameter.py) gives $r\ge 2(k+4)$ and
$$
    384\beta\eta s L^3 e^{\alpha(k+3)-\alpha(\eta s-1)/2}<1 .
$$
Use $L\le2s$ and monotonicity of the resulting degree-four polynomial times the exponential for $s\ge5000$. Thus $\log z_r\le1/2$ and $z_r-1<1$. Now use the **longer** block $k=512$ on this same spatial volume. Applying its stronger gap to every excited weight gives
$$
       z_s-1\le e^{-0.120(s-r)}(z_r-1)\le e^{-g_*s},
                    \qquad g_*=0.120(1-\eta)=0.089.
$$
Apply [the signed-band estimate](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) to obtain (3). Using just $k=120$ with $\eta=19/60$ in both steps would give $g_*=0.041$. The response in (2) decreases from the checked threshold since $4/m<\alpha/4$ for $m\ge10000$.

Run `python3 -B scripts/wilson_link_diameter.py` to reproduce the record. The checks concern a finite graph and scalar inequalities. They require no sampled lattice data.
