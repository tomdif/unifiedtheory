# The winding term in the weak seam response

24 December 2026 AST · Proof and correction for review · [Gemini Route D Wave 49, §1.3](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE49_GIBBS_IBP_AND_WEYL_ECOVER.md#13-proposition-w49-1d-proved-conditionally-on-8586-uv-cell-event-openai-8588-weak-coupling-bulk-bridge) · [Nearly open seams](WILSON_WEAK_SEAM.md) · [Rectangle event](WILSON_THERMAL_CHART.md#3-one-rectangle-at-a-time-on-the-smaller-upper-torus)

## 1. Corrected bounds

Let $N=4L$, $V=N^3$, $L\ge2$. Use $SU(2)$ or $U(1)$ with normalized real fundamental trace $\chi$ and unit sphere dimension parameter $d=4$ or $2$ respectively. On $2L\times N^3$ put the original Wilson coefficient $b>0$ on all plaquettes except the crossing ones on the two opposite temporal seams. Give those coefficient $g=bs$, $0\le s\le1$. Integrate the two families of temporal seam links, keeping the exterior $y$ fixed. Write $\nu_g$ for the actual Gibbs law of the exterior. Put
$$
       S(g;y)=\partial_g\log Z_{\rm seams}(g;y),\qquad
       F=b\big(S(g;y)-{\bf E}_{\nu_g}S(g;y)\big).
$$
Here $Z_{\rm seams}$ is the conditional spin integral with interaction $+g\,\chi$ in its exponent on each crossing plaquette. Constants independent of $y$ may be removed. Up to a global sign $F=P X_s$ in the notation of Route D.

There are absolute constants $C,K$ and $g_0>0$ with the following estimates on $0\le g\le g_0$,
$$
 \begin{split}
   |S(g;y)-S(g;I)|&\le C g^3
       \sum_{p\in\mathcal B}|1-U_p|^2+C V (K g)^{N-1},\\
   \|F\|_{L^2(\nu_g)}
          &\le C V\left[g^3+b(Kg)^{N-1}\right].                    \tag{1}
 \end{split}
$$
The first inequality is deterministic, with $\mathcal B$ the spatial plaquettes of the four boundary slices and $I$ identity data. The second is for the Wilson law including the changed seam strengths. There is no regularity restriction on the bulk and no perturbative assumption on $b$. For $b$ large, restricting to spatial boundary plaquette chords $\le C_0(\log b)/\sqrt b$ gives
$$
           |F|\le C' V\left[(1+\log^2 b)g^3+b(Kg)^{N-1}\right].      \tag{2}
$$
The constants multiplying the local term can depend on $C_0$. For example the second term can be absorbed into $O(Vg^3)$ for polynomial $b$ as $L\to\infty$ at sufficiently small fixed $g_0$. This gives genuine cancellation of the factor $b$ in that range. No $\sqrt V$ improvement has been assumed.

There is also a lower bound **on the true Gibbs variance**. Put $R=512$ and
$$
       g_N=\min\left\{\frac1{2R},\frac1{12V},
             \frac{N^2 d^{1-N}}{64V(N+1)R^{N+1}}\right\}.
$$
For all $0<g\le g_N$ with $b\ge g$,
$$
                  \boxed{\displaystyle
              \|F\|_{L^2(\nu_g)}
                 \ \ge\ \frac{b N^2 d^{1-N}}{16}\,g^{N-1}.}         \tag{3}
$$
This lower bound deliberately uses a very small interval. It suffices for a uniformity test, including joint sequences of $b,L$.

### What fails in Wave 49

In W49-1D, the upper-torus condition $N\le\sqrt b/(\log b)^K$ by itself permits arbitrarily large $b$ at each $N$. The first plaquette term correctly gives the local cancellation, but its $O(Vg^5)$ remainder before multiplication by $b$ cannot simply be dropped. On the torus even completely flat fields differ at a higher order, as shown in §5. This contradicts (1.6) as a uniform bound in the stated range, even on the full rectangular event for $SU(2)$. The asserted true-Gibbs $\widetilde O(\sqrt V g^3)$ standard deviation also fails there by (3). For example take $g=g_N$ (or half this value) and $b=g^{-2N}$ as $N\to\infty$. The lower bound divided by $Vg^3$ grows faster than any fixed power of $\log b$ and $N$. This sequence satisfies the upper-torus restriction for every fixed logarithmic power.

There is a separate issue of the measure used for the rectangle test. Its high-probability conclusion for the **homogeneous** Wilson law does not carry over to the two weakened seams. In fact given every other link, a temporal seam link has density at most $e^{12g}$ relative to Haar since it enters six such plaquettes. For one incident plaquette the probability of chord $\le C\log b/\sqrt b$ is at most $C' e^{12g}(\log b/\sqrt b)^{d-1}$. The event testing all rectangles including the seam is consequently rare in this regime. Below we prove the needed spatial estimate directly. Gaussian covariance of a leading perturbative term does not on its own bound the variance of the full Gibbs observable.

## 2. A spatial one-tick bound without any period factor

Let a spatial direction be the transfer axis. All coefficients are invariant under this translation, including the two seam coefficients. A slice carries spatial links relative to this choice of axis, with configuration $x$. In one tick each transverse edge $e$ at positive coefficient $b_e$ has electric kernel $\exp(-b_e|x_e-y_e|^2/2)$. Include the diagonal half weights on both sides. Let $K_0=B^*B$ denote this unprojected transfer. One may take $B$ with the same input half weights and kernels proportional to $\exp(-b_e|z_e-x_e|^2)$ in ambient Euclidean Lebesgue coordinates $z_e$, choosing constants by Gaussian integration. A zero coefficient gives a constant kernel, so no ambient coordinate is needed there. The site-gauge average $\Pi$ commutes with $K_0$ by invariance. The ordinary transfer $K=K_0\Pi$ is nonnegative as an operator.

On **one** specified tick fix every link parallel to the transfer axis on that tick to identity. They form a forest, so the change of frames preserves Haar and the remaining weights. The other ticks still have the full gauge average. For real vectors $a_e$ on any subset of the positive slots on this tick, multiplying $K_0$ by $\exp(\sum a_e\cdot(y_e-x_e))$ pointwise gives
$$
             \exp\!\left(\sum_e |a_e|^2/(2b_e)\right)\, B^*U B
$$
where $U$ translates ambient coordinates by the indicated signed $a_e/b_e$. This follows by completing the square and $U$ is unitary. Put $P=K^{N-1}$. Since $B P B^*$ is positive trace class,
$$
        |\operatorname{Tr}(U B P B^*)|
               \le\operatorname{Tr}(B P B^*)=\operatorname{Tr}K^N .
$$
The last equality uses the projection on the other ticks. Thus in the fixed frames
$$
     {\bf E}\exp\left(\sum_e a_e\cdot(y_e-x_e)\right)
                      \le\exp\left(\sum_e |a_e|^2/(2b_e)\right).      \tag{4}
$$
This is joint in the slots of one tick. No cost from an unprojected closing holonomy remains. The chord $|y_e-x_e|$ is the corresponding plaquette chord. For any spatial plaquette $p$ take one of its axes as the transfer axis, so $b_e=b$. Using both signs of each coordinate in (4),
$$
        \Pr\{|1-U_p|\ge v\}\le 2d\,e^{-b v^2/(2d)},\qquad
             \left\|\,|1-U_p|^2\,\right\|_2\le C_d/b .               \tag{5}
$$
These bounds hold in $\nu_g$ since the spatial plaquettes use no integrated seam links. They apply even at $g=0$. They give high probability for the spatial test used in (2) when the number of tested faces is polynomial in $b$.


## 3. An all-orders separation of local and winding terms

On one seam realize the spins $u_v\in S^{d-1}$ with probability area. A spatial edge contributes $h_e=u_v^\top O_e u_w$, where $O_e$ acts by multiplication by the two boundary links on the left and inverse right. Reversal transposes the matrix. This follows from the plaquette formula in [the one-seam integral](WILSON_WEAK_SEAM.md#2-integrating-a-single-seam). We give uniform estimates of the Taylor coefficients of the **logarithm** in order to control the remainder of the leading square calculation.

### 3.1 A common disk

For any finite subgraph $G$ of the seam, let $Z_G(z)$ be the unnormalized spin integral of $\exp(z\sum_{e\in G}h_e)$ with normalized product probability area. For $|z|\le 1/R$, $R=512$, it is zero-free with the branch at zero satisfying
$$
                   |\log Z_G(z)|\le |\mathrm{vertices}(G)|.          \tag{6}
$$
Indeed expand each edge factor as $1+(e^{z h_e}-1)$, with the latter part bounded by $2|z|$. Group terms by the occupied connected component at a fixed vertex $v$, including its entire vertex set $U$. With the vertex removed indicated by $G-v$, this gives
$$
     Z_G/Z_{G-v}=1+
           \sum_{C\ni v} w_C\, Z_{G-U}/Z_{G-v},
       \qquad |w_C|\le(2|z|)^{|C|}.
$$
Here $C$ runs over nonempty connected edge sets incident to $v$, and $|C|$ counts edges. The number with $j$ edges is at most $36^j$ by a walk of length $2j$ starting at $v$ on the doubled edges, with at most six choices per step. Induct over the vertices. If all smaller deletion ratios are within $1/2$ of one, then the quotient on the right is at most $2^{|U|-1}\le2^{|C|}$ in modulus by successive deletions. The series of absolute contributions is at most $\sum_{j\ge1}(144/512)^j<1/2$. Thus the same deletion bound holds, with the empty graph the base case. Taking logarithms costs at most $\log2$ per vertex by the power series. This proves (6).

Let $a_{n,C}$ be the contribution of monomials using exactly the distinct edges of $C$ to the coefficient of $z^n$ in the log. It is the alternating sum of that coefficient over subgraphs with edge sets $H\subseteq C$ by inclusion-exclusion. Disjoint vertex components have additive logarithms. Thus $C$ is connected, $1\le |C|\le n$, and by Cauchy's bound
$$
                   |a_{n,C}|\le(n+1)(2R)^n .                       \tag{7}
$$
The same reasoning starts from the formal multivariate series at zero, making the support condition immediate. Each coefficient is a polynomial in the two layers of matrix entries with at most $n$ factors from each layer. The bounds hold for all choices of real link data and graph sizes.

### 3.2 Terms below the spatial period

For $n<N$ every simple cycle in $C$ lifts closed on the cover, since a nonzero period requires at least $N$ steps. Gauge a spanning tree to identity in each boundary field, separately. This preserves each coefficient since the seam spins can change frames on both sides, also on every subgraph in the alternating sum. A tree gives a constant coefficient independent of the field. For a nontree edge the remaining link is conjugate to the holonomy of a fundamental cycle of length $\le n$. Sort its lifted word by coordinate directions and cancel inverse pairs. At most $n^2$ elementary plaquette interchanges are needed. Thus its chord from identity is bounded by the sum of at most $n^2$ plaquette chords, with repetitions allowed. There are no nontree terms for $n<4$.

For $SU(2)$ the first derivative of $a_{n,C}$ at identity with respect to one remaining link vanishes by simultaneous conjugation of the corresponding layer. For $U(1)$ simultaneous inversion of both layers and conjugation of the spins gives the same conclusion. On geodesics in each of these links the coefficient has trigonometric degree at most $n$ separately. A derivative in either one or two such variables costs at most $(2n+1)^2 n^2$ times (7) for a second derivative, by bounding the Fourier coefficients by the supremum. The same bound includes a repeated derivative. Taylor's formula from identity in all the remaining slots, with angles bounded by $\pi/2$ times their chords, now gives
$$
 |a_{n,C}(y)-a_{n,C}(I)|
       \le C'(1+n)^p(2R)^n
                \sum_{\text{used faces }p'} |1-U_{p'}|^2 .         \tag{8}
$$
A fixed polynomial suffices, since the number of slots, interchanges, and terms from squaring the chord sum are polynomial. One may include each used face only once by increasing the polynomial. All are within distance $C'n$ of a vertex of $C$ in one of the boundary slices.

At fixed $n$ each such face can enter at most $C(1+n)^4 36^n$ connected sets by the walk bound and the number of nearby vertices. Sum (8) with the derivative multipliers $n g^{n-1}$ for $4\le n<N$. This costs $\le C g^3\sum_{\mathcal B}|1-U_p|^2$ on both seams together, for instance with $g_0=1/(200R)$. For all $n\ge N$ it suffices to use (6) directly, bounding each coefficient difference by $4 V R^n$ for the two seams together. Its differentiated tail is at most $C V(2R g)^{N-1}$. We may take $K=2R$ in (1).

This proves the deterministic part of (1). For the $L^2$ estimate subtract the constant $S(g;I)$ before taking the norm, and use (5) and the triangle inequality. The mean minimizes the squared loss, proving the second bound. For (2) compare to the same constant on the restricted event and use the global first absolute moment about that constant, again from (5). This handles centering with respect to the actual Gibbs law.

## 4. An exact coefficient and a lower bound at arbitrary $b$

Write the two open time slabs when $g=0$ as $A,B$. In one given spatial direction flip the center of every link crossing a fixed coordinate plane in slab $A$ on every time slice of that slab. Use the central element $-1$ in either group. Denote this operation by $\theta$ and put $\mathcal D f=(f-f\circ\theta)/2$. Every strong plaquette is unchanged, and $\nu_0$ is invariant. The two open slabs under $\nu_0$ are independent and identically distributed, with time reversal symmetry. Any monomial in the seam spin integral at zero has even incident total degree at each spin by $u\mapsto-u$. Its multi-edge graph is Eulerian mod two. A sign under $\theta$ requires a cycle with odd winding in that direction, of length at least $N$. At degree $N$ it must be a single straight circle with multiplicity one. This classification applies also to the logarithm by its series, because a product of lower-degree coefficients is even under $\theta$.

On a simple circle of $N$ edges the coefficient of the product using every edge once is exactly
$$
                  d^{-N}\operatorname{Tr}_{\mathbb R^d}
                                      \prod_{\rm circle} O_e
$$
by $\int uu^\top du=I/d$. For a seam write $H_\alpha^\pm$ for the two spatial holonomies on the opposite boundary slices along a given line $\alpha$, with common positive spatial orientation. Write
$$
   Y=\begin{cases}
    \sum_{\alpha=1}^{N^2} \chi(H_\alpha^+)\chi(H_\alpha^-),&SU(2),\\
    {\rm Re}\sum_{\alpha=1}^{N^2} H_\alpha^+\overline{H_\alpha^-},&U(1).
       \end{cases}
$$
These are the sums of the real matrix traces divided by $d$. In particular for quaternions the real trace of $u\mapsto a u b^{-1}$ is $4\,{\rm Re}(a)\,{\rm Re}(b)$, verified on the basis $1,\mathbf i,\mathbf j,\mathbf k$. For the pair of seams let these sums be $Y_0,Y_1$. The two-seam logarithm then gives
$$
   \mathcal D S=N d^{1-N} g^{N-1}(Y_0+Y_1)+\mathcal R,\qquad
    |\mathcal R|\le 8 V(N+1)R^{N+1} g^N\quad(0\le g\le1/(2R)).         \tag{9}
$$
Indeed use (6) with the derivative and sum $n\ge N+1$. The factor $N$ in the first term is the derivative, with one unrooted edge set per line. No additional starting-point factor occurs.

### The coefficient cannot become negligible through the bulk law

For one open slab and $SU(2)$ write $X_\alpha^\pm$ for the real normalized traces on its first and last boundaries. Let $R_{\alpha\beta}={\bf E}_0 X_\alpha^+ X_\beta^+$, $B_{\alpha\beta}={\bf E}_0 X_\alpha^+ X_\beta^-$. The single-slab time reflection gives the same $R$ at the other end and a symmetric $B$. Independence of the slabs gives
$$
           {\bf E}_0 Y_0^2=\sum_{\alpha,\beta} R_{\alpha\beta}^2,
          \qquad {\bf E}_0 Y_0 Y_1=\sum_{\alpha,\beta}B_{\alpha\beta}^2 .
$$
The same squared norm holds for $Y_1$. Each diagonal $R_{\alpha\alpha}\ge1/4$. To see this, $4\chi(H)^2=1+\operatorname{Tr}\operatorname{Ad}(H)$. Use the spatial transfer along the holonomy. Inserting the adjoint trace on the straight line replaces the gauge average by the Haar average of the tensor product of the slice gauge action and the adjoint at the chosen vertex, taking also the trace on this extra representation space after $N$ ticks. This is an orthogonal projection. Explicitly a crossing gauge $g$ rotates the second slice to $g\cdot y$, and changing variables in the kernel gives the pullback by $g^{-1}$ tensored with $\operatorname{Ad}(g_v)$. The unprojected positive kernel and magnetic half factors commute with that projection. The marked integral is therefore a nonnegative trace of a power on the extended space. The open boundaries in the transverse time coordinate merely delete the corresponding transverse bonds and plaquettes. This proves the diagonal lower bound at every $b$.

For $U(1)$ use the unit complex holonomies in the matrices $R,B$ with a conjugate on the second variable. A global phase change on a crossing plane in either slab preserves its law. The nonconjugated second products therefore vanish. Time reversal makes $B$ Hermitian. The displayed sums become one half the sums of squared moduli, and $R_{\alpha\alpha}=1$. In particular for either group
$$
                       \|Y_0+Y_1\|_{L^2(\nu_0)}\ge N/4 .            \tag{10}
$$

On the interval in (3) the remainder of (9) is at most $N^2 d^{1-N}g^{N-1}/8$. Hence $\|\mathcal D S\|_{L^2(\nu_0)}$ is at least the same amount by (10). The two-seam density change satisfies $d\nu_g/d\nu_0\ge e^{-12Vg}$ by the bound $6V$ on the unscaled total interaction. For every constant $a$,
$$
    \|S-a\|_{L^2(\nu_g)}
       \ge e^{-6Vg}\|S-a\|_{L^2(\nu_0)}
       \ge e^{-6Vg}\|\mathcal D S\|_{L^2(\nu_0)} .
$$
The last inequality uses the orthogonal odd projection in the unperturbed two-slab law. Taking the actual mean for $a$ and using $e^{-6Vg}>1/2$ proves (3).


## 5. Two flat fields passing the same full rectangle test

For $SU(2)$ take the identity on the entire torus. In the other field use $\exp(\mathbf i\,\pi/(2N))$ on every positive link in the chosen spatial direction, with the other links identity throughout, including at the seams. Both are flat. Every contractible coordinate rectangle has identity holonomy, also with sides as long as the periods. The two layers of each seam in the second field have the **same** winding holonomy $\mathbf i$, whose normalized real trace is zero.

For either field every connected support on which all cycles lift closed can be gauged to identity. Through order $N-1$ the log coefficients coincide. At order $N$ the only supports having a cycle with nonzero winding are straight circles. Those in the other directions still coincide. The trace computation in §4 shows that the difference in $S$ between the two fields is
$$
             2 V d^{1-N} g^{N-1}
                          + O\big(16 V(N+1) R^{N+1} g^N\big),        \tag{11}
$$
with the displayed error an absolute bound by (6). For $0<g\le g_N$ the difference is at least $V d^{1-N}g^{N-1}$. Centering by the common Gibbs mean cannot change it. Both flat configurations are interior points of the strict rectangle event at any finite $b>1$ with a positive threshold. Continuity of the spin integral and strict positivity of the finite Wilson density therefore give an **essential** supremum for $|F|$ on the event at least $b V d^{1-N}g^{N-1}/2$. This proves the claimed failure of the uniform restricted estimate. This particular equal-holonomy example uses the noncommutative action on the spins. For the circle group the true-law obstruction (3) already suffices for the unconditional variance claim.

## 6. Consequences and limits

The weak-seam covariance is the covariance of the two conditional seam means by conditional independence, and is nonnegative by the original transfer argument. Applying the single-seam versions of (1), for $g_*\le g_0$,
$$
 \int_0^{g_*/b}\sqrt{C_s}\,ds
      \le C V\left(\frac{g_*^4}{b}+
                              \frac{g_* (K g_*)^{N-1}}{N}\right).
$$
Here take $g_*\le b$. This is a genuine gain over the unrestricted exterior estimate in the weak-coupling regime. For the squared norm in [the scalar diffusion test](WILSON_WEAK_SEAM.md#1-result-and-interpretation), the part from the conditional mean alone is bounded by
$$
 \int_0^{g_*/b}\|P X_s\|_2^2 ds
       \le C V^2\left(\frac{g_*^7}{b}
                  +\frac{b\, g_* (K g_*)^{2N-2}}{2N-1}\right).
$$
The orthogonal fluctuation part needs its separate estimate. These conclusions address the small-$g$ regime. They leave the main interval of seam strengths and the long-distance mass-gap estimate open.


The [arithmetic check](scripts/wilson_vertical_hodge.py) verifies the real trace identity on a quaternion basis and the finite margins for (3) and (11) on ten examples. See the [interval record](data/wilson_vertical_hodge.json) and [Route E review](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE66_95_96_AND_READOUT.md).
