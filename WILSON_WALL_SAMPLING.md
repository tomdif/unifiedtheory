# Finite labels for the Wilson wall record

[Wall strip](WILSON_WALL_STRIP.md) · [Cut probes](WILSON_CUT_PROBES.md) · [Direct Gaussian lower bound](WILSON_MEAN_DIRECT.md) · [Thermal estimates](WILSON_LARGE_VOLUME_THERMAL.md)

A single deterministic partition of the wall histories retains every state of bounded physical energy with vanishing mean-square error. Its output uses **$o(n^3)$ bits**, counting the bits needed to specify one observed label. Section 7 realizes those bits by signs of gauge-invariant polynomials of polynomial degree. The partition may depend on the regulated law. Computing it can require the whole wall history, substantial storage for the rule, and high-dimensional integrals. This is an output-size bound. It does not give a sparse list of raw links to query.

The proof first compresses a conditional expectation by sampling columns of its nonnegative density. The relevant size is a heat trace. Sections 4–6 give a direct subextensive upper bound on its logarithm using finite Wilson integrals, without the companion rectangle hypothesis (R1) or a physical-scale pressure bound. No spectral gap is assumed.

## 1. Statement

Use the notation of the [stationary wall strip](WILSON_WALL_STRIP.md#1-the-statement). On the spatial cube of side $n$, take $b\asymp\log n$, use the positive transfer $P$ in stationary $L^2(\pi)$ and all sectors, and write $H_j=\operatorname{Tr}P^j$. A complete spatial cut is $X_i$. For the observed wall orbit $R$ on $[0,h]$ write $Uf=\mathbb E[f(X_0)\mid R]$ and use the wall-strip estimate
$$
                 P^h\le U^*U+\varepsilon_n I,\qquad
               h=O(b^{1/50}\log n),\qquad
                     \varepsilon_n\le n^{-3+o(1)} .
$$
The finite partition construction itself works for any record on a forward slab. The conclusions about recovery use this estimate.

Set $2t=2\lceil b^{1/16}/2\rceil$ and $\delta=n^{-6}$. There exists a label $J=J(R)$ with
$$
      \log_2|\operatorname{range}J|
        \le 2\log_2 H_{2t}+4\log_2(1/\delta)+27
        = O\big(n^3 b^{-3/16}\log^2 b\big).                       \tag{1}
$$
In the displayed upper bound one may substitute any stronger estimate on $H_{2t}$, or change $t\ge1$ and $0<\delta\le1$ in the finite comparison. Put $U_J f=\mathbb E[f(X_{-t})\mid J]$. For **every** unit cut vector $f$,
$$
 \boxed{\displaystyle
     \|U_J f\|_2^2
        \ge \big(\langle f,P^{h+2t}f\rangle-\varepsilon_n\big)_+^2
                                                     -\delta .}    \tag{2}
$$
This includes unbounded functions which depend on the regulator. If $D$ ticks equal one physical time unit and $n\asymp D$, a unit vector supported in $-D\log P\le E$ has mean-square prediction error at most
$$
        1-\big(e^{-(h+2t)E/D}-\varepsilon_n\big)_+^2+\delta=o(1)
$$
for fixed $E$. On $\ker U_J$ the spectral weight of a unit vector on $-\log P\le a$ is at most $e^{a(h+2t)}(\varepsilon_n+\sqrt\delta)$.

If $q$ is the largest excited ratio and $s\ge1$, read the same label on the reversed slab $[-t-h,-t]$ and on $[s+t,s+t+h]$. The maximal correlation $\rho_s$ of these **finite** labels satisfies
$$
 q^s\big[(q^{h+2t}-\varepsilon_n)_+^2-\delta\big]
                       \le \rho_s\le q^s .                        \tag{3}
$$
Indeed, by stationarity, reversal and the Markov property the operator between labels is $U_J P^s U_J^*$. Its norm on centered functions equals the norm there of $P^{s/2}U_J^*U_J P^{s/2}$ on cuts. Apply (2) to an excited eigenvector and use contractivity for the upper bound. The two bounds differ by at most $2(h+2t)/(s+1)+2\varepsilon_n+\delta$, using $q^s(1-q)\le1/(s+1)$. Thus a bound on these finite labels separated by a fixed positive physical time would test the full slow spectrum. The construction supplies no such upper bound below one.

## 2. Sampling a nonnegative operator

Let $(R,X)$ have marginal probabilities $\nu,\pi$ on standard Borel spaces and joint density $K(r,x)$ relative to $\nu\otimes\pi$. Denote its conditional expectation operator by $T:L^2(\pi)\to L^2(\nu)$, and suppose
$$
        c(x)=\int K(r,x)^2\,d\nu(r),\qquad
        A=\int c\,d\pi=\|T\|_{\rm HS}^2<\infty .
$$
Both marginal integrals of $K$ equal one, hence $c\ge1$ almost everywhere. We construct a stochastic label from $R$, with conditional expectation $B:L^2(\nu)\to L^2(\text{label})$, such that
$$
       B^*B\ \ge\ TT^*-\tfrac{\delta}{2} I .
                                                                    \tag{4}
$$
All estimates are in Hilbert-space operator order. There is no pointwise lower bound on any posterior density.

**Clipping.** Put $M=256/\delta^2$, $K_c=\min(K,M c(x))$ and let $T_c$ be its integral operator. The discarded kernel is nonnegative, with row integrals at most one and column integrals at most $1/M$ by the definition of $c$. Cauchy–Schwarz in each row followed by integration gives $\|T-T_c\|\le M^{-1/2}$. Both operators are contractions, so $\|TT^*-T_cT_c^*\|\le\delta/8$. The varying threshold on each column controls rare states.

**Sampling.** Set $N=\lceil2^{24}A^2\delta^{-4}\rceil$ and draw $x_1,\ldots,x_N$ independently with law $c\,d\pi/A$. Write
$$
 a_j=A/(N c(x_j)),\qquad k_j=K_c(\cdot,x_j),\qquad
 S e_j=\sqrt{a_j}\,k_j,\qquad
 Z=\sum_j a_j k_j,\qquad w=1/\max(1,Z).
$$
Here $e_j$ are the coordinate vectors in $\mathbb R^N$ and $w$ also denotes multiplication by that function. We claim there is a realization with
$$
     \|SS^*-T_cT_c^*\|_{\rm HS}\le \delta/32,\qquad
                     \|(1-w)S\|_{\rm HS}\le\delta/32.             \tag{5}
$$
Indeed $SS^*$ is the sum of independent rank-one terms of Hilbert–Schmidt norm at most $A/N$, with expectation of the sum $T_cT_c^*$. The expected squared first norm is at most $A^2/N$.

For the second, $a_j k_j(r)\le MA/N\le1$, and at fixed $r$ the expected sum is at most one. Conditional on $x_j$, the sum excluding that term has variance at most $MA/N$ by boundedness and independence. Since $1-w\le(Z-1)_+$, the conditional second moment $\mathbb E[(1-w(r))^2\mid x_j]$ is at most $2MA/N+2(MA/N)^2\le4MA/N$. Multiply by $a_j k_j(r)^2$, integrate and sum. The expected squared second norm is at most $4MA^2/N$. Thus the expected sum of squared norms is at most $(1+4M)A^2/N<(\delta/32)^2$, proving (5).

**Normalization.** Fix that realization. Given $r$ use label $j$ with probability $p_j(r)=w(r)a_j k_j(r)$ and use a spare label $0$ with the remaining probability. Its probability under the marginal law is denoted by $\ell_j=\int p_j\,d\nu$ for every $j$. For $j\ge1$ we have $\ell_j\le a_j$ by column normalization. Omit zero-probability labels. For every $g$,
$$
      \|B g\|^2=\sum_{j\ge0}\frac{|\int g p_j\,d\nu|^2}{\ell_j}
                      \ge\|S^*w g\|^2 .
$$
By (5), $\|S\|\le\sqrt2$, and
$\|SS^*-wSS^*w\|\le2\sqrt2\|(1-w)S\|$. Combining the two bounds in (5) and the clipping estimate gives (4). The chosen sample list is fixed once for the entire operator.

## 3. Making the label deterministic on the walls

If $\nu$ is atomless the stochastic rule can be replaced by a measurable partition of the same cardinality while preserving the required inequality after composing with $T$. Approximate $K$ in $L^2(\nu\otimes\pi)$ to within $\delta/8$ by a function constant in $r$ on each cell of some finite partition, with coefficients in $L^2(\pi)$. This is possible by density of finite rectangle sums. Write $T_0$ for the approximating operator. In each cell $C$ split its $\nu$-mass into parts of sizes $\int_C p_j\,d\nu$. Combine all parts bearing the same index $j$. The resulting deterministic rule has the same label probabilities and its conditional expectation $B_0$ satisfies $B_0 T_0=B T_0$. Thus
$$
 \|(B_0-B)T\|\le2\|T-T_0\|\le\delta/4,\qquad
                  T^* B_0^* B_0 T\ge (T^*T)^2-\delta I.            \tag{6}
$$
For the second inequality use (4) between $T^*,T$ and compare the squared norms of the two contractions. This does not claim that a deterministic partition approximates (4) on all of $L^2(\nu)$.

Now take $X=X_{-t}$ in the wall experiment. The Markov property and reversibility give $T=U P^t$ and $A\le H_{2t}$, with a joint density obtained by taking the conditional average of the $t$-step transition density given the wall record. The orbit law is atomless. It includes the trace of a single wall plaquette, with continuous distribution because the finite stationary law has a density relative to product Haar and this trace is atomless under Haar. The partition construction takes place on the orbit space itself.

We have $U_J=B_0T$ and $T^*T\ge P^{h+2t}-\varepsilon_n I$. For unit $f$,
$\langle f,(T^*T)^2 f\rangle\ge\langle f,T^*T f\rangle^2$. This scalar step avoids squaring a noncommuting operator inequality. Equations (6) and (4) therefore give (2), and $N+1$ gives the first bound in (1).

## 4. A short thermal trace from finite integrals

Here is an independent bound at the shorter clock needed in (1). Use the **unnormalized** Wilson transfer $K$ with plaquette weights $e^{-b(1-\operatorname{Re}U_f)}$, probability Haar, spatial side $n$ and leading eigenvalue $\lambda_n$. Thus $H_j=Z(n,n,n,j)/\lambda_n^j$, where $Z$ is the unnormalized periodic partition. Put
$$
   m=2t=2\lceil b^{1/16}/2\rceil,\quad l=\lfloor b^{1/4}\rfloor,
   \quad g_b=(2\pi^2)^{-1}(2\pi/b)^{3/2},\quad
   \Lambda(p)=4\sum_{i=1}^4\sin^2(p_i/2),
   \quad I=\int_{[-\pi,\pi]^4}\log\Lambda(p)\,\frac{dp}{(2\pi)^4}.
$$
We prove, for $n\ge l^2$ and sufficiently large $b$,
$$
 \begin{split}
 \frac{\log Z(n,n,n,m)}{n^3m}
  &\le 3\log g_b-3I+C(\log b)^2/m^4 ,\\
 \frac{\log\lambda_n}{n^3}
  &\ge 3\log g_b-3I-C(\log b)/l .
 \end{split}                                                       \tag{7}
$$
Subtracting proves $\log H_m\le C n^3 b^{-3/16}\log^2 b$. The same bound holds at any longer clock by the normalized spectrum. The exponents here permit elementary chart errors. The [larger-clock thermal calculation](WILSON_LARGE_VOLUME_THERMAL.md) gives a stronger power under its separate hypotheses.

Two pieces of bookkeeping will be used in both inequalities.

**Fourier meshes.** On the full periodic grid of $u^4$ points $2\pi j/u$,
$$
     u^{-4}\sum_{p\ne0}\log\Lambda(p)
                          =I+O(u^{-4}\log(2u)).                    \tag{8}
$$
Multiply the integrand by a smooth radial cutoff zero within $1/u$ of the origin and one outside $2/u$. The integral changes by $O(u^{-4}\log(2u))$, and all nonzero samples stay unchanged. Each pure sixth derivative has $L^1$ norm $O(u^2\log(2u))$ by rescaling on the cutoff annulus and the bound $C|p|^{-6}$ outside it near zero. Integrate by parts in a coordinate of largest frequency. The Fourier coefficients at $u k$, $k\ne0$, are bounded by $C u^{-4}\log(2u)|k|^{-6}$. They sum absolutely. Averaging the Fourier series on the grid proves (8). For the positive sine grid $\pi j/l$, $1\le j_i<l$ in all four coordinates, the same average with denominator $l^4$ has error $O(l^{-1}\log l)$ by reflecting to the full $2l$ grid. There are only $O(l^3)$ omitted points, with nonzero log magnitudes bounded by $C\log l$ away from the excluded origin.

**Jacobian in a fixed tree.** Work first in one real color. Write $d$ for the vertex gradient on the allowed vertex columns and $D$ for the additive edge curl. The columns are all vertices except one root on the torus, and the strictly interior vertices with zero values on the boundary in the clamped box. Let $E$ be inclusion of edge coordinates off a spanning tree, or off a forest with each interior vertex rooted at the boundary. The square matrix $[d,E]$ has determinant of modulus one, by ordering parents before children. For orthogonal projection $\Pi$ onto the complement of the gradients this gives
$$
      |\det(\Pi E)|=(\det d^*d)^{-1/2}
$$
in orthonormal coordinates on that complement. In the Gaussian integral change variables from tree-fixed coordinates to their orthogonal projection. The volume factor is therefore $(\det d^*d)^{1/2}$ per color, while the curl does not change. This determines the sign of the scalar determinant in (7).

## 5. Small periodic upper bound

The per-site log partition decreases weakly in each period, since in that axis it is the log of the $\ell^p$ norm of a fixed positive transfer spectrum divided by the transverse volume. Thus it suffices to bound $Z(m,m,m,m)$, with $W=m^4$ sites.

Use the [four root-loop inequality](WILSON_LARGE_VOLUME_THERMAL.md#2-four-root-loops), which does not use the rectangle estimate. The four straight windings through one origin have angles at most $b^{-1/2}$ simultaneously with probability at least $c b^{-6}$. Briefly, insert the previously restricted windings on the cut perpendicular to the new axis. With all closing site rotations except the origin integrated, the density of the remaining rotation is of positive type. In transfer notation it is proportional to
$\operatorname{Tr}(\Pi' K_0^{m/2} M K_0^{m/2}\Pi' R_g)$,
using the unprojected positive transfer $K_0$, insertion $M\ge0$, projection $\Pi'$ at all other sites, and the remaining rotation $R_g$. This follows by cyclicity and commutation of site rotations with the transfer. Integrating against the normalized autocorrelation of the indicator of the half-radius ball gives at least the volume of that ball times the integral of the density. Indeed the averaged rotation operator is positive after autocorrelation and equals that volume on invariant vectors. The autocorrelation is bounded by the desired indicator, and iteration gives the claim.

By the [elementary marked-face bound](WILSON_WALL_STRIP.md#an-elementary-bound-on-sets-of-marked-faces) and exponential Markov, all plaquette chords are at most $C\sqrt{\log b/b}$ except with probability $O(b^{-9})$, choosing $C$ sufficiently large for the $6W$ faces. The intersection with the four winding restrictions still has probability at least $c' b^{-6}$.

Fix the nonwrapping ordered coordinate tree from the origin to identity. In this gauge every link on the intersection has chord at most $C m^2\sqrt{\log b/b}$. For a nonwrapping link append it to its base path and commute it to its prescribed place using $O(m)$ square interchanges. For a wrapping link commute the completed coordinate loop to the front as well, using $O(m^2)$ interchanges, then use the winding restriction. Chord costs add by bi-invariance. Haar translations integrate out the tree links, leaving $3W+1$ independent Haar variables in the reference measure.

Use principal logs $U_e=\exp(x_e/\sqrt b)$ on the remaining variables. Then $\max|x_e|\le C m^2\sqrt{\log b}$, and uniformly on the intersection
$$
 |\sqrt b(U_f-1)-(D x)_f|\le C m^4(\log b)/\sqrt b,\qquad
 \left|b S-\tfrac12\|Dx\|^2\right|
       \le C m^8(\log b)^{3/2}/\sqrt b=O((\log b)^{3/2}).
$$
Here $S$ is the sum of prices. Expand the four exponentials and use the actual face bound $\sqrt b|U_f-1|\le C\sqrt{\log b}$ in the difference of squares. The Haar density is bounded above by $(2\pi^2 b^{3/2})^{-1}$ per free link.

Apply the projection Jacobian of §4. The scalar rooted determinant is $W^{-1}\prod_{p\ne0}\Lambda(p)$, since the normalized null vector of the full Laplacian is constant and every principal cofactor is its nonzero eigenvalue product divided by $W$. At each nonzero frequency the curl squared on the gradient complement is $\Lambda(p)$ with multiplicity three, by the identity for the norm of a wedge with the difference symbol. At zero there are four flat coordinates per color. Their integration volume is bounded by a fixed polynomial in $b$ by the original Euclidean norm bound on $x$ and contractivity of the projection. Extend all other coordinates to the full Gaussian space. Counting three colors, the Gaussian determinant and the Jacobian give
$$
       \log Z(m,m,m,m)
        \le 3W\log g_b-3\sum_{p\ne0}\log\Lambda(p)+O((\log b)^2).
$$
The fixed differences in the numbers of Haar and nonzero Gaussian coordinates, the flat volume, the root factor and the probability of the restricted event cost $O(\log b)$ in total. Use (8) for the first inequality of (7).

## 6. Clamped boxes for the vacuum lower bound

Pack the torus of periods $n,n,n,j$ by closed cubes of side $l$ lattice steps on a grid of step $l$, leaving any final remainder in each axis. In each cube call an edge interior if it has at least one strictly interior endpoint. No face containing such an edge uses interior edges of another cube. Put all noninterior links in chord caps of radius $b^{-2}$ about identity. Their log Haar cost divided by total volume is at most $C(l^{-1}+l/n+l/j)\log b$ by counting surfaces and remainders. Replacing those links by identity in the action changes $bS$ by at most $C/b$ per site, by telescoping products. We obtain independent clamped-cube integrals as lower factors.

On the cube $[0,l]^4$ fix a vertical forest by descending in the fourth coordinate from each strictly interior vertex. There are
$a_l=4l(l-1)^3-(l-1)^4=3l^4+O(l^3)$ remaining edge variables. Use the scaled logs as in §5. In the additive Gaussian integral of density proportional to $e^{-\|Dx\|^2/2}$ each real log coordinate has variance at most $C l$. This follows from the [loop contraction estimate](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss) in its additive version $|x_e|\le C\sqrt l\|Dx\|$, by taking the row norm on the standard Gaussian curl range. Its hypotheses hold with the descending forest and a monotone boundary tree, since the boundary array is zero. Injectivity of the curl on forest-fixed arrays follows from the same inequality. Thus with Gaussian probability at least $1/2$ every link has $|x_e|\le C\sqrt{l\log l}$ and $\|Dx\|\le C l^2$, by a Gaussian union bound and the second moment of the squared curl norm.

On that event the product chart is injective. Expansion as in §5 bounds the Euclidean norm of the entire face remainder by $C l^3\log l/\sqrt b$. Thus the action error is at most $C(l^5\log l/\sqrt b+l^6\log^2 l/b)$ and the Haar log error is at most $C l^5\log l/b$ by the squared sinc factor. All are $O(l^3\log b)$ at our choice of $l$. The clamped Wilson integral is therefore at least the full Gaussian integral including the Haar constants, times $\exp(-C l^3\log b)$.

For clarity the Gaussian determinant follows by sine and cosine decomposition. Scalar Dirichlet gradients use the frequencies $\pi j/l$ with all $1\le j_i<l$, giving $\det d^*d=\prod_{j_i>0}\Lambda(\pi j/l)$ in this range. For edges in direction $i$ use midpoint cosines with $0\le j_i<l$ there and sines in each transverse coordinate with $1\le j_k<l$. Forward differencing a normalized sine gives the corresponding normalized cosine times $2\sin(\pi j_k/(2l))$. Hence at every all-positive tuple the gradient complement has three curl eigenvalues $\Lambda$ as in §5. With exactly one zero component there is just the edge parallel to it, with one curl eigenvalue $\Lambda$. These extra $4(l-1)^3$ modes cost $O(l^3\log l)$ in the log determinant, and there are no other modes. Using §4, the per-site clamped log integral is bounded below by
$$
                         3\log g_b-3I-O((\log b)/l).
$$
Here division is by $l^4$ and the $a_l-3l^4$ difference costs $O((\log b)/l)$. The packing fills a fraction $1-O(l/n+l/j)$ of the volume by these cells. Send $j\to\infty$ at fixed $b,n$ so the log partition divided by $j$ tends to $\log\lambda_n$ by positivity. Since $n\ge l^2$, the remaining errors give the second inequality of (7).

The finite-label bound uses the short clock solely to limit the number of bits retained. Even an exponentially large alphabet of subextensive log size might transmit a single centered state almost perfectly. Excluding such signals at physical distances is the missing estimate.

## 7. A realization by polynomial sign observations

For the choices in (1), the $o(n^3)$ output bits can each be obtained by a **single sign test of a gauge-invariant real polynomial of polynomial degree in $n$** in the wall-link quaternion components. The coefficient lists can be very large. The proof gives no sublinear bound on the number of raw entries touched by these polynomials, nor does it bound the number of individual Fourier terms. It does place a finite polynomial cutoff on the degrees of the polynomials tested before thresholding.

Use the stochastic label in §2 with $T=UP^t$ as in §3. Write $p_j(x)$ in this section for its conditional probabilities given $X_{-t}=x$, including the spare label. Let $\eta=n^{-18}$. We construct sign tests outputting the same labels or one extra erasure, whose conditional probabilities $p'_j(x)$ for the original labels satisfy uniformly
$$
                  p'_j(x)\le(1+C\eta)p_j(x),\qquad
                  \sum_j p'_j(x)\ge1-C\eta .                      \tag{9}
$$
The one-sided comparison matters because additive errors in rare label probabilities can spoil prediction of unbounded functions.

**Coordinates on the orbit.** There are $D_w=O(n^3 h/L)=O(n^4)$ wall links. Their graph is connected. Fix a spanning tree to identity, leaving $M_w$ chord quaternions up to simultaneous conjugation. In product Haar the chords are independent Haar by conditioning on the tree variables. There are at least $c n^3 h/L$ chords. For example take disjoint spatial unit squares in the two tangent directions on the parallel walls normal to the first spatial axis, independently at each time. Each such cycle needs a distinct edge off the tree.

Choose a representative by placing the first chord's imaginary direction on the first axis and the second in the first two axes with positive second component. Write $\theta_1,\theta_2\in[0,\pi]$ for their quaternion angles and $\phi\in[0,\pi]$ for the angle between their imaginary directions. This parametrization fails on a null set, assigned erasure. Under product Haar the three angles have joint density proportional to $\sin^2\theta_1\sin^2\theta_2\sin\phi$. The other chords are still independent Haar, independent of these angles, by invariance under the selected rotation. For every remaining quaternion choose the index and sign of a largest absolute component, breaking ties deterministically. Divide the other three components by its absolute value. These ratios lie in $[-1,1]$, with density on each chart proportional to $(1+|z|^2)^{-2}$ by radial projection to the sphere. The inverse parametrizations of all these cells have uniformly bounded derivatives.

With respect to this reference measure the wall law, even conditional on $X_{-t}=x$, has density whose log changes by at most $C b$ times the sum of wall-link chords between representatives. Indeed in the stationary slab integral the left cap is proportional to the $t$-step kernel at $x$ and the right cap to the Perron function. The kernel changes by at most this log cost on varying an end since $t\ge1$ and each affected link enters a bounded number of faces in its adjacent step. This follows first before integration by telescoping the plaquettes, then by positive integration. The Perron function has the same bound by its one-step eigenfunction equation. All other slab factors have bounded incidence as well. Integrating out hidden links preserves the comparison. The density is invariant under changes of wall frame, since these extend to gauge changes in the slab and the initial fixed cut is at least one tick earlier. Thus representatives with the tree fixed can be used. The unconditional wall density satisfies the same bound.

**Rounding in small cells.** Divide each angle and ratio range into $B_n=\lceil n^{30}\rceil$ equal intervals, keeping the chart indices fixed. Within each resulting cell the conditional density changes by a factor at most $\exp(C b D_w/B_n)=1+O(\eta)$, uniformly in $x$. This comparison is relative to the orbit Haar law. The product of the ratio-coordinate Haar densities also varies by a factor $1+O(\eta)$ there. The three sine factors are kept as the exact angular reference.

In each coarse cell take the cell-average probabilities of the stochastic labels under the wall marginal. Conditional on $x$ and on that same cell the averages change by factors $1+O(\eta)$, by the two density comparisons. Put $u=\lceil\log_2((N+1)/\eta)\rceil$. There are more than $u$ remaining chords for large $n$ by (1) and the cycle count. Bisect the first ratio interval of each of $u$ distinct such chords to obtain $2^u$ subcells. Their conditional probabilities within the cell are $2^{-u}(1+O(\eta))$ uniformly, by the density bounds, since all the angle intervals are unchanged. For each label allocate a number of subcells obtained by multiplying its cell-average probability by $2^u$ and rounding down. Erase the unallocated subcells. This loses at most $\eta$ of the target mass in each cell and never rounds a label probability up. Consequently (9) holds for this intermediate deterministic rule.

**Polynomial implementation with erasure.** Keep an inner margin $\rho=n^{-60}$ in every continuous coordinate of each subcell, at both ends of its interval. Erasing twice this margin costs at most $O(D_w B_n\rho)=O(\eta)$ of the conditional probability in each subcell, uniformly in $x$. For the sine factors this follows from the bound of the maximum density by a constant times its interval average. Indeed sine is nonnegative concave on $[0,\pi]$, so the integral of its first or second power is at least the corresponding maximum times the interval length divided by three. For the ratio factors use the bounded density ratio.

Consider the rule accepting a nonerased subcell only inside the margin $\rho$. Whenever a configuration is accepted, perturbations of every raw wall quaternion by at most $n^{-500}$ preserve the same underlying subcell and change every continuous coordinate by less than $\rho/2$. To see this, each chord is a word of length at most $2D_w+1$, so the chord errors are $O(D_w n^{-500})$. At the accepted point each of the three angle sines is bounded below by $c\rho$. Normalizing the two imaginary parts and then the orthogonal component of the second direction to form the frame, followed by the inverse cosine operations, costs at most $C\rho^{-4}$ in the error. This follows from the norm bound $2/|v|$ for normalizing a vector near $v$ and the derivative of inverse cosine away from its endpoints. The same bounds hold along the perturbation since the resulting error is $o(\rho)$, or by first stopping at half the sine lower bounds. On a ratio chart the primary component has modulus at least $1/2$, and an inner margin from ratio $\pm1$ prevents a switch of chart. These estimates apply starting from either member of a close pair that has the margin. Points inside the double margin always remain accepted under these perturbations.

For a raw quaternion component $z\in[-1,1]$ take the average of $\lceil n^{1010}\rceil$ independent signs of mean $z$, independently on all components. Normalize each resulting four-vector to the unit sphere, with a fixed convention at zero. By the variance bound and a union bound, with probability at least $0.99$ every perturbed quaternion differs by at most $n^{-500}$ for large $n$. Apply the inner-margin rule to the perturbed configuration. The expectation of its acceptance indicator is a polynomial in the original components, as are the expectations of its signed binary digits on acceptance, taking digit values $\pm1$ and zero on erasure. This follows by summing the probabilities of the finite sign arrays, with total degree at most $4D_w\lceil n^{1010}\rceil$. Average each polynomial over the wall vertex gauge group. Gauge changes act linearly on the quaternion components, so the degree bound persists and the result is invariant.

Test acceptance at expectation greater than $1/2$ and use the signs of the other polynomials for the digits. The stability estimates hold in every representative. If the acceptance test passes, all successful perturbations within tolerance must come from the true underlying nonerased subcell, by applying stability **from the accepted perturbation**. Their probability exceeds $0.49$ while at most $0.01$ can contribute a wrong digit. Thus the decoded label agrees with the intermediate rule whenever output is accepted. Points in the double margin of any nonerased subcell always pass. This gives (9) with an enlarged constant. In total $1+\lceil\log_2(N+1)\rceil$ sign observations suffice, within (1).

**Why arbitrary $L^2$ readings survive the rounding.** Set $a=1+C\eta$ in (9), $D_j=p_j-p'_j/a\ge0$, $\ell_j=\int p_j\,d\pi$. Then $\sum_j D_j\le C'\eta$. Cauchy–Schwarz separately at each label gives
$$
         \sum_{\ell_j>0}\frac{|\int f D_j\,d\pi|^2}{\ell_j}
                      \le C'\eta\|f\|_2^2 .
$$
The new label masses are at most $a\ell_j$. By using those upper bounds in the denominators, discarding the new erasure term and applying the triangle inequality to the vector of label integrals, the new squared prediction norm on a unit $f$ is at least $\|BTf\|^2-O(\sqrt\eta)$. This costs $o(\delta)$, so (4) gives (6) for this particular partition as well. Equations (1)–(3) follow with exactly the same choices of parameters.
