# Slow electric sectors on Wilson cubes longer than the bare dephasing length

28 December 2026 · Proof for review · [Earlier sector trial](WILSON_CENTER_SLOW.md) · [Rectangle inputs](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order) · [Finite controls](scripts/wilson_winding_band_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonWindingBandBounds.lean)

## 1. A bound in lattice units

Use ordinary four-dimensional homogeneous $SU(2)$ Wilson theory at coefficient $\beta$ and the time transfer on an even spatial cube of side $N$. Divide by its Perron eigenvalue. For each center character $\sigma\in(\mathbb Z/2)^3$ write $\rho_\sigma$ for the top of the spectrum in that sector. For every fixed $0<\epsilon<1/4$, at large $\beta$ and $\beta^{1-\epsilon/2}\le N\le\beta^2$,
$$
 \boxed{\displaystyle
   1-\rho_\sigma \le C_\epsilon
       \left(\frac{N\log(2+\beta)}{\beta^{2-\epsilon}}\right)^2
                \qquad(1\le|\sigma|\le3).}                         \tag{1}
$$
Here $|\sigma|$ is Hamming weight. For $N\asymp\beta^p$, $1\le p<2$, this gives an **upper** bound $O_\delta(\beta^{2p-4+\delta})$ on $-\log\rho_\sigma$ for every $\delta>0$, choosing $\epsilon$ small enough. If $1\le p<4/3$ then $N(-\log\rho_\sigma)\to0$. For instance at $N\asymp\beta^{11/10}$ the bound is $O_\delta(\beta^{-9/5+\delta})$. For the trace $z(n)$ of the normalized full transfer and integer $n\asymp N$ in the latter range $p<4/3$,
$$
       \liminf z(n)\ge8,\qquad
       \liminf\{v\log z(n)-\log z(vn)\}\ge(v-1)\log 8
                       \qquad(v=2,3,\ldots).                       \tag{2}
$$
This includes all seven nontrivial characters besides the vacuum. The sectors are electric winding sectors on a finite torus. These bounds give no positive lower bound on a neutral or infinite-volume mass. In particular $N$ is polynomial in $\beta$ here, whereas the intended fixed-physical-length refinement has exponentially many steps.

The argument uses polynomial normalization **inside short segments** of an open path, followed by a separate average of translated winding traces. The factorials in the [one-step inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) allow the product to have total length much larger than $\beta$.

## 2. Plane blocks with small derivative cost

Work first on a finite torus with temporal period larger than $2N$. Use coordinates $x,y,z$ on a spatial slice. Put $t=\lfloor\beta^{1-\epsilon}\rfloor$ and split $[0,N/2]$ along $x$ into $J=\lceil N/(2t)\rceil$ integer intervals as equally as possible. Each has length $l$ between $t/3$ and $t$ for large $\beta$. In each interval use the average $H$ of planar paths from its first endpoint at height zero to the other endpoint at height zero, with transverse coordinate $y$ and $z=0$. Use precisely [the staircase in §7](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary) with $w$ the largest power of two at most $l/8$. The paths run forward in $x$ with $O(\log t)$ horizontal and vertical segments, never repeating a link. There are no vertical links on the endpoint planes. Their probabilities of using the individual links obey
$$
                            \sum_e p_e^2\le C\log(2+t).             \tag{3}
$$
For clarity, the successive left horizontal heights are $\lfloor 2^{i-1}u\rfloor$ for one uniform $u\in[0,1)$, and the pivot columns are independent uniforms in $[2^{i-1},2^i-1]$ for $1\le i\le\log_2 w$. At a pivot rise to $\lfloor2^i u\rfloor$. Reverse the corresponding staircase at the far end using the same $u$ and fresh pivots. The middle horizontal at $\lfloor wu\rfloor$ joins them. Each end run at stage $i$ has length at most $C2^i$ and pointwise edge probability at most $C2^{-i}$, by the height for horizontal runs and the pivot for vertical ones. At most a bounded number of stage ranges overlap per edge, and the central run costs at most $l/w$. This proves (3).

For a fixed integer $D$ chosen below use the quaternion polynomial
$$
       B=H\sum_{j=0}^D c_j(1-|H|^2)^j,\qquad
                      c_j=4^{-j}\binom{2j}{j}.
$$
It has endpoint gauge covariance and changes sign if the whole block crosses a center seam once. Since $|H|\le1$, the binomial series gives $|B|\le1$ and
$$
                        1-|B|^2\le C_D(1-|H|^2)^{D+1}.             \tag{4}
$$
For $1-|H|^2\le1/2$ use the series tail, and elsewhere increase $C_D$.

For every fixed $q\ge1$ the [higher rectangle moments, extended range](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order) give, for any rectangle needed in this block,
$$
               \|1-U_{\rm rect}\|_q
                    \le C_{q,\epsilon}\sqrt{t/\beta}\ t^{\epsilon/8}.
$$
Indeed $t\le\beta/16$ and $2t\log(C(1+\beta)^3)\le N$ eventually. The temporal period is larger still. Compare each word with the straight segment $P$ by sliding each horizontal run down to height zero, inserting vertical connections that cancel between successive runs. This uses $O(\log t)$ rectangles. As $1-|H|^2$ is the path variance, bounded by the path mean of $|P-\mathrm{word}|^2$, (4) gives
$$
       \mathbb E(1-|B|^2)
              \le C_{D,\epsilon}
                \left((\log(2+t))^2 (t/\beta)t^{\epsilon/4}\right)^{D+1}
              \le C_{D,\epsilon}\beta^{-(D+1)\epsilon/2}.           \tag{5}
$$
Use $q=2D+2$ and Jensen. Fix $(D+1)\epsilon/2>3$. Thus even the sum of norm losses on all $2J$ blocks tends to zero.

For a quaternion polynomial $P$ write
$$
  a_s(P)=\sum_{i_1,\ldots,i_s}
             \sup_X|\partial_{i_1}\cdots\partial_{i_s}P(X)|^2,
  \qquad
  \mathcal E(P)=\sum_{s\ge1}\frac{a_s(P)}{s!\,\beta^s}.
$$
Use real ambient coordinates and a supremum on unit links. The polynomial extension for inverses is quaternion conjugation. We have
$$
                  \mathcal E(B)\le C_D\log(2+t)/\beta .             \tag{6}
$$
To check all orders, expand $B$ as a bounded signed sum depending only on $D$ in total variation, of averages of concatenations of at most $2D+1$ independent paths or reverses. Indeed $H|H|^{2s}=H(\bar H H)^s$. Each concatenation has length at most $C_D t$ and multiplicity per link at most $2D+1$. Fix the first derivative coordinate at edge $e$. For each ordered derivative list its norm is bounded by the expected number of assignments to distinct occurrences, with absolute coefficients. This bound is at most $C_D^s p_e$. Its sum over the remaining coordinates is at most $C_D^s p_e t^{s-1}$ by counting all assignments after the first choice. Multiply and sum over first coordinates to get
$$
                  a_s(B)\le C_D^s t^{s-1}\sum_e p_e^2 .
$$
Now (3) and $t/\beta\le1$ prove (6) with an enlarged constant.

## 3. A center-odd reading with variance

Form the product $A$ on the first half circle and on the second use the reflected first half in reverse order, inverting the path words. Thus on the entire circle the product is $P=A\overline{A'}$ where $A'$ is the reflected reading in the other half going from $0$ to $N/2$. Set $f=\operatorname{Re}P$. This gauge-invariant real polynomial has sup norm at most one, is odd in the $x$ center flip and even in the others. It lies in one plane at a fixed $z$ and a fixed time.

We claim
$$
           \mathbb E f^2\ge\tfrac14\mathbb E |P|^2
                                     \ge\tfrac14-o(1).             \tag{7}
$$
The last estimate uses (5) and $1-\prod a_j\le\sum(1-a_j)$ on $[0,1]$. For the first use $L(q)v=qv\bar q$ on imaginary quaternions. Then $4(\operatorname{Re}q)^2=|q|^2+\operatorname{tr}L(q)$ and $L(P)=L(A)L(A')^\top$. Condition on all transverse links in the two planes $x=0,N/2$ in the four-dimensional law. The two halves are conditionally independent and identically distributed after reflection, by the plaquette action and Haar invariance. Links across the plane reverse orientation under reflection. The conditional expectation of the trace term is the squared Hilbert–Schmidt norm of the conditional mean of $L(A)$. This also proves (7) with any common nonnegative bounded multiplier on the two planes applied to its first inequality. This is the reflected version of the [one-step sector variance identity](WILSON_CENTER_SLOW.md#3-transporting-one-step-errors-around-a-periodic-direction).

Let $\alpha=J\log(2+t)/\beta$. We may suppose $\alpha$ smaller than a sufficiently small fixed constant depending on $\epsilon$, as (1) otherwise follows from $0\le\rho_\sigma\le1$ with an enlarged constant. All $2J$ blocks have disjoint link sets, including at both joins. For a differentiated product an ordered coordinate list assigns each derivative to a unique block, or gives zero. Undifferentiated factors have norm at most one. Group by the numbers $s_j$ hitting each block. The multinomial coefficient $s!/\prod s_j!$ cancels against the denominator in $\mathcal E$. Taking the real part can only decrease these bounds. Thus
$$
       1+\mathcal E(f)\le\prod_{j=1}^{2J}(1+\mathcal E(B_j))
                    \le e^{C_D\alpha},\qquad \mathcal E(f)\le C_D'\alpha .
                                                                    \tag{8}
$$
In either transverse direction $z$ or time the one-step squared difference of $f$ has expectation at most $\mathcal E(f)$ by [the one-step polynomial inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives). This bound concerns a product whose degree can exceed $\beta$.

## 4. One further spatial average

Write $f_s$ for the translate of $f$ by $s$ sites in $z$. For $0\le s<N$ positivity of the ordinary $z$ transfer gives
$$
           \mathbb E|f_s-f_0|^2\le s\,\mathbb E|f_1-f_0|^2 .
$$
Indeed in the transfer eigenbasis sum $u^s v^{N-s}\ge s u v^{N-1}-(s-1)v^N$ over eigenvalues $u,v\ge0$ with the squared multiplication matrix elements. No additional gauge insertion is needed for a gauge-invariant $f$.

Set $W=\lfloor c_\epsilon/\alpha\rfloor$ for a sufficiently small fixed positive constant, treating $\alpha>c_\epsilon/2$ by the trivial bound above. Then $1\le W<N$ for large $\beta$ since $\alpha N\gtrsim N^2\log(2+t)/(t\beta)\to\infty$. For $g=W^{-1}\sum_{s=0}^{W-1} f_s$,
$$
      \|g-f_0\|_2^2\le C_D'W\alpha,\qquad
      \mathcal E(g)\le C_D'\alpha/W\le C_\epsilon\alpha^2 .        \tag{9}
$$
The second bound is exact orthogonality of the **derivative supports** at every positive order. Each derivative list can hit at most one translated polynomial because the planes have disjoint links. It requires no independence of the planes. Choose $c_\epsilon$ so the first norm is at most $1/128$. Now (7) gives a variance bounded below for $g$, and the squared change across a time step has expectation $O_\epsilon(\alpha^2)$.

For two desired odd axes $x,y$ take one plane loop $f_x$ in the $xz$ plane at $y=0$ and the other $f_y$ in the $yz$ plane at $x=0$. Use (7) with multiplier $f_y^2$ on the $x$ boundary and $|f_y|\le1$ to obtain
$$
       \mathbb E f_x^2 f_y^2
            \ge \tfrac14(\mathbb E f_y^2-\mathbb E(1-|P_x|^2))
            \ge \tfrac1{16}-o(1).
$$
The two copies of (9) give $\|g_xg_y-f_x f_y\|_2\le1/16$. Thus $g_x g_y$ still has norm bounded below and has the required two odd parities. By boundedness its squared time change costs at most twice the sum of the individual costs. This last step uses the actual two-time difference, so overlaps between the two families of planes do not affect it.

For all three axes keep those two loops and add $f_z$ winding along $z$ in the $yz$ plane at $x=0$, spreading only in positive $y$ from zero by at most $t$. Thus it lies within one half of the $y$ circle. Let $f'_z$ be its reflection in $y=0$, residing in the other half. Write $M=f_z^2$ and $M'=(f'_z)^2$. Condition on the two $y$ boundary planes. The conditional trace argument in (7) now applies with the **product** $MM'$ as multiplier, since in the two halves the factors are reflected copies. The trace contribution becomes the squared norm of the conditional mean of $M L(A_y)$. Also $\mathbb E MM'$ is the expectation of the square of the conditional mean of $M$, hence at least $(\mathbb E M)^2$. Consequently
$$
   \mathbb E f_y^2 f_z^2\ \ge\ \mathbb E f_y^2 MM'
       \ \ge\ \tfrac14\big((\mathbb E f_z^2)^2-
                           \mathbb E(1-|P_y|^2)\big)
       \ \ge\ \tfrac1{64}-o(1).
$$
Both $f_y,f_z$ live at $x=0$, so the boundary-weighted argument for $x$ gives $\mathbb E f_x^2 f_y^2 f_z^2\ge1/256-o(1)$. Replacing the three factors by their separate averages changes the product in $L^2$ by at most $3/128$. The product therefore retains norm bounded away from zero, and its squared time change costs at most three times the sum of the individual costs. Center signs multiply as required.

Send the temporal period to infinity at fixed lattice parameters, using the [ordinary Perron limit](WILSON_CENTER_SLOW.md#2-slices-and-a-one-plaquette-bound). For each trial reading $G$ the Rayleigh quotient of $G\psi$ for the normalized time transfer is
$$
                  1-\frac{\mathbb E|G(1)-G(0)|^2}{2\mathbb E G(0)^2}
                        \ \ge\ 1-C_\epsilon\alpha^2 ,
$$
where $\psi$ is the normalized even Perron function. Since $J\asymp N/t$, this proves (1). For (2) choose $\epsilon$ with $3p-4+2\epsilon<0$. The seven sector maxima to power $n$ tend to one, and $z(vn)\le z(n)$ by positivity and normalization. This proves both trace bounds.

The argument needs no continuum reconstruction. It identifies seven finite-volume sectors that must be retained in tests at these sizes. It does not furnish a uniform lower estimate as $N$ grows to physical size.

