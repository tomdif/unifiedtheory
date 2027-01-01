# A local observation bound throughout sublinear Wilson couplings

31 December 2026 · Mathematical argument for review · [Balanced pair](WILSON_INTERIOR_CONTINUATION.md) · [Full weak step](WILSON_BALANCED_WEAK_STEP.md) · [Gaussian response](WILSON_POSTERIOR_RESPONSE.md) · [Checks](scripts/check_wilson_interior_advance.py) · [Record](data/wilson_interior_advance.json)

## 1. One patch against an unrestricted receiver

Use the ordinary periodic four-dimensional $SU(2)$ Wilson lattice of time $N$, spatial sides $2N$, coefficient $b\asymp\log N$, and no electric-sector restriction. Let $\nu$ be the one-cut law and $\pi_g$ the single-step coupling balanced to both marginals $\nu$ at temporal coefficient $0\le g\le b$. Let $X_A$ denote all raw spatial links inside a box of radius $a\ge1$ on the first cut. Write $\|\cdot\|_{\rm TV}$ for the probability convention (half the $L^1$ distance). Put $\delta_g=(1+g)/b$.

For the **entire second cut** $Y$ we obtain
$$
 \boxed{\displaystyle
 \big\|{\cal L}_{\pi_g}(X_A,Y)-\nu_A\otimes\nu\big\|_{\rm TV}
       \le C(a+1)^2\delta_g^{1/40}.}                              \tag{1}
$$
This tends to zero for every $g=o(b)$ and $a=o(\delta_g^{-1/80})$. In particular the upper end of the proved range for a fixed patch diverges. The analogous estimate for the ordinary Gaussian experiment holds with $X_A$ taken modulo gauge and the entire observation $O_g$ in place of $Y$. Gauge reduction here matters because the observation uses the frame of $X$.

For a bounded Hilbert feature $D(X)$ of norm at most one on the **whole first cut**, symmetry of the balanced pair gives
$$
 {\mathbb E}_{\pi_g}\|{\mathbb E}[D(X)\mid Y_A]-\nu D\|^2
       \le 4C(a+1)^2\delta_g^{1/40}.                                \tag{2}
$$
Indeed the conditional norm is at most twice the conditional variation distance and at most two. In particular (2) applies to the unit row $\Psi(X)=H(X,\cdot)$ of the [interior comparison](WILSON_INTERIOR_CONTINUATION.md#2-a-bounded-quantity-controlling-the-unbounded-observable). This controls the contribution to $\operatorname{Cov}_{\pi_g}(\Psi(X),\Psi(Y))$ tested against the orthogonal projection of the second feature onto any one patch. The full second feature can depend on all $3(2N)^3$ spatial links. The bound does not control that remainder or prove a mass gap.

The estimates below use finite ordinary Wilson arguments. No pressure or source hypothesis and no high-temperature expansion of the varied step are required.

## 2. Removing an interior at conditional information cost

Use a four-dimensional box $Q=[0,L]^4$ about the patch with $L$ even, $2L^{12}\le b$, $L$ large and $A$ at time $L/2$. Extend the first cut by its ordinary conditional ring. Let $E$ be the links outside the interior, including all boundary links, and $U$ the interior links. An edge with a strictly interior endpoint is interior. In this joint experiment,
$$
 \boxed{\displaystyle I(U;Y\mid E)\le C\big(L^{7/2}\sqrt{g/b}+L^4g/b\big).} \tag{3}
$$
The information is in nats. The estimate holds for conditional information averaged over $E$, with all exceptional fields included.

In the projected step, up to separate endpoint factors, the density is
$$
 C_g(X,Y)=\int\exp\{g X\cdot Y^h\}\,dh ,
$$
where $Y^h$ is the vertex gauge transform and $dh$ is product Haar. Draw $h$ with these conditional weights and set $Y^\sharp=Y^h$. The common-frame pair then has density proportional to
$\lambda_g(X)\lambda_g(Y^\sharp)e^{-g|X-Y^\sharp|^2/2}$ in product Haar by [the frame change](WILSON_POSTERIOR_RESPONSE.md#3-the-common-frame-and-the-balanced-version). The two multipliers are identical. In particular for every link $e$ and $g>0$,
$$
             \mathbb E |X_e-Y^\sharp_e|^2\le 4/g.                  \tag{4}
$$
To see this, for any one real component $i$ translate the first argument of the ambient Gaussian kernel by $t e_i$. The double integral against the two identical finite measures is maximized at $t=0$, since the Fourier representation integrates $\cos(t\xi_i)$ against a Gaussian times the squared modulus of the Fourier transform of the measure. Thus $\mathbb E\exp(tg(X_i-Y^\sharp_i))\le \exp(gt^2/2)$. Differentiate twice at zero and sum the four components. This argument allows arbitrary spatial weights and arbitrary gauge-invariant balancing factors.

Draw an independent $U'$ from the ordinary conditional law given $E$ and write $X'$ for its first cut. Given $E$ the joint law of $(U,Y)$ has log density against the product of its marginals equal to $\log C_g(X,Y)$ plus separate functions of $U,Y$. Subtract the product expectation of this log density from the joint expectation. This gives the forward plus reverse conditional relative entropies, so
$$
 I(U;Y\mid E)\le\mathbb E[\log C_g(X,Y)-\log C_g(X',Y)] .
$$
All densities at a finite mesh are positive and continuous. In the second term replace $X'$ by the gauge-equivalent $\widetilde X'$ in the frame of $X$ specified next. Convexity of the log spin integral in its first ambient argument bounds the last display by
$$
 g\,\mathbb E\sum_e (X_e-\widetilde X'_e)\cdot
             \left(Y^\sharp_e-X_e\right)
       +\frac g2\mathbb E\sum_e |X_e-\widetilde X'_e|^2.            \tag{5}
$$
Here $\widetilde X'$ is chosen without using $h$. The second term follows from unit link norms.

Use the lower temporal face as a common frame. Transport each of $X$ and $X'$ down its own straight temporal paths inside $Q$, including the paths lying in its spatial walls. On the walls and outside the box the two changes of frame agree, extending them by identity outside. Undo the change for $X$ on both arrays to define $\widetilde X'$. Only $O(L^3)$ spatial links can now differ. For each such link, the squared distance in either transported array from the corresponding lower-face link has expectation at most $C L/b$. This is the [one-tick strip estimate (1)](WILSON_SLICE_CURVATURE.md#1-two-estimates) with the spatial direction of the link as clock and a temporal path of length $L/2$ as the word. Both draws have ordinary marginal and the lower-face link is common. Thus $\mathbb E |X_e-\widetilde X'_e|^2\le C L/b$. Apply Cauchy–Schwarz link by link in (5) with (4). This proves (3), including $g=0$ by independence.

For several boxes with disjoint interiors and no face meeting two interiors one can apply the same proof simultaneously, with $E$ their joint exterior and frames agreeing on shared walls. The bound in (3) adds over boxes. This does not give a small bound for a full tiling.

## 3. Screening the ordinary exterior

For a large even $L$ with $L^{10}\le\sqrt b$, $\kappa=L^9/\sqrt b$, and $2a+2\le L/4$, the ordinary law has
$$
 \big\|{\cal L}(X_A,E)-\nu_A\otimes{\cal L}(E)\big\|_{\rm TV}
       \le C\big((a+1)^2/\sqrt L+\kappa+e^{-cL^4}\big) .            \tag{6}
$$
Here are details to allow small $L$ compared to $b$ and unequal periods.

Write $H_Q$ for the sum of all face prices $1-\operatorname{Re} U_f$ in the box, including its boundary, $W$ for the boundary links and $B(W)$ for the minimum of $H_Q$ at fixed boundary. Use the [Dirichlet chart and conditional likelihood (5)–(8)](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral), which concern a single finite box. Choose its monotone forest containing a spanning tree of the four-dimensional central core of radius $a$. The boundary event $G=\{bB(W)\le K L^4\}$ fails with probability at most $e^{-cL^4}$ by $B(W)\le H_Q$ and the [simultaneous Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with $u_f=1/4$ and sufficiently large fixed $K$.

On $G$ use the chart notation $x=x_*+Y_0 z$, $dx=r+z$, with $Y_0$ the tree-zero primitive and $r$ orthogonal to the space of admissible curl fluctuations. That space has real dimension
$$
 D=3[4L(L-1)^3-(L-1)^4]=9L^4+O(L^3)
$$
by counting interior edges minus the interior forest. The conditional distribution on $\|z\|\le D_0L^2$ is within a log density error $O(\kappa+e^{-cL^4})$ of standard Gaussian measure there, without renormalization. Both tails have mass $O(e^{-cL^4})$, for fixed sufficiently large $D_0$. The actual conditional law given $E$ uses the boundary $W$ alone. The independent Haar gauges at strictly interior vertices are restored when reading the links.

For the next bound take $L^{10}\le\sqrt b$, so $\kappa\le 1/L$. On the chart $2bH_Q=\|r\|^2+\|z\|^2+O(\kappa)$. The Gaussian integral of $\|z\|^2$ on its ball is $D+O(L^4e^{-cL^4})$ by the elementary exponential moment of a chi-square variable. The conditional likelihood estimate thus gives
$$
  2\,\mathbb E[bH_Q\mid E]\ge
       (1-Ce^{-cL^4})\|r\|^2+D-O(L^3)\qquad\text{on } G .
$$
In the other direction the [ordinary interior Ward estimate](WILSON_BOUNDARY_WARD.md#1-conclusion) for the three equal-color face products gives $\mathbb E[b(1-\operatorname{Re}U_f)]=3/4+O(L^{-1})$. Indeed the full-space diagonal is $1/2$ per color, take the dyadic radius comparable with $L$, and the squared price correction costs $O(1/b)$ by the simultaneous bound. Each orientation is spatial for some choice of clock. The box for this use embeds in the full torus. Counting $6L^2(L+1)^2$ faces gives $2\mathbb E bH_Q\le 9L^4+O(L^3)$. Comparison, using nonnegativity off $G$, yields
$$
                    \mathbb E[{\bf1}_G\|r\|^2]\le C L^3 .
$$

By the [localized translation (16)](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) there is a vector $v$ with $Y_0v=x_*$ on the core and $\|v\|^2\le C(a+1)^4L^{-4}\|r\|^2$. Compare the conditional patch on $G$ to the fixed output formed from $Y_0 z$ with standard Gaussian $z$ and independent Haar vertex gauges. The comparison costs $C(\kappa+e^{-cL^4})$ in variation for the chart, then at most $\|v\|/2$ for translating the Gaussian by Pinsker. Off $G$ use the bound one. Average and use the preceding second moment. The triangle inequality comparing the unconditional patch with the same fixed output gives (6) in the range $L^{10}\le\sqrt b$ used below. For $\kappa\le c$ alone the preceding mean estimate costs $O(L^3+\kappa L^4)$, so that the first term of (6) is replaced by $C(a+1)^2(L^{-1}+\kappa)^{1/2}$ in that larger range.

## 4. Combining the bounds

Replace the joint law of $(U,Y,E)$ by conditional independence given $E$. By (3) and Pinsker this costs at most $C(L^{7/4}(g/b)^{1/4}+L^2\sqrt{g/b})$ in variation. In the replaced experiment $Y$ is drawn from $E$ by its original conditional kernel. The remaining discrepancy on $(X_A,Y)$ is at most (6) by data processing. Take the largest even $L\le\delta_g^{-1/20}$ when $\delta_g$ is small. Then $L^{10}\le\sqrt b$, and the four powers for $L^{-1/2}$, $\kappa$, $L^{7/4}(g/b)^{1/4}$ and $L^2\sqrt{g/b}$ are at least $1/40,1/20,13/80,2/5$, respectively. For bounded $L$ or a patch too large to fit, enlarge $C$ and use variation at most one. This proves (1).

## 5. Two consequences for the ordinary Gaussian observation

Use the [ordinary fixed prior](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures). The observed variable is $O_s=\sqrt s Z+G_0$ where $Z=X+Y^\sharp$ uses consecutive ordinary slices, the temporal links transport the second back to the first and $G_0$ is standard real Gaussian.

First let the target be the orbit of $X_A$ under the vertex gauges on the patch. Apply the preceding lower-face transport to both slices, using the same temporal lines through time $L/2+1$. This produces $Z^{\rm tr}$ in the frame of the lower face. Each transformed endpoint link differs from the common lower-face link in mean square by at most $C L/b$. Conditional on $E$, the random frame changes at strictly interior vertices of the first slice are product Haar independent of $Z^{\rm tr}$ and the target. Indeed a gauge transformation at each such vertex leaves these two readings and $E$ fixed and acts freely by right multiplication on the corresponding frame change. Frame changes at wall vertices are fixed by $E$. Consequently the law of the target and $O_s$ given $E$ is obtained by adding isotropic Gaussian noise to $\sqrt s Z^{\rm tr}$ and then undoing the frame with independent Haar at those vertices and the known transformations elsewhere.

Replace both transported links in the box by the common lower-face link. Outside the box the transported sum is fixed by $E$, since all its links and the transporters on any walls are exterior. The Gaussian relative entropy to this conditional reference is bounded on average by
$$
         \tfrac s2\mathbb E\|Z^{\rm tr}-Z^{\rm ref}(E)\|^2
                    \le C s L^4/b .
$$
By the entropy chain rule and data processing this bounds the conditional information between the target and the full observation given $E$. Use (6) as above to obtain (1) with this orbit target and the full $O_s$ at $g=s$.

Conversely, for the full gauge-invariant unit vector $\Psi(X)$ and **only the observations on the patch**, there is a sharper bound
$$
 \boxed{\displaystyle
 \mathbb E\|\mathbb E[\Psi(X)\mid (O_s)_A]-\mathbb E\Psi(X)\|^2
       \le C s(a+1)^4/b .}                                         \tag{7}
$$
Gauge $X_A$ to a coordinate tree rooted at one corner. Any transformed link closes a path differing from the canonical path by commuting one edge past at most three straight segments of length $O(a+1)$. Each strip has mean squared chord bounded by $C(a+1)/b$ by the same one-tick strip estimate. The transported second link in that frame differs from the first by a temporal plaquette chord with second moment $O(1/b)$. The inverse tree gauges at nonroot vertices are again independent product Haar given the transformed sum and $\Psi$, by invariance under transformations fixing the root. The Gaussian comparison with the constant sum $2I$ on every link in this frame now gives information at most $Cs(a+1)^4/b$. Pinsker conditionally on the observation gives (7), absorbing a factor two. By [the fixed-prior identity (3)](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) the left side equals the integrated response for the restricted observation.

A full record could encode a collective variable invisible in each small patch. Summing the bounds over a covering gives no useful estimate at fixed physical size. For follow-up the unresolved step is to control the contribution of $\Psi(Y)-\mathbb E[\Psi(Y)\mid Y_A]$ or an aggregate of many patches conditioned on previously disclosed observations. The individual unconditional estimates cannot be substituted for those conditional increments.

## 6. Checks

~~~sh
python3 -B -W error scripts/check_wilson_interior_advance.py | diff -u data/wilson_interior_advance.json -
~~~

The replay checks the exponents and counts, the Gaussian-kernel second moment bound for finite identical measures, and the conditional entropy subtraction on finite examples. It does not verify the Wilson estimates or their uniformity.
