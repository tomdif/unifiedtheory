# Testing the Wilson pressure over several consecutive sizes

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Definition with raw integrals](WILSON_DYADIC_TEST.md) · [Earlier clock bound](WILSON_DYADIC_TRANSPORT.md#6-a-shorter-clock-with-a-logarithmic-allowance) · [Finite checks](scripts/wilson_pressure_windows.py) · [Record](data/wilson_pressure_windows.json) · [Lean](UnifiedTheory/Audit/WilsonPressureWindows.lean)

## 1. A larger allowance and an averaged test

Take physical lengths $L_j=2^j L_0$ and nondecreasing integer time multiples $m_j\to\infty$ with $m_{j+1}/m_j\to1$. At each resolution keep the same bare coefficient for both ordinary periodic isotropic $SU(2)$ Wilson integrals and take exact doublings $n_{j+1}=2n_j$ in ticks. Form the difference
$$
 \Delta_j^{\rm raw}=
 \frac{\log Z_b(m_j n_j,n_j,n_j,n_j)}{m_j}
 -\frac{\log Z_b(m_{j+1} n_{j+1},n_{j+1},n_{j+1},n_{j+1})}{16m_{j+1}}.
$$
The common bulk term cancels. Take the mesh and reference volume limits at each fixed index on the [common rectangular extraction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md), obtaining $\Delta_j$. Ordered upper limits suffice for the upper tests below. Use the [ordered level comparison](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) and the same reference pressure and field hypotheses as [the earlier test](WILSON_DYADIC_TRANSPORT.md#1-two-sufficient-bounds).

Write $\epsilon_j=(\log m_j)/m_j$ on the tail where $m_j>1$. Under the above hypotheses,
$$
 \boxed{\displaystyle
     \limsup_{j\to\infty}\frac{\Delta_j}{\epsilon_j}<\frac{15}{16}
       \quad\Longrightarrow\quad E_{\mathsf H}((0,\mu))=0
                    \quad\text{for some }\mu>0.}                 \tag{1}
$$
This raises the earlier sufficient coefficient $45/136$ by a factor $17/6$, with a **strict** inequality in (1). For $m_j=j$, for example, an eventual bound $\Delta_j\le0.9(\log j)/j$ suffices. The coefficient is dimensionless. The argument supplies no numerical value for the mass.

It suffices to control averages. Choose nondecreasing integer widths $k_N\to\infty$, $k_N=o(N)$ such that
$$
 \sup_{|i-N|\le 2k_N}\left(\left|\frac{m_i}{m_N}-1\right|
                    +\left|\frac{k_i}{k_N}-1\right|\right)\to0,
 \qquad d=\limsup_{N\to\infty}\frac{\log k_N}{\log m_N}<1 .
$$
The stronger sufficient test is
$$
 \boxed{\displaystyle
 \limsup_{N\to\infty}
 \frac1{k_N\epsilon_N}\sum_{j=N-k_N+1}^N\Delta_j
                  <\frac{15}{16}(1-d).}                          \tag{2}
$$
For instance $m_j=j$, $k_N=\lfloor\sqrt N\rfloor$ gives $15/32$. The numerical sequence that vanishes off squares and takes the value $(2/5)\log j/\sqrt j$ at squares passes (2) and fails (1). Such a window contains at most one square for large $N$, since consecutive squares near $N$ differ by about $2\sqrt N$. This illustrates the difference between hypotheses. No claim is made that this sequence occurs for a Wilson action.

To obtain (1) from (2) choose an arbitrarily slow width. Pick indices $N_r\ge r^3$ separated by at least $r^3$ so that $m_{N_r}\ge e^r$ and $\log(m_{i+1}/m_i)\le r^{-3}$ for every $i\ge N_r$. Set $k_N=r$ on $[N_r,N_{r+1})$. A neighborhood of radius $2k_N$ meets at most one boundary eventually and the local log ratios tend uniformly to zero. This gives $d=0$ and $\epsilon_i/\epsilon_N\to1$ uniformly there.

**Scope.** The new claim is a sufficient estimate. Neither (1) nor (2) has been established for the actual refining Wilson integrals. In particular these tests involve unbounded physical sizes. The [test at one physical size](WILSON_FINITE_ENTROPY.md) is a different route.

## 2. The cost of a large equal-side trace

Use $Z(t,X)$ for the **bulk-subtracted** limit now, meaning that the common bulk exponential has been divided out. Write
$$
 \begin{aligned}
  Z(t,X)&=\sum_\ell e^{t\eta_\ell(X)},&
  h(X)&=\max_\ell\eta_\ell(X)\ge0,\\
  W(L)&=Z(L,L,L,L),& c(L)&=Lh(L,L,L),\\
  W_j&=W(L_j),& c_j&=c(L_j),\\
  B_j&=m_j^{-1}\log Z(m_j L_j,L_j,L_j,L_j),&
  \Delta_j&=B_j-B_{j+1}/16.
 \end{aligned}
$$
The representation with integer multiplicities and symmetry in all four axes applies above a fixed physical length. The rescalings below eventually lie in this domain on each fixed compact subset of the positive orthant.

Let $q$ be strictly between the left and right sides of (2). For $I_N=\{N-k_N+1,\ldots,N\}$ abbreviate $k=k_N,\ m=m_N,\ \epsilon=\epsilon_N$. By [the telescoping argument](WILSON_DYADIC_TEST.md#1-recovering-a-bound-on-the-vacuum-term),
$$
   0\le c_j\le B_j=\sum_{r\ge0}16^{-r}\Delta_{j+r},\qquad
   \sum_{j\in I_N}B_j\le (16q/15+o(1))k\epsilon .                 \tag{3}
$$
Indeed $I_N+r\subset I_{N+r}$, so its sum of nonnegative differences is at most $q k_{N+r}\epsilon_{N+r}$. For each fixed $r$ the ratio to $k\epsilon$ of the latter product without $q$ tends to one. For all $r$ it is at most $2^r$ on a common tail by $k_{i+1}/k_i\to1$ and eventual monotonicity of $\epsilon_i$. Summability justifies (3). In particular $c_N=O(k\epsilon)=o(1)$. Normalized pressure monotonicity gives $c(L)\le16c_N$ on $[L_N,2L_N]$.

Suppose $W$ is unbounded. Use first upward crossings of integers plus $2/e$, as in [the integer crossing inequality](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth). At each such sufficiently late $L_*\in[L_N,2L_N)$, $W_*=W(L_*)$ is a running maximum and
$$
       W_*(1-e^{-c(L_*)})>1/e,\qquad
       \log W_*\ge (1-d-o(1))\log m .                             \tag{4}
$$
The second inequality follows from $c(L_*)\le C k\epsilon$. We take $N\to\infty$ on these crossings. Since $d\log W(L)/d\log L\le4c(L)$, the total positive variation of $\log W$ from $L_{N-k+1}$ to $L_*$ is $O(k\epsilon)$ by (3). The total negative variation is no larger. Hence
$$
  W_j/W_*=1+O(k\epsilon)\quad(j\in I_N),\qquad
  \sum_{j=N-k+1}^{N-1}|W_{j+1}-W_j|=O(k\epsilon W_*).               \tag{5}
$$
This is where a running maximum matters. Rapid decreases of the trace in an arbitrary window would invalidate the variation estimate.

## 3. A rectangular limit before the crossing

Fix $\sigma>0$ small enough that
$$
       b_0=(1-4\sigma)(1-d)-16q/15>0 .
$$
Put $u_j=(j-N+k)/k$. Use $w_j=\phi(u_j)$ where $\phi$ vanishes off $[\sigma,1-\sigma]$, is one on $[2\sigma,1-2\sigma]$, and is linear on the two remaining strips. Then $0\le w_j\le1$, $\sum w_j\ge(1-4\sigma-o(1))k$, and $|w_j-w_{j-1}|\le1/(\sigma k)$.

For a four-tuple of lengths $\ell$ set
$$
   Z_j(\ell)=Z(L_j\ell),\qquad
   F_N(\ell)=\frac{\sum_j w_j[Z_j(\ell)-W_j]}{k\epsilon W_*}.
                                                                    \tag{6}
$$
Here only the weights in the window are used. In the following compact estimates one may enlarge their support by any fixed number of indices, staying inside $I_N$. Choose a fixed integer $a$ so the compact box is contained in $[2^{-a},2^a]^4$ and contains the unit cube after enlargement if needed. By the [four-side comparison K1347](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md#2-small-cube-excess-gives-a-uniform-preliminary-plateau), increasing lengths from the smaller cube to the rectangle, or from there to the larger cube, costs at most $C_a c_{j-a}$ in log trace. Thus
$$
 e^{-C_a c_{j-a}}W_{j+a}\le Z_j(\ell)\le e^{C_a c_{j-a}}W_{j-a}.
$$
Equations (3)–(5) give the two bounds
$$
   Z_j(\ell)/W_*=1+O_a(k\epsilon),\qquad
   \sum_j |Z_j(\ell)-W_j|\le C_a k\epsilon W_*                    \tag{7}
$$
on the indicated support. For the second use that each adjacent variation in (5) enters at most $2a$ times. This is a bound on the sum of absolute values, which will also control changes of the weights.

Here are the compactness details. For $X=(x,y,z)$ let $E_{j,l}(X)=-L_j\eta_l(L_j X)$. The negative part of each $E_{j,l}$ is at most $C_a c_{j-a}$ on the compact box by K1347. The first clock derivatives of $F_N$ are bounded by secants on a slightly larger box using convexity and (7). The contribution from negative energies is bounded in absolute value by $C_a\sum w_j c_{j-a} Z_j/(k\epsilon W_*)=O_a(1)$. Hence
$$
 \frac1{k\epsilon W_*}\sum_{j,l} w_j |E_{j,l}|e^{-tE_{j,l}}\le C_a . \tag{8}
$$
Comparison with an earlier clock gives the same bound for every fixed higher absolute moment, with its own constant. By symmetry these are bounds on all pure derivatives. For example, multiplying by a smooth compact cutoff and integrating by parts in the largest Fourier coordinate gives rapid decay of the Fourier transforms uniformly, hence bounds on mixed derivatives on smaller boxes. Equivalently one can first use the pure derivatives in the sense of distributions. Pass to a subsequence converging smoothly on compact sets to a symmetric $F$ convex in each clock.

The use of a taper gives a simple scaling law. In $F_N(2\ell)-F_N(\ell)$, replace $Z_j(2\ell)$ by $Z_{j+1}(\ell)$. The terms involving $Z_j(\ell)-W_j$ then have coefficients $w_{j-1}-w_j$, so (7) bounds their normalized contribution by $O_a(1/k)$. The rest is a bounded scalar by (5). Consequently
$$
                  F(2\ell)=F(\ell)+\kappa                         \tag{9}
$$
for a constant $\kappa$. No sign or lower bound on $\kappa$ is needed.

## 4. The long clock forces opposite signs

First, use only the cost of reaching the chosen long times. For every fixed $t>1$, by convexity of $\log Z_j$ between times 1 and $m_j$ on the unit spatial cube,
$$
 \log\frac{Z_j(t,1,1,1)}{W_j}\le(t-1)b_j,\qquad
            b_j=\frac{m_jB_j-\log W_j}{m_j-1}.
$$
By (3)–(5) and the uniform comparison of nearby $m_j$,
$$
 \frac{\sum w_j b_j}{k\epsilon}
      \le 16q/15-(1-4\sigma)(1-d)+o(1)=-b_0+o(1).               \tag{10}
$$
To turn this into an upper bound on (6) one can replace $\log W_j$ in $b_j$ by a common lower bound $a_N=(1-d-o(1))\log m$ from (4)–(5). The resulting $\bar b_j$ still satisfies (10), has maximum absolute value $O(k\epsilon)=o(1)$ and $\sum w_j|\bar b_j|=O(k\epsilon)$. Therefore the total error from the quadratic Taylor remainder of $\exp((t-1)\bar b_j)$, divided by $k\epsilon$, tends to zero. Replacing $W_j/W_*$ by one there and in the linear term also costs $o(1)$. This proves
$$
                      F(t,1,1,1)\le-b_0(t-1).                     \tag{11}
$$

On the other hand let $H(X)=\lim_{t\to\infty} F(t,X)/t=\lim_{t\to\infty}F_t(t,X)$. The limit is finite. For each fixed $t,X$ the positive upper bound on the derivative is given by averaging $L_j h(L_j X)Z_j(t,X)$ with the normalization in (6). By (7) replace $Z_j/W_*$ by one at vanishing cost. Thus on compact sets of spatial lengths the bound is locally uniform and independent of the fixed $t$ after passage to the limit. When $x\ge1$ and $y,z$ are fixed, use K1347 with $2^{-a}<\min(1,y,z)$ to bound $L_j h(L_j X)$ by $C_{y,z}x c_{j-a}$. Convexity supplies the lower bound at time one. In particular
$$
 H(x,y,z)\le C_{y,z} x\quad(x\ge1),\qquad
 H(2X)=H(X)/2,\qquad H(1,1,1)\le-b_0.                             \tag{12}
$$
The last two statements use (9) and (11).

The [ordered-level transport estimate](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) excludes a negative value in (12). We detail its use since the $c_j$ may fluctuate across the window. Put $D_x=x\partial_x$. For fixed small $\delta>0$ use auxiliary physical length $\delta L_j$ in the comparison, and take $2^{-a}$ smaller than $\delta$ and the compact-set lower bound. With the planar slope restored, one has almost everywhere on the $x$ segments
$$
         |D_x E_{j,l}|\le (1+C\delta)|E_{j,l}|+C_\delta c_{j-a}.
$$
This follows from [equation (7) there](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) by $x/(x-\delta)\le1+C\delta$ and K1347 at the two triples. Differentiate $(1+tE)e^{-tE}$ along each ordered branch. Its derivative in $E$ is $-t^2 E e^{-tE}$. Summing and using (8) gives
$$
 |D_x(F_N-t\partial_t F_N)|\le
    (1+C\delta)t^2\partial_{tt}F_N+C'_\delta\max_{i\in I_N}c_i .
$$
One may integrate on segments first, using local Lipschitz continuity of each ordered level and (8) at an earlier time to justify summation. By (3) the error vanishes even with the maximum. Let $N\to\infty$ and then $\delta\downarrow0$. Interchange $x,t$ in the resulting inequality to obtain
$$
            |F_t-x\partial_x F_t|\le x^2\partial_{xx}(F/t).
$$
For fixed $y,z$, set $x=e^s$. Pass to the limit in the two signed inequalities against smooth nonnegative compactly supported test functions of $s$, integrating derivatives by parts. Both $F_t$ and $F/t$ converge locally boundedly to $H$ by convexity and the uniform upper derivative bound. We get
$$
  x^2 H_{xx}+H-xH_x\ge0,\qquad
             \frac{d^2}{ds^2}\big[e^{-s}H(e^s,y,z)\big]\ge0         \tag{13}
$$
in distributions. Here $H$ is continuous on each such line as a finite pointwise limit of convex functions of $x$. Thus the function in brackets is convex in $s$, for instance by smoothing on compact intervals. It is bounded above for $s\ge0$ by (12), so it is nonincreasing. A positive secant would force unbounded linear growth to its right.

Consequently $H/(xyz)$ is nonincreasing in each spatial length. Doubling all three lengths divides that ratio by sixteen. A negative value would increase under this doubling, an impossibility. This contradicts (12), so $W$ is bounded.

## 5. From bounded trace to the field statement

We now have $\sup W<\infty$ on the tail and $c(L)\to0$. [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md#1-assumptions-and-conclusion) give spectral separation above finitely many levels. Under the [field and common-extraction hypotheses of D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) this excludes an interval $(0,\mu)$ of reconstructed energies. Existence of a nontrivial continuum field and uniqueness of its vacuum are separate questions.

The [Lean audit](scripts/CheckWilsonPressureWindows.lean) covers finite variation, weighted shifts, secants, the threshold arithmetic, convexity on the logarithmic coordinate given its derivative bounds, and the final sign comparison. The [rational examples](data/wilson_pressure_windows.json) test finite sums and the two example margins. Neither verifies the analytic inputs, compactness and transport limits or a pressure measurement. The full replay is `python3 -B scripts/check_flux_gaps.py --wilson`.
