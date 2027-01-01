# What would suffice at one terminal scale

23 December 2026 AST · [Gemini Route E proposal, §4](mass_gap_swarm_20261221/route_e_redteam/PILLAR4_CHASM_STRESS_TEST_AND_BREAKTHROUGH_BLUEPRINT.md#4-the-sharpest-single-open-reduction-theorem-conjecture-p4-core) · [Exact flow](WILSON_SYM27_EXACT_FLOW.md) · [Aspect test](WILSON_ASPECT_SEED.md)

## 1. A correction to the proposed implication

The useful suggestion in Route E is to work in one fixed large terminal parameter window. Three distinctions matter for the proposed implication in §4.

* The transfer in (6) of [the last-steps argument](WILSON_SYM27_LAST_STEPS.md) uses bounded aspect ratio and terminal side of order $b^\omega$, $0<\omega<1/4$. Its general bound (1) contains $\exp[-c b+C M(1+\log b)]$ for the replacement of the marked integral by a globally regular one. For arbitrary finite $M=m^3 t$ at **fixed** terminal $b$ there is no guarantee of a small error. In fact in the small polynomial regime of [the refined trace estimate](WILSON_SYM27_REFINED_TRACE.md), $\log z$ at fixed aspect ratio grows as $b\to\infty$.
* The fixed-cylinder bound (1) of [that calculation](WILSON_SYM27_FIXED_CYLINDER.md) assumes $T\ge m$. The proposed short clock satisfies $t\le m/2$. Also the residual upper and lower envelopes (2) of [the cylinder calculation](WILSON_SYM27_CYLINDER.md) retain the invariant and masks. They do not equate an arbitrary-volume integral with its globally regular part.
* A bound on the coarse score alone cannot serve as an equivalent test for the original theory. For example a normalized transition to independent Haar variables has zero coarse score for every input measure. A proof using a more specific transition must also control the fine conditional fluctuations and the transport of observables. Finally the running result (7) of the last-steps argument gives an $O(1+\log B)$ uncertainty in the number of steps for fixed terminal window. It does not give an $O(1)$ uncertainty after matching to a separately prescribed two-loop scale. Identification of a continuum theory requires its own hypotheses as well.

The following is a conditional repair of the finite-box test. The short-clock bound itself is open.

## 2. Full marked integral

For each run to $b_k$ in a fixed compact interval of sufficiently large parameters choose integers $m,t$ with $2t\le m$. When $t\ge C_* b_k$ use
$$
                Q_k(m,t)=\int e^{U_k^{\rm err}}d\widehat{\mathcal W}_k
$$
on $m^3\times t$. For shorter clocks choose $q$ so that $2^q t\ge C_* b_{k-q}$ and use $Q_{k-q}(2^q m,2^q t)$ on both shapes, with $2t$ in place of $t$ on the second. Such a fixed $q$ for all large $k$ is possible even for $t=1$ by the linear upper bound on $b_{k-q}$. All these identities assume the corresponding analytic inputs. By (2) of the exact flow the Wilson ratio is **equal** to the ratio of the $Q$'s. The common scalar cancels. Use $n=2^k m$ and $a=2^k t$. Thus
$$
     \log z_n(a)\le 2\log Q_k(m,t)-\log Q_k(m,2t)                     \tag{1}
$$
with the just specified earlier stopping convention. This follows from $z_n(2a)\le z_n(a)$ for the original transfer. It needs no assertion of reflection positivity of the effective action.

In fact the finite criterion can also use [the earlier marked flow](WILSON_SYM27_MARKED_FLOW.md) alone. Write $Q^0$ for its main integral at the actual stopping index $j$ and $M$ for the shorter output volume there. Add $4C_D M e^{-D b_j}$ to the right side of (1) with $Q^0$ for $Q$, by (10) there. This uses the **full** sum of marks and retained labels. The error must fit within the available slack. With (2) of the extended flow one may take instead $4M e^{-D x_j}$ as the log allowance, by allocating its interaction bound over the torus.

For example at $t=m/2$ the sufficient right-side ceiling in (1) is
$$
                B(2)=\log(1+e^{-6.785/2})>0.033 .
$$
More generally use $B(m/t)$ in (1) of the aspect test. For $n$ sufficiently large and even this gives $\gamma_B(\mathbf N)\ge1/(25n)$ on every spatial rectangle with sides at least $n$. A finite list of pairs, one of which works at each sufficiently deep run, suffices for a uniform lower bound in units of $2^k$. The size of that list has no effect on the bound, which uses its largest spatial side. This statement concerns a lattice spectral gap. It does not claim the missing estimate for the $Q$'s.

## 3. A compact family of limiting pressure functions

One useful consequence requires only the main marked estimate. Set $d=2^k$ and $f_B=\lim_{N\to\infty}N^{-4}\log Z_B(N^4)$ in probability Haar convention. The limit exists by monotonicity in each length of the log partition per site, using integer transfer powers in that direction, and the bounded Wilson action per site at each fixed $B$. For periods $d r_i$ integer put
$$
       p_d(\mathbf r)=d^4\left(\frac{\log Z_B(d\mathbf r)}
                                      {d^4\prod_i r_i}-f_B\right),
       \qquad F_d(\mathbf r)=p_d(\mathbf r)\prod_i r_i .
$$
We claim for every fixed $r>0$,
$$
                  0\le p_d(\mathbf r)\le C_r
               \qquad(\min r_i\ge r,\ k\text{ sufficiently large}).    \tag{2}
$$
In particular this supplies the one-cube pressure hypothesis (A6) in the [companion pressure argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) along these runs in the indicated units.

Choose a dyadic $r_0\in[r/2,r]$. Enlarge $q$ until $2^q r_0$ is an integer at least $C_* b_{k-q}$ uniformly. On cubes of any integer multiple of $d r_0$ stop at $j=k-q$, with the same $j$ and same bare coefficient on each. The log of the main marked integral is bounded by $C_q$ times its remaining site count in absolute value. The upper bound uses (3) of the marked flow, nonnegative leading price and a count of at most two masks per cell. For the lower bound use empty marks and a small cap at each link. The parameter $b_{k-q}$ is uniformly bounded above. Include (10) of that proof in this bound. Therefore with a common $\alpha_{B,j}$ independent of the side, from $K_j$,
$$
       |N^{-4}\log Z_B(N^4)-\alpha_{B,j}|\le C_q 2^{-4j}
                         \qquad(N\in d r_0\,\mathbb N).
$$
Send the multiple to infinity for $f_B$, subtract the estimate at the first multiple and multiply by $d^4$. This costs $2C_q 2^{4q}$. Monotonicity in each length proves (2), even at shapes where no blocking division is possible.

Here are the extraction details, following [the companion plateau argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md). The functions $F_d$ are separately convex on their grids since in each direction they are logs of power sums minus a linear function. Use multilinear interpolation on compact subsets of the positive orthant. The bounds (2) and secants to a slightly larger compact give uniform local Lipschitz bounds. On any sequence $k\to\infty$ extract locally uniform convergence along a subsequence to a symmetric $F$. For every fixed spatial triple $X$ and every $t>0$,
$$
       e^{F(X,t)}=\sum_{j\ge0} e^{t\eta_j(X)},\qquad
          \eta_0(X)\ge\eta_1(X)\ge\cdots,\qquad \eta_0(X)\ge0 .        \tag{3}
$$
To see this, take any grid triples tending to $X$. Include the bulk subtraction in each eigenvalue exponent per scaled time, using $-\infty$ for missing eigenvalues. The largest exponent is bounded on these triples by a fixed-clock trace bound. It is nonnegative by taking the clock to infinity in $F_d\ge0$ at fixed spatial lengths. Pass to an ordered subsequence of the exponents. If the power sum at an earlier grid clock $t_0<t/2$ tending to a positive limit is bounded by $C$, the tail at a grid clock $t'$ tending to $t$ after index $N$ is at most $C(C/(N+1))^{t'/t_0-1}$. Thus the exponents give (3). Their ordered list with integer multiplicities is uniquely determined by $F$, by taking successive largest exponential rates at large $t$ and subtracting them. Consequently no choice of subsequence at fixed $X$ affects the list. The same argument gives continuity in $X$ of each ordered $e^{\eta_j}$, including zero. In particular the Perron-normalized traces converge at every fixed shape in this extraction. There is no exchange of an infinite-volume limit with the removal of the lattice spacing in this argument.

The [fixed-size gap proof](WILSON_SYM27_FIXED_VOLUME.md), with its stronger assumptions, separates the first exponent from the rest at every fixed dyadic spatial cube side. For side $u/2^v$, apply it at depth $k-v$ and terminal parameter in the corresponding bounded interval, multiplying the scaled bound by $2^v$. This argument permits arbitrarily large fixed numerators, but gives no uniform lower bound as those numerators grow.

## 4. A simultaneous obstruction to a gap

Suppose the following lattice conclusion fails along the runs with $k\to\infty$. There exist $c,R>0$ such that for all sufficiently deep runs,
$$
                    d\,\gamma_B(\mathbf N)\ge c
                         \quad(\min_i N_i\ge R d).
$$
Then there is **one** limiting table (3) such that at every real $m>0$ and $0<t\le m/2$,
$$
           \sum_{j\ge1} \exp[t(\eta_j(m,m,m)-\eta_0(m,m,m))]
                                \ \ge\ \exp[-6.785\, t/m].            \tag{4}
$$
Indeed take a sequence with $\min N_i/d\to\infty$ and $d\,\gamma_B(\mathbf N)\to0$, and extract as above. If any pair violated (4), the strict margin would give (1) of the aspect **test** directly for the original normalized traces on an even grid cube tending to $m$ at grid clock tending to $t$, rounded down at the endpoint. The aspect result would give a positive lower bound for $d\,\gamma_B(\mathbf N)$ on that same sequence. This is impossible. The argument uses a single extraction for all shapes. No prescribed common size for a successful test on all extractions is required. By continuity even dyadic test pairs suffice when looking for a strict violation.

Consequently ruling out (4) for every extracted table is sufficient for the stated uniform lattice conclusion. This is a dynamical requirement on the Wilson family. Positivity and the rectangular trace representations alone permit gapless examples. Neither (2) nor positivity of the gap at each fixed dyadic cube rules out (4).

