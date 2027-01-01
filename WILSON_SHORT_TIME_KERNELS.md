# Recovering all short-time kernels from one thermal circle

27 December 2026 (New York) · Research proof for review · [Fixed-size input](WILSON_CUT_PARTITIONS.md) · [Semigroup and density limit](WILSON_THERMAL_CUT_SPACE.md) · [Finite controls](WILSON_CUT_SPACE_CHECKS.md)

## 1. Result

Use the fixed $P$ and the extraction of [the semigroup argument](WILSON_THERMAL_CUT_SPACE.md), including its history and irreducibility assumptions. Write $H=P/2$, $s=P D_N$ even, $Z_N=\operatorname{Tr}Q_N^s\to Z$. Use the true thermal marginal $\pi_N$, the limit record law $\nu$ and their coupling on $\Xi$. Regard every kernel below as lifted to two independent copies of that coupling. The physical transfer $Q_N$ is in Perron units, and $K_{N,k}$ denotes its integer power in thermal coordinates.

At **every** $t>0$ the limiting operator $T_t$ is represented by a symmetric integrable kernel $K_t$ on $\nu^{\otimes2}$, strictly positive almost everywhere. Moreover
$$
             \boxed{\displaystyle
         \|K_{N,k_N}-K_t\|_{L^1(\xi^{\otimes2})}\to0
                    \qquad (k_N/D_N\to t>0).}                     \tag{1}
$$
For every fixed number $b\ge2$ of distinct times on this circle with limiting gaps $t_1,\ldots,t_b$, cyclic indices understood, the limiting law relative to $\nu^{\otimes b}$ is
$$
                  W=Z^{-1}\prod_j K_{t_j}(x_j,x_{j+1}) .         \tag{2}
$$
The fine densities converge in $L^1$ on the product coupling. In particular joint and independent probabilities of arbitrary moving events go to zero together. The earlier [cut law theorem](WILSON_MUTUAL_CUT_LAWS.md) needed all gaps longer than twice an available reference clock. Here there is **no lower bound on a fixed gap except positivity**. The number of observations and all limiting spacings are held fixed as the mesh is removed.

The issue is loss of mass on exceptional pairs. Dividing a two-cut density by the kernel on the complementary arc gives an apparent limit in measure. A singular part of the short-time transition could still be missing. A third cut rules out exactly this loss.

## 2. Long arcs and the apparent short kernel

For $t>H$ one has Hilbert–Schmidt convergence by the squared eigenvalue tails at $P$ and the coordinate coupling. At $t=H$ use this first only at **exact** half-circles $k=s/2$. Denote these limiting kernels by $K_t$. At $H$ the squared row norm is $Z$ almost everywhere. For $t>H$ write the row as $T_{t-H}K_H(x,\cdot)$. The identity holds by Hilbert–Schmidt composition, equivalently by applying the spectral expansion to the row for almost every $x$. By positivity improvement this row is positive almost everywhere. Thus $K_t>0$ almost everywhere at every $t>H$. At this stage only nonnegativity is needed at $H$.

For $0<t<H$, take any $k/D_N\to t$. The two-cut density
$$
             Z_N^{-1}K_{N,k}K_{N,s-k}
$$
is a pointwise product, and converges in $L^1$ by [the full circle result §4](WILSON_THERMAL_CUT_SPACE.md#4-full-convergence-on-the-actual-circle). Denote the limiting density by $W_{t,P-t}$. The complementary kernel converges in $L^2$ to $K_{P-t}>0$ almost everywhere. Hence
$$
      K_{N,k}\longrightarrow A_t=Z W_{t,P-t}/K_{P-t}
                                     \quad\text{in measure}.       \tag{3}
$$
The limit is a nonnegative symmetric function of the two limit records only. We use $A_t$ for the corresponding operator as well.

For nonnegative bounded $f,g$ of the limit records, Fatou along an almost surely converging subsequence and [operator norm convergence](WILSON_THERMAL_CUT_SPACE.md#3-why-no-other-functions-on-the-records-are-needed) imply
$$
              0\le\int f(x)A_t(x,y)g(y)\le\langle f,T_tg\rangle .
$$
In particular $A_t$ is integrable. For general bounded $f,g$ take absolute values inside, obtaining the bound $\|f\|_2\|g\|_2$. Thus it defines a bounded operator and $0\le A_t\le T_t$ in the order of positivity-preserving maps. All comparisons from here through §3 use this order. For integral kernels the order implies pointwise comparison almost everywhere, since nonnegative rectangle integrals imply positivity of the measure on the product sigma field.

## 3. A third cut eliminates all singular loss

Set $u=H-t>0$. Take the exact three arcs $k,s/2-k,s/2$. Equation (3) gives convergence in measure on the first two, and the last converges in $L^2$. Their product divided by $Z_N$ already converges in $L^1$ by the same circle result for **three** cuts. Its limit is therefore
$$
                    Z^{-1} A_t(x,y)A_u(y,z)K_H(z,x).
$$
Integrating out $y$ must give the two opposite cuts, because marginalization contracts $L^1$. This yields
$$
           (A_t A_u)(x,z)K_H(z,x)=K_H(x,z)^2 .                    \tag{4}
$$
Here the parentheses are operator composition, with the nonnegative integral justified by Tonelli. Its kernel is integrable by testing on constants. Since the maps preserve positivity,
$$
                   0\le A_t A_u\le T_tT_u=T_H .
$$
On the zero set of $K_H$ this forces the composite kernel to vanish. On the complement (4) forces it to equal $K_H$. No strict positivity at the half-circle was used. Thus
$$
           0=T_H-A_t A_u=(T_t-A_t)T_u+A_t(T_u-A_u).                \tag{5}
$$
Both terms preserve positivity, so each vanishes on the positive cone and therefore everywhere. As $T_u$ has dense range by self-adjointness and injectivity, the first equality gives $T_t=A_t$. This proves the kernel assertion for arbitrary $0<t<H$.

Finally $\int K_{N,k}=\langle1,K_{N,k}1\rangle\to\langle1,T_t1\rangle=\int A_t$ by operator convergence. Combined with (3), convergence of these masses gives $L^1$ convergence by nonnegativity. This is the step that cannot be obtained from convergence in measure alone.

## 4. Completion at the half time and positivity

For clocks tending to $H$ from either side, split into two positive integer parts both tending to $H/2$ in physical units. Each kernel converges in $L^1$. To justify multiplying these operators, let $B_N\to B$ be one factor in $L^1$ and $C_N\to C$ the other. Here all are symmetric nonnegative kernels of contractions and the operators converge in norm. Set
$$
                r_N(y)=\int |B_N(x,y)-B(x,y)|\,d\xi(x).
$$
Then $\|r_N\|_1\to0$ and $\|r_N\|_2\le2$ by applying the contractions to 1. Thus $r_N$ tends weakly to zero in $L^2$, by approximating each test by bounded functions. The error in $L^1$ of $(B_N-B)C_N$ is bounded by $\langle r_N,C_N1\rangle\to0$ since $C_N1\to C1$ strongly. The other term $B(C_N-C)$ follows by transpose. This proves (1) also at $H$.

For any positive time $a$ the kernel row at time $a/2$ is nonzero for almost every $x$, since $T_{a/2}1>0$ almost everywhere. For a nonzero row, truncate it at a finite height to get a nonzero nonnegative $L^2$ function. Its image under $T_{a/2}$ is strictly positive almost everywhere by positivity improvement and is bounded above by the time-$a$ row. This uses the semigroup identity of the nonnegative kernels, justified by Tonelli and tests on rectangles. It proves strict positivity of $K_a$ at **each** positive time.

Equation (2) now follows by convergence in measure of the products in (1) and uniqueness of the $L^1$ limit of the full density. In particular the limit is a probability with a positive density. Suppose a sequence of events has independent probability tending to zero. Lift the events to the product coupling and use $L^1$ convergence to deduce the same for the joint probabilities. Conversely the independent probability is bounded by
$$
         \Pr_{\xi^{\otimes b}}(W\le\delta)
               +\delta^{-1}\left(\Pr_{\rm joint,N}(E_N)
                                     +\|W_N-W\|_1\right).
$$
First take the limit and then $\delta\downarrow0$. These two implications hold on the full sequence by taking a further extraction along any supposed violation. They apply to arbitrary events on entire cuts. The conclusion also holds for gaps varying in a compact subset of the positive simplex by subsequence extraction.

## 5. Consequences for the continuum problem

The positive unit ground function $g_0$ gives the reversible transition density $K_t(x,y)/(g_0(x)g_0(y))$ with respect to $g_0^2\,d\nu$. It integrates to one for almost every starting point and satisfies the semigroup identity. The ordinary loop laws (2) are unchanged by this transformation, including their reference measures. This gives a common set of finite-dimensional probabilities on one time circle, and a stationary reversible evolution on the line. Strong continuity on $L^2$ gives stochastic continuity in the stationary law for every bounded measurable single-cut reading by expanding its mean squared difference. No pointwise sample regularity of the original gauge fields is inferred.

Every bounded test of a group of cuts can now be compared across the mesh by its conditional mean under the coupling, as in [the visible window argument](WILSON_VISIBLE_CUT_LIMIT.md#3-the-true-four-cube-readings). A product of tests of disjoint groups incurs at most $\|W_N-W\|_1$ for unit sup norms. This includes tests that change with the cutoff. Earlier-time heat traces can still be infinite under the abstract hypotheses. The kernel result uses the density of three actual observations in place of assuming these traces finite.

The argument retains the thermal state space at every fixed admissible $P$. It does not give a lower bound independent of $P$ on the energy above the vacuum, control energy differences of thermally occupied pairs at growing $P$, or establish uniqueness of the extracted field theory. These are separate issues when passing to infinite physical volume.

