# Equivalence of the joint and independent cut laws at fixed physical volume

27 December 2026 (New York) · Proof for review · [Earlier joining comparison S1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md) · [Pressure input](WILSON_LONG_TIME_COLUMNS.md) · [Application to sweeps](WILSON_TEMPORAL_HEAT_SWEEP.md)

## 1. Statement

Use the four-dimensional periodic Wilson cubes with physical side $P$ large and fixed throughout this argument, with $D$ ticks per unit. Let $Q=Q_D$ be the ordinary time transfer divided by its Perron root. It is positive semidefinite, has nonnegative kernels at positive integer powers, and includes the gauge projection. For the proof assume the following two bounds at the actual coefficients as $D\to\infty$.

1. For a fixed integer $t_0>0$ with $P>4t_0$, $\operatorname{Tr}Q^{Dt_0}\le C_P<\infty$. This follows from [the one-reference hypothesis](WILSON_LONG_TIME_COLUMNS.md#1-allowing-a-cold-time-direction) for large enough $t_0$ and $P$. In true bulk units the spatial-torus Perron factor per tick is at least one, by taking a long-time root of the bulk-subtracted partition function. No bound uniform in $P$ is assumed for this trace.
2. The product of the two marginal laws of the cuts at $0,P/2$ is contiguous with respect to their joint law. That is, vanishing probability under the joint law implies vanishing probability under the product, for **any** sequence of two-cut events. This is the qualitative part of S1. A bound on the reverse relative entropy at fixed $P$ suffices by the binary entropy inequality. The estimates for the selected histories in S1 are used conditionally here.

Let $\pi_D$ be the true one-cut probability on this ring. Take any fixed finite number $b\ge2$ of time cuts in cyclic order such that their gaps in physical units converge to numbers $s_j>2t_0$ with $\sum s_j=P$. Denote their true joint law by $\mu_D$. Then
$$
 \boxed{\displaystyle
             \mu_D(E_D)\longrightarrow0
           \quad\Longleftrightarrow\quad
             \pi_D^{\otimes b}(E_D)\longrightarrow0 .}              \tag{1}
$$
Only fixed-volume contiguity is asserted. In particular this is not a likelihood bound uniform over arbitrarily many records. The conclusion works for events varying arbitrarily with the mesh and requiring all fine spatial links. The strict gap restriction is convenient for the proof and has not been optimized.

## 2. Uniformly bounded low eigenfunctions in the right reference

Let $v_i$ be an orthonormal real transfer list for its positive spectrum, in the original cut reference $dx$, with eigenvalues $\exp(-E_i/D)$ in decreasing order. Write $Z_D=\sum_i e^{-PE_i}$. The thermal reference and its features are
$$
       \pi_D(x)=\frac{1}{Z_D}\sum_i e^{-PE_i}v_i(x)^2,\qquad
       f_i(x)=v_i(x)/\sqrt{\pi_D(x)} .
$$
The diagonal identity follows also by squaring the half-kernel in the second variable, so it holds almost everywhere without invoking convergence of a series on a null diagonal. The functions $f_i$ are orthonormal in $L^2(\pi_D)$. Crucially,
$$
                 |f_i(x)|\le \sqrt{C_P}\, e^{PE_i/2}.              \tag{2}
$$
The bound is for the **thermal** cut reference, which need not be the square of the vacuum vector. At each positive integer tick length $l$ the kernel relative to these references is
$$
      K_{D,l}(x,y)=\frac{Q^l(x,y)}{\sqrt{\pi_D(x)\pi_D(y)}}
                 =\sum_i e^{-l E_i/D} f_i(x) f_i(y).
$$
Use the equality in $L^2$ when $2l/D\ge t_0$. These kernels compose by integrating against $\pi_D$.

From any sequence of meshes extract a subsequence along which every $E_i$ converges in $[0,\infty]$, appending infinite entries if necessary. Call the finite limits $e_i$ and restrict the following lists to those indices. The bound $i e^{-t_0 E_i}\le C_P$ prevents accumulation at finite energy. For clocks $s>t_0$ the trace tails are uniform since
$$
       \sum_{E_i>L} e^{-s E_i}\le C_P e^{-(s-t_0)L}.
$$
In particular $Z_D\to Z=\sum_i e^{-P e_i}\ge1$ and $\sum_i e^{-t_0e_i}\le C_P$. By (2), after a further extraction the joint laws of all finite lists of the $f_i(x)$ with finite limiting energies converge for $x\sim\pi_D$. Use the resulting countable product probability space $(\Omega,\nu)$ with real coordinate functions $g_i$. Every fixed finite list was uniformly bounded along the extraction, so the $g_i$ are orthonormal. This construction only needs weak convergence of these finite-dimensional laws. It does not presume a continuum configuration space for a sharp time cut.

For any finite list of pairs among independent cut samples, allow varying integer lengths $l/D\to s>t_0$ for each pair of **different sample indices**. Jointly under the product reference the associated kernels converge in distribution to
$$
                    K_s(x,y)=\sum_i e^{-s e_i}g_i(x)g_i(y).
$$
Indeed truncate to finitely many terms and use the joint convergence of the coordinate lists. The $L^2$ tail squared for a kernel is the sum of the remaining $e^{-2 l E_i/D}$ by orthonormality, uniformly small. This also handles indices escaping to infinite energy. No independence between different edges of a cycle is used.

## 3. Positivity at shorter clocks

For $\nu\otimes\nu$-almost every pair the series for $K_s(x,y)$ is analytic in $\operatorname{Re}s>t_0$. Indeed the sum of the absolute values with real part any fixed rational $\sigma>t_0$ is integrable by $\sum_i e^{-\sigma e_i}<\infty$ and $\|g_i\|_1\le1$. Use all such rational $\sigma$ and local uniform convergence. It is nonnegative at every real $s>t_0$ on a set of full measure, by convergence in law of the nonnegative kernels at rational limiting clocks and continuity.

At the particular clock $P/2$ the pair density is $K_{D,PD/2}^2/Z_D$ with respect to the product reference. Its limiting random variable is positive almost surely. Otherwise one can choose continuity points $\delta\downarrow0$ and then a diagonal subsequence on which the events that this density is below $\delta$ have product probability bounded below by a fixed positive number. Their true probabilities are at most $\delta$, contradicting input 2. Hence for almost every pair the analytic function just constructed is not identically zero. Its real zeros have Lebesgue measure zero. Fubini now implies that for Lebesgue-almost every $s>t_0$, the kernel $K_s$ is positive on almost every pair.

For **each** prescribed $s>2t_0$ choose $a\in(t_0,s-t_0)$ for which this holds at both $a$ and $s-a$. By orthonormality,
$$
                     K_s(x,y)=\int K_a(x,z)K_{s-a}(z,y)\,d\nu(z)
$$
as Hilbert–Schmidt kernels. The right side is strictly positive almost everywhere, by Fubini. This last composition removes any exceptional clock. A bound on the first two eigenvalues alone would not justify the analytic nonvanishing step for arbitrary thermal cut states.

## 4. The cycle density and common functions

With cyclic indices, the density of $\mu_D$ with respect to $\pi_D^{\otimes b}$ is
$$
          W_D= Z_D^{-1}\prod_{j=1}^b K_{D,l_j}(x_j,x_{j+1}).
$$
Under the independent reference it converges along the extraction in law to $W=Z^{-1}\prod_j K_{s_j}(x_j,x_{j+1})$, strictly positive almost surely. Its expectation is one. Indeed the integral is $Z^{-1}$ times the trace of the composed kernels, equal to $Z$ before division by orthonormality. The kernel trace identity follows by Hilbert–Schmidt approximation and Cauchy–Schwarz, pairing one kernel with the product of the others. All the real kernels are nonnegative.

The $W_D$ are uniformly integrable along this subsequence. To see it, use convergence of $\mathbb E\min(W_D,M)$ at every fixed $M$ and equality of the first moments, then let $M\to\infty$. Thus events of vanishing product probability have vanishing true probability. Conversely
$$
       \pi_D^{\otimes b}(E_D)
       \le \pi_D^{\otimes b}\{W_D\le\delta\}+\delta^{-1}\mu_D(E_D).
$$
Use weak convergence and then $\delta\downarrow0$. Both conclusions hold on the full sequence, since every subsequence has a further subsequence with this proof.

As a consequence, for any two disjoint sublists of these cuts, let $A_D,B_D$ be uniformly bounded real functions of the respective sublists satisfying $\|A_D-B_D\|_{L^2(\mu_D)}\to0$. Then
$$
                      \operatorname{Var}_{\mu_D} A_D\to0 .          \tag{3}
$$
Indeed (1) transfers convergence in probability to the product, and boundedness gives convergence in squared mean there. Under the product, independence gives the sum of the two variances and the squared difference of means. Hence $A_D$ approaches a sequence of constants. Transfer back by (1) and boundedness. This is a statement about approximate agreement in the mesh limit, which would not follow from mutual absolute continuity at each finite mesh. It also applies when the functions and the limiting state spaces have no common pointwise realization.

