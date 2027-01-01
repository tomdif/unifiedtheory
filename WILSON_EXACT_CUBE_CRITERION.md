# A logarithmic covariance test on exact cubes only

27 December 2026 (New York) · Conditional continuum implication for review · [Complex strip](WILSON_DIAGONAL_STRIP.md) · [Fisher information](WILSON_DIAGONAL_FISHER.md) · [Balanced entropy estimate](WILSON_BALANCED_ENTROPY.md) · [Earlier inverse-area test](WILSON_MEAN_CUBE_ENTROPY.md)

## 1. What would suffice

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson model on a common-coefficient extraction with the rectangular bounds and positive spectra of [A6 and A69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md), all sectors, the [arc comparison](WILSON_BRIDGE_GRADIENT.md) and the selected field and reconstruction hypotheses of [the one-cube argument](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). The auxiliary cubes must carry the coefficient of the large reference at each cutoff. Only the test below is new physical input.

On each exact $s^4$ cube with $16\mid s$, take the supremum
$$
       D_s=\sup_{|f|\le1,\ f=f^{\rm op}}
           \operatorname{Cov}\!\left(f(X_0,X_{s/4}),
                                    f(X_{s/2},X_{3s/4})\right)
$$
with $X_i$ the complete spatial cuts, $f$ real, symmetric and gauge invariant on each cut independently. The supremum precedes the mesh limit. Let $D(P)$ bound the lower limit at physical side $P$ on the extraction. A sufficient **open** hypothesis for a positive selected gap is
$$
 \boxed{\displaystyle
    D(P)=o\!\left(\frac{1}{(\log P)^2(\log\log P)^2}\right).}        \tag{1}
$$
For example an upper bound $(\log P)^{-2.01}$ for all sufficiently large $P$ suffices. It suffices to have (1) on a dense set with the same envelope. There is no covariance hypothesis at any other time period on the same spatial cube. The power of the physical side in [the earlier test](WILSON_MEAN_CUBE_ENTROPY.md) has disappeared. The corresponding numerical or analytic bound for the Wilson measures has **not** been established.

In fact take $\theta=\log P$, start sufficiently far out at $\theta_0$ and let $J_j=[\theta_0+j-1,\theta_0+j]$, $j\ge1$. Write $D(\theta)$ for $D(e^\theta)$ in the log coordinate. A more general sufficient envelope is measurable, bounded by $10^{-14}$ on this tail, and satisfies
$$
   d_j=\left(\int_{J_j} D(\theta)\,d\theta\right)^{1/2},\qquad
       \sum_{j=1}^n d_j\le C+10^{-7}\log\log(n+3).                 \tag{2}
$$
One may assume the covariance comparisons almost everywhere in this version. The numerical constants are conservative. The pointwise condition (1) gives such an envelope by summing $o(1/(j\log j))$. Taking a continuous envelope for a dense set in (1) makes the spectral comparisons below extend by continuity.

## 2. Bounding the entropy along the diagonal

Let $H(\theta)$ be the entropy of the ordered thermal probabilities on the exact cube and
$$
     B_j=1+\sup_{\theta_0-\log4\le y\le\theta_0+j} H(y),\qquad
                                                   A_j=\sqrt{B_j}.
$$
At fixed $n$ use [one balanced center](WILSON_BALANCED_ENTROPY.md#1-fix-the-scale-of-the-bounded-test-throughout-a-log-interval) throughout $[\theta_0,\theta_0+n]$ with $B=B_n$. The bound $\mathbb E T^2\le21\cdot10^{-14}$ extends everywhere by continuity. The discrepancy between the center and $H$ is at most $.005 B_n$ at each end of any interval, using (2) of that proof. By its [integrated estimate (5)](WILSON_BALANCED_ENTROPY.md#3-integrating-over-a-fixed-window), reaching the largest entropy after $\theta_0$ costs at most $1.08\cdot10^6 \, A_n\sum_{j\le n} d_j A_j$ in center change. Therefore, also when the maximum is attained before $\theta_0$,
$$
        B_n\le B_0+.01 B_n+1.08\cdot10^6 A_n\sum_{j=1}^n d_j A_j,
 \qquad
        A_n\le2 A_0+1.2\cdot10^6\sum_{j=1}^n d_j A_j .              \tag{3}
$$
In the last step divide by $A_n$ and use $B_0/A_n\le A_0$. Let $C_*=1.2\cdot10^6$. The last coefficient $C_*d_n$ is at most $.12$. Iterating the bound on the right-hand side of (3) gives
$$
 A_n\le 2 A_0\prod_{j=1}^n(1-C_*d_j)^{-1}
        \le 2 A_0\exp\left(2C_*\sum_{j=1}^n d_j\right).
$$
We have in particular
$$
                     B_n=O((\log(n+3))^{.48})=o(\log n).            \tag{4}
$$

## 3. A single level and the earlier clock

For the unrestricted gauge-invariant test, the probability $p_1$ of the second largest eigenvalue satisfies $p_1\le4D$. This is the [two-eigenfunction sign argument](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) at the tested mesh, followed by spectral convergence. Set $p_1=0$ if absent. The inequality on a continuous envelope extends from a dense set because the ordered probabilities are continuous by [the Fisher argument §2](WILSON_DIAGONAL_FISHER.md#2-ordering-and-derivatives).

There are arbitrarily large $j$ with $d_j\le 1/j$, since otherwise (2) would fail. In such an interval take a successful point with $D\le2/j^2$, so $p_1\le8/j^2$. At that size $P$, $Y_P(P/4)\le64 B_j$ by the pressure comparison, where $Y_P(t)=\log z_P(t)$ in Perron units. Consequently
$$
 \begin{aligned}
       z_P(P/2)-1
            &=e^{Y_P(P)/2}\sum_{i\ge1}\sqrt{p_i}\\
            &\le e^{H/2}p_1^{1/4}\sum_i p_i^{1/4}
             \le(8/j^2)^{1/4} e^{65B_j}\longrightarrow0 .
 \end{aligned}                                                     \tag{5}
$$
Here $p_0$ denotes the first probability. Thus $z_P(P)/z_P(P/2)^2\to1$ along the chosen sequence. Choose **one finite** physical $P$ there with limiting purity strictly above $.9369$. At this fixed size convergence with earlier-clock slack gives the lattice purity bound on sufficiently fine meshes of the extraction. [The purity theorem](WILSON_ENTROPY_SEED.md#1-results) and its signed spectral estimate now give a selected gap at least $1/(30P)$ with the stated reconstruction assumptions. For uniformity across extractions use uniform reference data, initial entropy bounds, starting sizes and envelopes. The uniform bound on a finite next successful index follows from the divergent harmonic sum against (2). One cannot use a measured size running to infinity with the reference volume in the final lattice implication.

## 4. Symmetric tests during the entropy argument

Only (5) uses signs that may fail to respect a simultaneous spatial symmetry. One can impose simultaneous spatial symmetries throughout (2) if there is instead the following extra bound on the late cubes:
$$
         \liminf_{\rm mesh}\sup_{f=\pm1}
             \operatorname{Cov}(f(X_0),f(X_{s/2}))\le .002 .
$$
Gauge invariance is still allowed, but no other symmetries are required in this sign bound. Here is the change to §3.

Use the same successful points $D\le2/j^2$ and $B_j$ in (4). At these points take the balancing test at scale $L=1024\sqrt{65B_j}$. Write $T_i=\tanh((m-W_i)/L)$ where $W_i=-\log p_i$ as in [the center calculation](WILSON_BALANCED_ENTROPY.md). Since $p_0\ge e^{-B_j}$, one has $|T_0|^2\le 42 e^{B_j}/j^2$. The inverse hyperbolic tangent on $[-1/2,1/2]$ has derivative at most 2. On $|T_i|\le1/2$, for $j$ large,
$$
                X_i=W_i-W_0\le 2L(|T_i|+|T_0|).
$$
The exceptional probability is at most $168/j^2$. Since $\Pr(X>x)\le e^{64B_j-3x/4}$, Cauchy–Schwarz on the exceptional set and the preceding inequality give $\mathbb E X\le j^{-1+o(1)}$. The probability of $X>j^{-1/4}$ is then at most $j^{-3/4+o(1)}$. On this last set Hölder gives
$$
    \mathbb E[e^{X/2}\mathbf1_{X>j^{-1/4}}]
          \le (\mathbb E e^{3X/4})^{2/3}
                              \Pr(X>j^{-1/4})^{1/3}\longrightarrow0 ,
$$
since the first expectation is at most $e^{64 B_j}$. This proves $Y_P(P/2)-Y_P(P)\to0$. The [cosine inequality](WILSON_CUT_COSINES.md#1-the-ratio-test) gives $1-e^{-Y_P(P)}\le o(1)+.001\pi$. The negative log purity is therefore eventually below $-\log(.9369)$, as required.

The proof uses the analytic comparisons linked above. Its scope is the common-coefficient selected family with the stated field assumptions. Even an exact evaluation of a small collection of local probes on a few coarse grids would leave the required covariance bound for all admissible readings open.
