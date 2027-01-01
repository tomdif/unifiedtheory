# A positive invariant vector for a long periodic slab

26 December 2026 · Finite transfer inequality and conditional application · [Orbit count](WILSON_ORBIT_PAIR_COUNT.md) · [Isolation](WILSON_STATIONARY_ISOLATION.md) · [Long thermal boxes](WILSON_LONG_TIME_COLUMNS.md) · [Pressure estimate](WILSON_CUBE_THERMAL_COST.md)

## 1. An inequality at the original cutoff

Let $Q$ be a positive semidefinite self-adjoint transfer operator of norm one with nonnegative integral kernel. Use **ticks** throughout this section. Assume the relevant traces are finite and $d>0$, $z(s)=\operatorname{Tr}Q^s$, and take $S>d$ and $l\ge0$ integral. For a bounded slab reading $|F|\le1$ on $d$ steps write $A_F$ for its operator. Thus $|A_F(x,y)|\le Q^d(x,y)$ pointwise. Use the original time-circle law
$$
           \omega_S(F)=z(S)^{-1}\operatorname{Tr} Q^{S-d} A_F .
$$
Define positive vectors
$$
    a(x)=\left(\frac{Q^S(x,x)}{z(S)}\right)^{1/2},
                  \qquad v=Q^l a .                                 \tag{1}
$$
Use the diagonal from spectral expansion, equivalently from composing equal halves for even $S$. Thus $\|a\|=1$, $\|v\|\le1$. They are invariant under every measure-preserving symmetry commuting with the transfer. In particular they are gauge invariant on the Wilson wall, with all its translation, center and point group symmetries.

Then simultaneously for all the readings,
$$
 \boxed{\displaystyle
   |\omega_S(F)-\langle v,A_F v\rangle|
                  \le \frac{z(S-d)-z(S+2l)}{z(S)}
                            +1-\frac{z(S+2l+d)}{z(S)}.}       \tag{2}
$$
This controls the full slab without any factor for its spatial support or for the number of observables in the slab. The approximating matrix element uses a **single vector** also when $F$ ranges over different slab thicknesses.

Indeed let $\rho=Q^S/z(S)$. Its kernel has modulus at most $a(x)a(y)$ by Cauchy–Schwarz and is real. Therefore for $B=Q^l A_F Q^l$,
$$
 \begin{aligned}
 |\langle a,Ba\rangle-\operatorname{Tr}(\rho B)|
   &\le \int [a(x)a(y)-\rho(x,y)]Q^{2l+d}(x,y)\,dx\,dy\\
   &=\langle a,Q^{2l+d}a\rangle-\frac{z(S+2l+d)}{z(S)}
     \le 1-\frac{z(S+2l+d)}{z(S)} .
 \end{aligned}
$$
With eigenvalues $\lambda_j$ one has $|(A_F)_{jj}|\le\langle |j|,Q^d |j|\rangle\le1$. To compare the other two traces one must take care with this bound. The difference kernel $Q^{S-d}-Q^{S+2l}$ is positive semidefinite. Its entries need not be nonnegative. Consequently the inequality $|(A_F)_{jj}|\le\lambda_j^d$ would be unjustified. Instead the direct spectral comparison gives
$$
   |\omega_S(F)-\operatorname{Tr}(\rho B)|
       \le\frac{z(S-d)-z(S+2l)}{z(S)} .                             \tag{3}
$$
Here one expands on the positive list and sums $\lambda_j^{S-d}-\lambda_j^{S+2l}\ge0$ against the bound one. Combining gives (2).

There is a version using just two traces. For a **fixed** $d$ take $S_0=S-2l-d>0$ and use (1) with $S_0$ instead of $S$. The reference trace in the first comparison is then exactly $z(S)\omega_S(F)/z(S_0)$. In fact as measures on the slab, the nonnegative matrix-element law dominates $z(S)/z(S_0)$ times the time-circle law. It has total mass at most one. Thus
$$
 \left|\omega_S(F)-\langle Q^l a_{S_0}, A_F Q^l a_{S_0}\rangle\right|
                        \le 2\left(1-\frac{z(S)}{z(S_0)}\right).    \tag{4}
$$
The common-vector bound (2) will be useful because we need a single family of product vectors for several delays.

## 2. A long period and a short buffer

Return to physical units. Use the same original $SU(2)$ lattice and reference and analytic estimates as the [stationary isolation note](WILSON_STATIONARY_ISOLATION.md). Let $T=MP$ be a polynomially bounded time length on a spatial $P$ cube as in [the long-period note](WILSON_LONG_TIME_COLUMNS.md). Suppose for some $0<\beta\le1/6$ that
$$
  \lim_{P\to\infty}\limsup_D
    \left[Y_P(T-4P^\beta)-Y_P(T+4P^\beta)\right]=0,\qquad
                         Y_P(t)=\log z(tD).                        \tag{5}
$$
Use grid rounding outward. Put $S=TD$, $l=\lceil DP^\beta\rceil$ in (1). By (2), on slabs of bounded physical time length,
$$
       \omega_S(F)=\langle v,A_F v\rangle+o(1)                     \tag{6}
$$
in the ordered limits, uniformly over all $|F|\le1$. The same holds through physical width $P^\beta$ and includes marks depending on the full spatial cube.

Equation (5) follows for $T/P^{3+\beta}\to\infty$ by log convexity and $Y_P(t_0)\le C P^3$ at a fixed clock. With the [planar pressure comparison](WILSON_CUBE_THERMAL_COST.md#1-quantitative-improvement) it follows for $T/P^{2-a+\beta}\to\infty$ under the hypotheses there, including $a=0$. For example $T=P^5$ needs just the reference estimates. The argument does not require $Y_P(T)\to0$. A vacuum multiplet contributes little to (5) even when it contributes substantially to $Y_P(T)$.

## 3. Counting in the full invariant space

Under (5), the conclusion of [the orbit count (1)](WILSON_ORBIT_PAIR_COUNT.md#1-counting-in-the-trivial-representation) holds also for the ordinary **periodic measurements** on these same boxes. Explicitly, a signal of a bounded local reading at $0<E<m$ forces
$$
      \liminf_D N_{\mathcal V}(nv)\ge c_{n,v}P^{3(n-1)}
            \qquad (n\ge2\ \text{fixed even},\ v>m) .               \tag{7}
$$
In this formula $v$ denotes an energy slope, distinct from the vector (1). The weight concerns signed **differences** of energies in the ordinary periodic measurements. The count is of absolute energies relative to the Perron level.

Here are the details of transferring the proof. Choose an integer $q$ with $\beta q>3(n+1)$, set $R=P^\beta$ and take the same difference of order $q$ as in the orbit count. In the time-circle pairing it has multiplier $2^{-2q}(1-e^{-2E})^{2q}$ on the signed energy difference $E$, so a band inside $0<E<m$ still gives a fixed positive weight. For each fixed delay $t$ (6) applies to this entire pairing. It follows that for every $m_1$ strictly between $m$ and the slope in (7), $A_G v$ has a fixed positive mass below **final energy** $m_1$. Indeed the finite periodic pairing is at least $\gamma e^{-tm}$ by positivity. In the vector pairing, the part at $E_i\ge m_1$ is at most $e^{-tm_1}$ since $\|A_G v\|\le1$. Take one sufficiently large fixed $t$ and then the ordered limits in (6). It suffices here to retain the mass in $[0,m_1)$, including zero. The spatial resolution estimate of the isolation proof therefore applies at all subsequent choices of delay.

More precisely the following three features of the orbit proof are preserved.

1. In the open-row estimate the two time paddings needed to reach the selected cell can be taken **from the powers of $Q$ in (1)**. Each is at most $D R$ ticks when using isolation cutoff $R=P^\beta$. Remaining powers have norm at most one and $\|a\|=1$. The estimate is therefore valid for these exterior vectors with $P^{1/6}$ replaced by $R$. In the spatial resolution estimate use $v=Q^{b'D}Q^{l-b'D}a$ with $b'$ the fixed input padding there. Both $a$ and $v$ are invariant. Thus the same norm estimate on spatial differences applies directly to $A_G v$.
2. For each real delay the pairing with the same $v$ at both ends is an integral in a **positive** finite slab law. Its total mass is $\langle v,Q^{d}v\rangle\le1$ for the slab thickness $d$ in ticks. Jensen's lower bound for an even power is valid also in a subprobability law by placing the missing mass at zero. Spatial translation invariance of the law follows from that of $v$. Projection onto all the required symmetries and the exceptional inversion case in the orbit proof are unchanged.
3. The discarded fraction now costs $O(R^4/P)=o(1)$ relative to the diagonal signal. In the squared norm the distant terms cost $O(N^2 R^{-2q})=o(N/P^3)$ with $N=P^{3n}$. All other sums use exponents exceeding the spatial dimensions needed in that proof. The matrices at every delay use the same vectors $A_{\mathbf x}v$.

Thus (4) and (7) of the orbit proof still hold, with $m_1$ in place of $m$, proving (7). In particular **$o(P^3)$ fully symmetric levels below $G$ imply a periodic local threshold of $G/2$** on these long boxes. The spectral cone and roundness statements of the [long-period argument](WILSON_LONG_TIME_COLUMNS.md#3-local-limits-and-the-column-argument) give a corresponding invariant-mass threshold in the support. This is a conditional improvement on the earlier [fixed-rank $G/4$ test](WILSON_INVARIANT_CUBE_TEST.md). The elementary symmetric clock version in §6 of the orbit proof applies as well.

## 4. Selection by a single invariant Perron level

There is a distinct consequence when one has a gap above **one** level in $\mathcal V$. In finite ticks write $s_*<1$ for an upper bound on the next eigenvalue of $Q$ in that space. For every positive integer $k$,
$$
 (1-s_*^k)(1-|\langle a,\Omega\rangle|^2)
       \le 1-\langle a,Q^k a\rangle
       \le 1-\frac{z(S+k)}{z(S)} .                                  \tag{8}
$$
The first step is spectral expansion within $\mathcal V$. The second is the diagonal kernel comparison of §1. Consequently if that invariant excitation has a positive lower bound in physical energy, use $k=D$ in (8) and (5). The overlap is nonnegative, so $\|a-\Omega\|\to0$. It follows also that $\|Q^la-\Omega\|\to0$. Equation (6) now identifies the long-circle and stationary laws on **all bounded slabs**, uniformly for readings of modulus at most one. There is no need to show convergence of the full thermal trace to one, or to identify the ground state in every other sector.

The invariant count hypothesis in §3 and the stronger extra condition in §4 remain open on the refining Wilson trajectory. None of these estimates supplies nontriviality or reconstruction of a full continuum field.


## Finite checks

The [independent replay](scripts/wilson_orbit_ranks.py) and [record](data/wilson_orbit_ranks.json) include 108 finite positive chains for the slab bounds, 2,184 Fourier masks in thermal return tests, 41,856 tests of the exceptional alignment systems, 7,278 checks of the swapped-center formula, 1,800 placements with seams and four direct counts of projected Walsh products on spatial cubes. The [Lean file](UnifiedTheory/Audit/WilsonOrbitRanks.lean) and [axiom check](scripts/CheckWilsonOrbitRanks.lean) cover 18 scalar and finite-sum deductions. The tests do not establish the Wilson interpolation estimates, the count hypothesis, or a continuum gap.
