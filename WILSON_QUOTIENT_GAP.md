# A physical gap criterion using only center-blind observations

27 December 2026 (New York) · Conditional proof for review · [Sector comparison](WILSON_QUOTIENT_LAG.md) · [Neutral center](WILSON_QUOTIENT_ENTROPY.md) · [Neutral amplification](WILSON_NEUTRAL_DISC.md) · [Adjoint records](WILSON_CENTER_RECOVERY.md)

## 1. Statement

Use the common-coefficient rectangular extraction, positive ordinary and neutral thermal sublists and earlier trace inputs of [the neutral-center proof](WILSON_QUOTIENT_ENTROPY.md), the [neutral purity implication](WILSON_NEUTRAL_DISC.md#1-one-input-uniform-in-the-coupling) and the field, approximation, translation and reconstruction inputs of [A198–200](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md). All lattice comparisons must be at the actual reference coefficient on the same extraction.

At physical side $P$ use the ordinary periodic $s^4$ Wilson cube with $16\mid s$. For two complete spatial cuts at lag $l$ let
$$
 D_l=\sup_f\operatorname{Cov}
     (f(X_0,X_l),f(X_{s/2},X_{s/2+l})).
$$
Use all real symmetric tests bounded by one and invariant under independent spatial gauge transformations **and independent electric center flips on each cut**. Impose the following **open Wilson estimate** on a dense set on a tail of physical sides with the little-oh uniform there:
$$
 \boxed{\qquad
 D(P):=\liminf_{\rm mesh}
       \max_{\substack{7s/32\le l\le s/4\\ l\ {\rm even}}}D_l
            =o\big(((\log P)\log\log P)^{-2}\big).\qquad}          \tag{1}
$$
Then there is a positive gap in the selected theory under the stated inputs. In particular $O((\log P)^{-2-\delta})$ for any $\delta>0$ would suffice. Only the **exact four-cube** is measured, at ordinary positive lattice weights. The interval is a range of separations **on the same ring**. The proof uses only $s/4$ and one nearby lag for each frozen scale. A possibly different mesh subsequence for each lag separately need not control their maximum.

The final physical implication will allow a finite-dimensional zero-energy space. The test neither requires nor implies estimates of every charged winding observable.

## 2. Motion of the neutral center bounds the full entropy

Use $\theta=\log P$. Majorize (1) on the dense tail by a continuous envelope $D\le10^{-32}$ of the same little-oh order. For example interpolate decreasing tail suprema of the rescaled ratio with a one-interval delay. Take $\theta_0$ far enough above the reference thresholds, with $J_j=[\theta_0+j-1,\theta_0+j]$. Set
$$
   d_j=(\int_{J_j}D\,d\theta)^{1/2},\qquad
   B_j=1+\sup_{\theta_0-\log4\le\theta\le\theta_0+j}H(\theta),
                                  \qquad A_j=\sqrt{B_j}.
$$
Then
$$
                  \sum_{j\le n}d_j\le C+10^{-9}\log\log(n+3)       \tag{2}
$$
by summing $o(1/(j\log j))$. The constant $C$ need not be small.

For each fixed $n$ use the neutral balancing center with $B=B_n$ throughout the string through $J_n$. Its estimates (2) and (4) in [the proof](WILSON_QUOTIENT_ENTROPY.md) extend from the dense set by continuity at fixed scale. Indeed all curves compared there, apart from the envelope, are expressed by the ordered probabilities or scalar thermal sums. The derivative (3) follows almost everywhere from the bound on the neutral clipped moment. By Cauchy–Schwarz and [the integrated Fisher inequality (2)](WILSON_DIAGONAL_FISHER.md#1-statement), movement on any part of $J_j$ is at most
$$
             4\cdot10^5\sqrt{708}\,A_n A_j d_j
                      \le1.08\cdot10^7 A_n A_j d_j .
$$
The initial center is at most $8(B_0-1)+2\cdot10^5\,10^{-16}B_n$. At the largest full entropy after $\theta_0$ use (4) of that proof. Also allowing a maximum in the initial segment gives
$$
      B_n\le 8B_0+.005 B_n+500000 A_n+
                              1.08\cdot10^7 A_n\sum_{j\le n}A_j d_j .
$$
Divide by $A_n$ and use $B_0/A_n\le A_0$. Thus
$$
               A_n\le 10A_0+600000+
                                1.2\cdot10^7\sum_{j\le n} A_j d_j.
$$
Iterating as in [the one-lag proof](WILSON_EXACT_CUBE_CRITERION.md#2-bounding-the-entropy-along-the-diagonal) with $1.2\cdot10^7d_j<1/2$ gives
$$
       B_n\le (10A_0+600000)^2\exp(4.8\cdot10^7\sum_{j\le n}d_j)
             =O((\log(n+3))^{.048})=o(\log n).                   \tag{3}
$$

## 3. One neutral seed and the full low-energy rank

Choose a tested size $P$ in each late $J_j$. By (1) of [the finite sector proof](WILSON_QUOTIENT_LAG.md) the genuine neutral law at quarter lag has covariance supremum at most $8D(P)$ in lower limit. Its second largest thermal probability $p_1^0$ is at most $32D(P)$ by [the two-eigenfunction comparison](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) applied to $QP_0$. The signs constructed from the neutral eigenfunctions descend to the quotient. If the rank is one, put $p_1^0=0$. With Perron normalization and the earlier-clock pressure bound,
$$
 \begin{aligned}
 z_0(P/2)-1
   &= z_0(P)^{1/2}\sum_{i\ge1}\sqrt{p_i^0}\\
   &\le z_0(P)^{1/2}(p_1^0)^{1/4}\sum_i(p_i^0)^{1/4}
     \le(32D(P))^{1/4}\exp(65B_j)\longrightarrow0 .
 \end{aligned}
$$
Here all three clocks are on the spatial cube of side $P$. We used $\log z_0(P)\le H(P)$ and $\log z_0(P/4)\le64 B_j$. Thus $1-z_0(P)/z_0(P/2)^2\to0$. Fix **one finite** $P=P_{\rm good}$ with this quantity strictly below $2^{-224}$. Rectangular convergence at fixed sides gives the lattice hypothesis for all sufficiently fine meshes of this extraction. No size growing with the large physical reference is used in the seed implication.

At those meshes use [neutral amplification](WILSON_NEUTRAL_DISC.md). On the large reference cube the neutral time transfer has gap at least $.86/s$ in ticks, and its Perron-normalized trace at the large half clock is bounded by two. The corresponding full trace is at most 16 by the twist comparison, even at the moving large boxes. With the mesh frequency $D_N$ in ticks per physical unit, the linearized operator $D_N(1-Q)$ therefore has neutral gap at least $g=.8/P_{\rm good}$ eventually. Indeed $s/D_N\to P_{\rm good}$ in the fixed-size extraction. We use here the common-coefficient and eventual-uniformity hypotheses in the ordered limits.

Apply [the finite symmetry count (1)](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) after the Perron change of density with both groups equal to the electric center group, hence index one. At $a=.19/P_{\rm good}<g/4$ each character has strictly fewer than two states of linearized energy at most $a$ since the neutral count below $g$ is one. Thus at most eight ordinary states have physical energy below $a$, since $-\log\lambda\ge1-\lambda$. The large half-clock estimate and this count give (A198) with $k=8$. Apply [A199–200](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md) to exclude the positive interval $(0,a)$ under the listed field hypotheses.

This yields a conditional physical rate $.19/P_{\rm good}$. The rate has no numerical value until a seed or sufficient covariance bound is proved. The argument controls positive energy above the vacuum sector and does not establish uniqueness of a vacuum.
