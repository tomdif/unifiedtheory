# Uniform thermal moments at the actual physical period

27 December 2026 (New York) · Argument for review · [Four-cut inequality](WILSON_QUARTER_ENTROPY.md) · [Sampling at separated sets](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md) · [Conditional logarithms](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md)

## 1. The tail inequality is finite and independent of the history

Use the $r=4$ notation of [the entropy proof](WILSON_QUARTER_ENTROPY.md#2-interpolation-on-one-edge-of-the-circle). Write $\mu$ for the joint circle law of the four cuts, $\mu_{ij}$ for its pair marginals and
$$
 L=\log\frac{d\mu}{d(\mu_{12}\otimes\mu_{34})},\quad
 R(x,y)=a(x,y)/c(x,y),\quad \Lambda_{ij}=\log R(X_i,X_j).
$$
Let $J$ be an index chosen from the **thermal** probabilities $p_i$, and $V=-\log p_J$. The index law does not have to be coupled to the cuts. For $x\ge0$,
$$
 \boxed{\displaystyle
 \Pr(V>x)\le \tfrac43\left(2\Pr_\mu(L>x/16)
                                   +3e^{-x/24}+e^{-x/8}\right).}  \tag{1}
$$
In particular for any real $k\ge1$,
$$
                 \|V\|_k\le C(\|L_+\|_{L^k(\mu)}+k).               \tag{2}
$$
Moments of **one** measured information density control all the weighted thermal log moments at the period of measurement.

To prove (1), truncate the kernel to $b=a\,\mathbf1_{R\le e^{x/4}}$ and denote its operator by $B$. Its Schatten 4-norm is at most one by the nonnegative cycle integral. Its Hilbert–Schmidt norm is at most $e^{x/8}$ since $a^2=R m$. Split the spectral power $A^3$ at $p_i=e^{-x}$. Write $u=\Pr(V>x)$. On the head its Schatten $4/3$-norm is $(1-u)^{3/4}$. On the tail the squared Hilbert–Schmidt norm is
$\sum_{p_i<e^{-x}} p_i^{3/2}\le u e^{-x/2}$. Hence
$$
  1-\Pr_\mu(\Lambda_{12}>x/4)
       =\operatorname{Tr}(B A^3)
       \le (1-u)^{3/4}+e^{-x/8}\sqrt u
       \le 1-3u/4+e^{-x/8}.
$$
For the second step let $L'$ be the same information density after shifting all four indices forward by one. It has the same law as $L$. Direct cancellation gives
$$
        L+L'=\sum_{i=1}^4\Lambda_{i,i+1},\quad
        \mathbb E_\mu e^{-\Lambda_{12}}=\int c^2
                        =\operatorname{Tr} A^6\le1 .
$$
If $\Lambda_{12}>y$ then one of the other three is below $-y/6$ or one of $L,L'$ exceeds $y/4$. The union bound at $y=x/4$ proves (1). Integration against $kx^{k-1}$ proves (2).

## 2. A quantitative conclusion using only the separated-channel estimate

First fix the physical $P$ as in [the cut partition argument](WILSON_CUT_PARTITIONS.md), its true sampled sequence with $4\mid P D_N$, and the polynomial bounds on the local coefficients in the calendar. There are constants $c,C>0$ and $h<\infty$, allowed to depend on the fixed data, for which
$$
 \sup_N\Pr(V_N>x)\le
       C\exp[-c x^{1/4}/(1+\log(2+x))^h].                         \tag{3}
$$
For the four-cut density $W_N$ relative to independent copies of the true one-cut law, stop the V14 comparison at $l<N$. Before taking any nets or rounding, the approximating law from separate channels has density at most
$$
        \exp(C D_l^4(1+\log D_l)^C)
$$
by the last normalized noise comparison in [§2](WILSON_CUT_PARTITIONS.md#2-a-separate-channel-for-each-cut), or by the link density ratio bound. Indeed at most $C(P D_l)^4$ links are read, the effective parameter one level higher is at most $C_B(1+\log D_l)$, and conditional to unconditional likelihood ratios multiply under the product-noise comparison. Total variation error is at most $C e^{-c D_l/(1+\log D_l)^{80}}$ by summing the step bounds and absorbing a polynomial. At $l=N$ the original law has the same upper bound with zero error by the bounded Wilson price and comparison to the cut marginals. Only the stated log bound on this density is needed.

Choose the largest $l\le N$ with the displayed log cap at most $x/2$. This exists for $x$ above a fixed constant. At the event $W_N>e^x$ the independent probability is at most $e^{-x}$ and the approximating probability is at most $e^{-x/2}$. If $l<N$, the cap at $l+1$ exceeds $x/2$ while $D_{l+1}/D_l\le C(1+\log D_l)^C$ by the calendar. Hence $D_l\ge c x^{1/4}/(1+\log(2+x))^C$. This proves (3) first for $\log W_N$ under the true law. Since each pair density $m$ has $\Pr_\mu(\log m<-y)\le e^{-y}$, use $L=\log W_N-\log m_{12}-\log m_{34}$ and (1) to finish.

This first proof requires no logarithmic regularity for conditional laws in transformed coordinates. The conclusion holds for $\log W_N$ in the same way for any fixed finite list of physically separated cuts, with constants depending on the separation and number of cuts.

## 3. A bound in units of spatial volume

Under [V25–27 and the conditional sampling inputs used there](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md#3-entropy-comparison-at-a-step) one can take
$$
 \boxed{\displaystyle
 \Pr(V_N>P^3 x)\le C_B\exp[-c_B x^{1/4}/(1+\log(2+x))^h]}
                                                                    \tag{4}
$$
uniformly over the admissible $P$ and $N$. In particular $\|V_N\|_k\le C_{B,k}P^3$ for every fixed $k\ge1$. Here the calendar and fixed-stage data are included in $B$. This is a statement about the sampled cubes with their own actual parameters.

**A relative entropy comparison.** At one step keep the notation $A_0,B_0,X,Y$ of V26, using $Y$ temporarily for a group of coordinates. Let $\rho$ be the true joint law of $A_0,B_0$ and $\widehat\rho$ any approximation with the same marginals. Lift $\widehat\rho$ by conditionally independent channels
$$
                    \mathcal L(X\mid A_0),\quad \mathcal L(Y\mid B_0)
$$
from the **true** joint law. Restore frames and output the two fine restrictions by the separate channels of V26. The resulting approximation has the true fine marginals. By the chain rule followed by data processing, its divergence from the true law, taken with the **true law first**, is bounded by
$$
 D_{\rm KL}(\rho\|\widehat\rho)
             +I(A_0;Y\mid B_0)+I(X;B_0,Y\mid A_0).                \tag{5}
$$
Indeed this is the exact relative entropy on the four groups before output. The last two terms are bounded in the proof of V26. A domination by $e^H$ times the product of the true marginals is preserved from the input approximation to the output approximation, since the same separate channels carry product law to product law. There is no need for the actual sequence of restrictions to be a Markov chain.

Apply (5) from $l$ to $N$ with the two groups of consecutive pairs. Take neighborhoods of fixed total physical thickness, small compared with $P/4$. Specifically use radii of order $c_0 D_l\sqrt{u}$ at step $i>l$ where $u=D_{i-1}/D_l$, and $c_0$ a small fixed number. The total enlargement in physical units is bounded by $C c_0+O(1/D_l)$. Use $l\ge l_0(B)$ large enough for the V25 conditions. The coarser site counts at each step are bounded by $C_B P^3(D_l u)^4$ because there are just four strips of bounded thickness. The fixed halo factors are absorbed in the polynomial factors of V26. As in the V14 sum, the rate in the exponent is at least $c_B D_l u^{1/4}/(1+\log D_l)^{80}$. Only powers of $D_l u$ and the parameter have to be absorbed here. Starting with the actual law at $l$ produces an approximation $\widehat\mu$ at the final level with
$$
 \begin{aligned}
  D_{\rm KL}(\mu\|\widehat\mu)&\le C_B P^3
                       e^{-c_B D_l/(1+\log D_l)^{80}},\\
  \widehat\mu&\le e^{P^3 H_l}(\mu_{12}\otimes\mu_{34}),\qquad
                    H_l=C_B D_l^4(1+\log D_l)^C .
 \end{aligned}                                                     \tag{6}
$$
The second line follows from the single-link ratio bounds on the strips at $l$, followed by the channel observation after (5). For $l=N$ take the true law directly with zero entropy error, also at the finitely many depths below $l_0$. For example conditioning on all other links at a Wilson link gives a log density oscillation bounded by a constant times the bare parameter. At a coarser level the positive output noises give the same type of bound with the next step parameter. Mixture and successive conditioning give the required two-sided bounds against normalized Haar.

**Removing the volume factor from the error.** Let $x$ be sufficiently large and choose the last $l\le N$ with $H_l\le x/2$. Test (6) against $f=(L-3P^3 x/4)_+$. Then
$$
 \mathbb E_{\widehat\mu} e^f
       \le 1+e^{-P^3 x/4}\int e^L\,d(\mu_{12}\otimes\mu_{34})
       =1+e^{-P^3 x/4}.
$$
Jensen applied to the change of density gives
$$
 \frac{P^3 x}{4}\Pr_\mu(L>P^3 x)\le\mathbb E_\mu f
          \le D_{\rm KL}(\mu\|\widehat\mu)+e^{-P^3 x/4}.             \tag{7}
$$
In the nonzero error term the $P^3$ cancels. Use the overshoot bound of §2 and then (1). Enlarging constants for bounded $x$ proves (4). Total variation with an extensive prefactor instead of (6) would lose this cancellation.

## 4. What converges

At each fixed admissible $P$, under the assumptions of §2 or §3, choose any subsequence with ordered energies converging in $[0,\infty]$. The spectral tails beyond index $M$ are supported at $V_N\ge\log(M+1)$ for indices numbered from zero. Equations (1)–(3) give uniform integrability of every fixed power of $V_N$. Hence the thermal probabilities converge in $\ell^1$, the traces converge at $P$, and all of
$$
        \sum_i p_{i,N}(-\log p_{i,N})^k,\qquad
        \sum_i p_{i,N} E_{i,N}^{\,k}
$$
converge to the corresponding sums of the limiting finite-energy levels for $k>0$. Use $0\log^k(1/0)=0$ by continuity and $P E_{i,N}= -\log p_{i,N}-Y_N$ on the support. Thus for every fixed integer $k\ge0$ the Perron-normalized heat traces converge with their first $k$ time derivatives uniformly on each $[P,T]$, with the derivative at $P$ taken from the right in the limit. Truncate the series and bound every derivative tail by its absolute sum at $P$. Terms whose energy tends to infinity vanish even after time differentiation. The same applies to logarithms since the traces are at least one.

With the [joint record convergence](WILSON_SHORT_TIME_KERNELS.md), relative entropies of the fixed separated lists against independent cuts also converge. Indeed (3) for the joint likelihood controls the positive entropy tails, the negative part of $w\log w$ is bounded, and the densities converge in measure on the product coupling. Subtraction gives convergence of the pair-to-pair information in (1) of [the four-cut estimate](WILSON_QUARTER_ENTROPY.md). Without these bounds the [diagonal plus rank-one example](WILSON_CUT_SPACE_CHECKS.md#2-which-compactness-is-supplied-by-a-circle) has divergent entropy.

A stretched exponential in **log probability** need not integrate any positive exponential in that variable. These estimates by themselves imply neither a trace bound at $P-\epsilon$ nor suppression of low energies at growing $P$.
