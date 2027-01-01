# A sharp tradeoff for temporally filtered Wilson signs

31 December 2026 · Proof for review · [Temporal interpolation](WILSON_ALIGNMENT_FILTER.md) · [Time record entropy](WILSON_ALIGNMENT_TIME.md) · [Wilson cylinders](WILSON_SHIFT_RECTANGLES.md#convolution-in-area)

## 1. What changes if the retained response may shrink

Use the original four-dimensional periodic Wilson law, the fixed-width bounded reading $F$ and the $M=2n$ paired slots of [the time proof §4](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap). The first slot of each pair is reflected and faces the second across a gap $t$. All gaps are at least $t$, including across the seam. Take integer physical $t$ sufficiently large compared with the fixed width $w$. Use physical clocks, the same coefficient throughout, and independent private sign coins. Denote the two lists by $U,V$.

For every integer $1\le r\le t/128$ there is a real filter of total absolute weight one, sum zero and delays in $[0,t/32]$ such that, uniformly over all such finite cubes and slot counts,
$$
 \frac{I(U,V)}M\le C e^{-c\sqrt{rt}},\qquad
 \inf_{s\ge u}h(s)\ge e^{-C_u r}\quad (u>0).                       \tag{1}
$$
Here $h(s)$ is the transfer multiplier $\sum_j\gamma_j e^{-d_j s}$ on a signed energy difference $s$. Under the positive-band detector hypothesis (8) of the time proof on $[u,a)$, of weight $b>0$, the same rule gives
$$
             \frac{I(U,V)}M\ge (b^2/8)e^{-2at-4C_u r}.              \tag{2}
$$
One can take $C_u=C(1+1/u)$. Different choices of $r$ give the following rates.

* With $r=\lfloor t^{2\beta-1}\rfloor$ for $1/2<\beta<1$, the information upper bound has order $\exp(-ct^\beta)$, with response loss only $\exp(-C_u t^{2\beta-1})$. Even $I/(M\inf_{s\ge u}|h(s)|^4)$ has an upper bound of order $\exp(-c't^\beta)$ for each fixed $u$.
* With $r=\lfloor t/\log^2 t\rfloor$ the corresponding upper exponent is $ct/\log t$ and the response costs $C_u t/\log^2 t$. More generally replace $\log t$ by any diverging $L(t)=o(\sqrt t)$.
* A small fixed multiple of $t$ for $r$ gives a genuine exponential upper estimate, but with a rate loss on the lower side depending on $u$. The resulting estimate does not exclude arbitrarily small positive energies. For $r=o(t)$ the lower loss is $o(t)$ at every fixed band and the upper exponent is also $o(t)$.

Section 3 shows the scale $\sqrt{rt}$ is optimal up to constants even within a **single sequence of genuine two-dimensional $SU(2)$ Wilson transfers** and a single bounded sequence of gauge-invariant detectors, independent of the filter, period and lag. The obstruction permits adapting the coefficients to the transfer. The control has a closing physical gap and is outside the four-dimensional construction.

## 2. Filter and finite estimate

Set $l=\lfloor\sqrt{rt/128}\rfloor\ge r$, and take nodes
$$
    d_0=1,\qquad d_j=
       \begin{cases}
         4j & 1\le j\le r,\\
         4\lfloor j^2/r\rfloor & r<j\le l .
       \end{cases}
$$
They are distinct integers and $d_l\le t/32$. Define
$$
 a_j=\prod_{i\ne j}\frac{d_i}{d_i-d_j},\qquad
 N=1+\sum_{j=0}^l|a_j|,\qquad
 G=N^{-1}\left(F-\sum_{j=0}^l a_j\tau_{d_j}F\right).
$$
The Lagrange rule evaluates constants exactly. Thus $G$ has zero mean and modulus at most one.

**Coefficient cost.** We claim $N\le e^{Cr}$ independently of $l$. Write $b_j=d_j/4$ for $j\ge1$. The extra node gives $|a_0|\le\exp(\sum_{j\ge1}1/(4b_j-1))\le e^{Cr}$ and a factor $1/(4b_j-1)$ for each $|a_j|$, $j\ge1$. These latter factors have sum $O(1+\log r)$.

For a node $j\le r$, the product over the other first $r$ nodes gives $\binom rj$. The remaining product is bounded by
$$
 \prod_{i=r+1}^l\frac{i^2}{i^2-r^2}
       \prod_{i=r+1}^l\left(1-\frac r{i^2-r^2}\right)^{-1}
 \le \binom{2r}r\exp\left(2r\sum_{m\ge1}m^{-2}\right).
$$
For the first factor, take factorials and use $(l!)^2\le(l-r)!(l+r)!$. For the second, each subtracted fraction is below $1/2$.

For $j>r$ compare the positive-index product with the ideal nodes $i^2/r$ for **all** $1\le i\le l$. Its ideal modulus is $2(l!)^2/[(l-j)!(l+j)!]\le2$. The early numerators increase by the factor $r^r/r!\le e^r$. For $i\le r$ the ratio of old to new denominator is at most four, since
$$
 \lfloor j^2/r\rfloor-i\ge (j^2/r-i)/2,\qquad
 i-i^2/r\le r-i\le j^2/r-i .
$$
For $i>r$, $i\ne j$, the numerator can only decrease and rounding changes the absolute denominator by less than one. The product of denominator losses is at most $\exp(2r\sum_{i\ne j}|i^2-j^2|^{-1})\le e^{Cr}$ by summability of $|i-j|^{-2}$. This proves the claim.

**Response.** The partial fractions in [the filter calculation §3](WILSON_ALIGNMENT_FILTER.md#3-the-energy-response) give $Nh(s)=\Pr(\sum_{j=0}^l X_j\le s)$ for positive $s$, with independent exponentials of rates $d_j$. Put $m_0=\lceil 4r(1+1/u)\rceil$. The sum past $m_0$ has expectation at most $r/(2m_0)\le u/8$. For $0\le j\le\min(l,m_0)$ all rates satisfy $d_j\ge j+1$. For a direct lower bound require $X_j\le u/[2(m_0+1)]$ separately on this prefix. Its probability is at least
$$
      \prod_{j=1}^{m_0+1}
       (1-e^{-ju/[2(m_0+1)]})\ \ge\
       \left[e^{-1}(1-e^{-u/2})\right]^{m_0+1}.
$$
The elementary bound just displayed loses a logarithm at small $u$. To remove it, instead use $d_j\ge c(j+1)^2/r$ for all $j$, with an absolute $c>0$. Now $u(m_0+1)/r\ge4$, so the same prefix probability is at least
$$
      \prod_{j=1}^{m_0+1}
       (1-e^{-2c(j/(m_0+1))^2})
       \ \ge\ \big[(1-e^{-2c})e^{-2}\big]^{m_0+1}
$$
by concavity and the factorial lower bound. Independence and Markov's inequality on the tail prove the second assertion of (1).

**Time entropy.** In the mixed-moment argument of [the time proof §§2–3](WILSON_ALIGNMENT_TIME.md#2-all-mixed-moments-with-the-number-of-slots-allowed-to-grow) the polydiscs use physical radii $tR_i/8$ for nearest slot-index distance $R_i$. They lie in the positive-real-gap domain, also at the translated real nodes. Use the interpolation remainder on each mark as in [the filter proof §2](WILSON_ALIGNMENT_FILTER.md#2-interpolation-with-bounded-coefficients). Its cost is at most $A R_i^{-(l+1)}$, where
$$
 A=N^{-1}(8/t)^{l+1}\prod_{j=0}^l d_j
     \le (8/t)(8d_l/t)^l\le (8/t)4^{-l}.
$$
This gives the upper bound $C A^4$ per slot and the product-marginal inequality $I/M\ge c(t)^2/8$. In the paired trace the added free length multiplies the $(i,j)$ entry by $e^{-d_l E_j}h(E_i-E_j)$. The first factor squared cancels the shortening of the exterior gap. Consequently
$$
 c(t)=\sum_{ij}p_j e^{2wE_j}|B_{ij}|^2
             e^{-t(E_i-E_j)}h(E_i-E_j)^2.
$$
Here $B$ is the original insertion, $p_j=e^{-PE_j}/Z$ and $Z$ the ordinary trace in Perron units. Negative differences contribute nonnegatively even though the probability representation of $h$ was used only for positive differences. This proves (1)–(2).


## 3. Matching obstruction with fixed Wilson dynamics

For any fixed $a>0$ and $B_0>0$, consider all zero-sum real temporal filters with total absolute weight at most one, delays in $[0,t/32]$ on the time grid and
$$
                         |h(a)|\ge e^{-B_0 r}.
$$
For one Wilson family described below, for every sufficiently large $t$, $1\le r\le t/128$, every permitted paired time layout with period $P$ and sufficiently fine mesh at fixed $P,t$, these filters satisfy
$$
                    I(U,V)/M\ge c_1 e^{-C_1\sqrt{rt}} .             \tag{3}
$$
Constants can depend on $a,B_0$. In particular, retaining $e^{-o(t)}$ response at just one fixed energy precludes a uniform $e^{-ct}$ information estimate over this class of Wilson systems. The filter itself may depend on the cutoff. We give the construction because the two-state comparison in [the original obstruction](WILSON_ALIGNMENT_FILTER.md#4-a-limit-of-bounded-temporal-filters) changes the transfer to match a maximizing energy.

### One fixed detector with many available transitions

Take a two-dimensional periodic Wilson cylinder of physical spatial circumference one, $S=D$ spatial links, and coefficient $\beta=D^3$. Let $\theta$ be the class angle of its spatial holonomy. For all sufficiently large $D$ use the bounded reading at the left edge of a slot of width one
$$
 F_D(\theta)=\sum_{m=1}^{\infty}\sum_{\substack{1\le j<2^m\\j\ {\rm odd}}}
       2^{-2m}\cos(L_{m,j}\theta),\qquad
 L_{m,j}=\lfloor\sqrt{2D\,j\,2^{-m}}\rfloor .
$$
The series has absolute weight at most one. In particular the detector is chosen before the filter. It is a sequence of gauge-invariant observables of uniformly bounded spatial extent. It has increasingly fine dependence on the holonomy.

Write $\psi_b(\theta)=\sin((b+1)\theta)/\sin\theta$ for the orthonormal characters on the gauge-projected space. By [convolution in area](WILSON_SHIFT_RECTANGLES.md#convolution-in-area),
$$
  E_b=-D^2\log r_b,\qquad r_b=I_{b+1}(D^3)/I_1(D^3).
$$
For every fixed $C$ we have uniformly for $0\le b\le C\sqrt D$
$$
                   E_b=b(b+2)/(2D)+o(1).                            \tag{4}
$$
Indeed under the normalized one-link law with density proportional to $e^{D^3\cos\theta}$ relative to Haar, $\mathbb E\theta^2=(3+o(1))/D^3$ and $\mathbb E\theta^4=O(D^{-6})$ by the variable $D^3(1-\cos\theta)$ in [the one-circle argument](WILSON_SHIFT_LOOPS.md#2-spectrum-and-the-spacing-limit). Expanding the normalized sum of phases of the character gives $r_b=1-b(b+2)\mathbb E\theta^2/6+O((b+1)^4\mathbb E\theta^4)$, proving (4).

The positive coefficients $r_b$ are log concave in $b$. For instance the Fourier integral of $e^{\beta\cos\theta}$ gives
$$
 I_j(\beta)^2-I_{j-1}(\beta)I_{j+1}(\beta)
   =\frac2\pi\int_0^{\pi/2} I_{2j}(2\beta\cos s)(1-\cos(2s))\,ds>0.
$$
Use the sum and difference half-angles in the product of the two integrals, or average over two independent uniform angles $u,s$ in $(u+s,u-s)$, which is Haar on the two-torus. The positivity at positive argument follows by the power series of $I_{2j}$. Thus $E_b$ is increasing and convex as a sequence from zero. Using $b_*=\lfloor\sqrt D\rfloor$ in (4), $E_b\ge c b/b_*$ past $b_*$. Consequently $Z(1)=\sum_b e^{-E_b}\le C'\sqrt D$. For $0<\delta\le1$ the probability of $b\le\delta\sqrt D$ under $p_b=e^{-P E_b}/Z(P)$ is at least $c\delta$. Indeed at $P=1$ use (4) on that initial segment, then increase $P$ by monotone likelihood ratio.

The following finite observation is useful. Take any dyadic energy $x=j\,2^{-m}\in(0,1)$ in lowest terms, and put $L=L_{m,j}$. For $\delta_m=2^{-2m-12}$ and $0\le b\le\delta_m\sqrt D$, at sufficiently large $D$ depending on $m$,
$$
    |\langle\psi_{b+L},F_D\psi_b\rangle|\ge 2^{-2m}/4,\qquad
    |E_{b+L}-E_b-x|\le 3\delta_m .                                  \tag{5}
$$
For the second estimate apply (4), including the cross term $bL/D\le\sqrt2\,\delta_m$. For the first, multiplication by $\cos(L'\theta)$ contributes $+1/2$ to the entry if $L'=L$ and $-1/2$ if $L'=L+2b+2$. This is the sine addition formula for $L>0$. Frequencies from distinct dyadics of level at most $2m+4$ differ by at least $\sqrt{D/2}\,2^{-2m-4}-1$ since the derivative of $\sqrt{2D x}$ is at least $\sqrt{D/2}$ on $(0,1]$. This exceeds $2b+2$ on the chosen interval for large $D$. The total weight of levels above $2m+4$ is at most $2^{-2m-5}$. This rules out a cancellation from the other side of the sine identity. In particular this family supplies fixed positive band weight inside any fixed open subinterval of $(0,1)$ by choosing one fine enough dyadic strictly inside and applying the source-probability estimate. It has vanishing lowest physical gap, by (4).

### A rate visible to any of the filters

Put $T=\sqrt{rt}$, $R=c_a\sqrt{r/t}$, with $c_a=\min(1,a/2)$. The half-plane inequality (8) in [the temporal filter proof](WILSON_ALIGNMENT_FILTER.md#finding-a-slow-rate-at-which-the-filter-responds) gives
$$
      \max_{R/2\le s\le R}|h(s)|\ge
          \exp(-\pi a B_0 r/R)=e^{-C_2 T}.
$$
On the nonnegative real axis the derivative has modulus at most $t/32$ by the delay and weight bounds. Choose $m_*= \lceil C_3 T\rceil$ with $C_3$ large depending only on $a,B_0$. An odd dyadic $x=j\,2^{-m_*}$ within $2^{-m_*}$ of a maximizing point exists, and $3\delta_{m_*}+2^{-m_*}$ is less than both $R/4$ and $e^{-C_2T}/t$ for large $t$. This choice is uniform in the coefficients. Use (5) at this level. At each of these transitions the filter has modulus at least $e^{-C_2T}/2$ and the positive difference is at most $2R$. For the mark at the left edge $B=F_D Q_1$, so the factor $e^{2wE_b}$ cancels the one-unit blank. Keeping just these terms in the paired correlation gives
$$
         c(t)\ge c\,\delta_{m_*}\,2^{-4m_*}
                           e^{-2Rt-2C_2T}\ge c'e^{-C_4 T}.          \tag{6}
$$
The argument works on the finite regulators. The mesh must resolve the level $2m_*+4$ before taking the period limit. No estimate uniform under arbitrary simultaneous growth of $t$ and $D$ is implied.

To pass from (6) to the information rate for any number of pairs, the product-marginal comparison needs only a first derivative. For a zero-sum filter write $\sum\gamma_i f(s_i)=\sum\gamma_i(f(s_i)-f(0))$. The mixed-polydisc estimate of [the time proof §2](WILSON_ALIGNMENT_TIME.md#2-all-mixed-moments-with-the-number-of-slots-allowed-to-grow) then gives the factor $A/R_i$ per mark with $A=(8/t)\sum_i |\gamma_i|s_i\le1/4$. Within either single list the nearest distances double, so the quantity $y_0$ of §4 there is at most $4e(1/4)^2/4=e/16<1/2$. Thus $I/M\ge c(t)^2/8$. The argument also covers a single pair by the fairness of the signs. This proves (3).

## 4. Scope

The new estimate (1) improves the information exponent while charging a strictly smaller exponent for the fixed-band response when $r=o(t)$ grows. The Wilson obstruction (3) shows why taking that parameter proportional to $t$ cannot by itself give a uniform exponential rate with subexponential sensitivity. It uses a two-dimensional family at a specified alternative coupling scale and bounded cutoff-dependent winding readings. The actual four-dimensional detector and its renormalization trajectory may have additional properties. No positive lower bound on the four-dimensional mass is established here.

