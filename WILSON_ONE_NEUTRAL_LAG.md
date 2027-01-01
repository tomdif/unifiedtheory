# One quarter lag suffices even without center-sensitive measurements

27 December 2026 (New York) · Conditional proof for review · [Two-lag argument](WILSON_QUOTIENT_GAP.md) · [Neutral sublist](WILSON_QUOTIENT_ENTROPY.md) · [Spatial loop formulation](WILSON_SPATIAL_LOOP_READINGS.md)

## 1. A weaker input

Use the same common-coefficient, rectangular, neutral transfer and field assumptions as [the center-blind criterion](WILSON_QUOTIENT_GAP.md#1-statement). Define $D_{s/4}$ exactly as there on the **ordinary** periodic cube of $s^4$ ticks, using all symmetric tests bounded by one on the two complete cuts at $0,s/4$ that respect independent spatial gauge transformations and independent electric center flips. The paired test is at $s/2,3s/4$. Let $D_{s/4}^0$ be the corresponding unrestricted covariance supremum on the genuine quotient law, with transfer $QP_0$. Both use integer clocks and $16\mid s$.

For a selected positive gap it suffices to have just **one** of
$$
 \boxed{\quad
 \liminf_{\rm mesh}D_{s/4}
       =o(((\log P)\log\log P)^{-2}),\qquad
 \liminf_{\rm mesh}D_{s/4}^0
       =o(((\log P)\log\log P)^{-2}) .\quad}                       \tag{1}
$$
Here $P$ is physical side, the estimate is uniform on a dense set of sufficiently late sizes, and either supremum precedes the mesh limit. The first implies the second by [the projection inequality (1)](WILSON_QUOTIENT_LAG.md#1-the-precise-invariance). The second uses the positive neutral law, which is the ordinary law with an average of the eight temporal closing twists **before** normalization and passage to quotient cuts. It is generally different from the marginal of the ordinary law on quotient cuts. There is no assumption that the two resulting probability measures have a bounded likelihood ratio in both directions.

This argument permits a larger fraction of the entropy budget in comparing the charged tails than the [two-lag estimate](WILSON_QUOTIENT_ENTROPY.md#3-why-a-large-charged-entropy-cannot-escape). Neither input in (1) has been proved for the four-dimensional Wilson extraction.

## 2. A small exponential tilt

In the notation of [the neutral-center argument](WILSON_QUOTIENT_ENTROPY.md), fix $B\ge1+\sup H$ on a string including a preceding $\log4$. Set $L=1024\sqrt{65B}$ and $W_i=X_i+\log z_0(P)$ on all states, using the Perron-normalized neutral trace on the spatial $P$ cube. Balance
$$
             \mathbb E_{p^0}\tanh((m-W_i)/L)=0
$$
on the neutral list. If the neutral covariance lower limit is at most $8D$ with $D\le10^{-32}$, the estimates (2)–(3) of that proof are still available. Indeed they use the shorter lag only **inside the genuine neutral law**, by ordinary bridge interpolation. No shorter-lag measurement in the original law enters them. In particular
$$
    S^2=\mathbb E_{p^0}\tanh^2((m-W_i)/L)\le168D,\qquad
                       p^0(W>m+L)\le672D .
$$

We claim that at each such point
$$
              H\le m+8300\sqrt B+.56 B.                            \tag{2}
$$
For $B<200$ this is immediate since $m\ge0$. Otherwise take $a=5/B$. For every $0<a<1$ with $(1-a)P$ above the reference, the positive-twist bound at that clock gives
$$
 \begin{aligned}
    \mathbb E_p e^{aW}
        &= z_0(P)^a z_P((1-a)P)/z_P(P)\\
        &\le 8 z_0(P)^a z_0((1-a)P)/z_0(P)
          =8\mathbb E_{p^0} e^{aW}.                               \tag{3}
 \end{aligned}
$$
Here the thermal clocks can be nonintegral in the rectangular limits. The factor eight holds there by comparison at nearby integer clocks.

The earlier pressure estimate with ratio $4/3$ gives
$$
            \mathbb E_{p^0}e^{W/4}
                       \le z_P(3P/4)\le \exp((64/27)B).
$$
It is important to use this intermediate clock in the tail bound. Split at $m+L$ and at $12B$. On the part above $m+L$ but below $12B$ use the small probability from the balanced test. Above $12B$ use the last exponential moment. Allowing overlap in upper bounds,
$$
 \mathbb E_{p^0}e^{aW}
    \le e^{a(m+L)}+672 D e^{60}
                      +\exp\{60-(3-64/27)B\}
    \le 2 e^{a(m+L)} .
$$
The last inequality follows from $B\ge200$, $D\le10^{-32}$, and $m\ge0$. By (3) and Jensen,
$$
       H=\mathbb E_p W+\log(z_P(P)/z_0(P))
           \le m+L+\frac{\log16}{5}B+\log8.
$$
This proves (2). The tilt controls the mean of the entire thermal list using one observation of the neutral list, even when some charged entries have extremely small individual probability.

## 3. Closing the entropy bound

As in [§2 of the two-lag proof](WILSON_QUOTIENT_GAP.md#2-motion-of-the-neutral-center-bounds-the-full-entropy), take $8D$ to be a continuous envelope for the neutral test with $D\le10^{-32}$, and set $B_n=1+\sup H$ from $\theta_0-\log4$ through $\theta_0+n$, $A_n=\sqrt{B_n}$, $d_j=(\int_{J_j}D\,d\log P)^{1/2}$ on the successive unit log intervals. Use $B=B_n$ for the test scale throughout the string. The neutral center starts at most at $8(B_0-1)+2\cdot10^{-11}B_n$ and moves by at most $1.08\cdot10^7 A_n\sum_{j\le n}A_jd_j$. The pointwise statements about its clipped moment and (2) pass to the whole string by continuity. Therefore
$$
 \begin{aligned}
       B_n&\le8B_0+.57B_n+8300 A_n+
                              1.08\cdot10^7 A_n\sum_{j\le n}A_jd_j,\\
       A_n&\le20A_0+20000+3\cdot10^7\sum_{j\le n} A_jd_j .
 \end{aligned}
$$
Using (1), $\sum_{j\le n} d_j\le C+10^{-9}\log\log(n+3)$ and $3\cdot10^7d_j<1/2$. Iteration gives
$$
                  B_n=O((\log(n+3))^{.12})=o(\log n).
$$
The [neutral seed and full low-energy rank proof](WILSON_QUOTIENT_GAP.md#3-one-neutral-seed-and-the-full-low-energy-rank) uses only $D^0_{s/4}$ at this point. It applies unchanged, since the second neutral probability is bounded by $32D$ on the tested sizes. Thus one finite successful size yields a positive selected gap with the stated extraction hypotheses.

This proof also applies with an almost-everywhere envelope and the displayed summation bound if there are arbitrarily late intervals containing success points with $D\le2/j^2$. The neutral clipped bound and (2) at a fixed scale extend to every point with their uniform numerical tolerances by continuity. The derivative bound with the actual $D$ is only needed almost everywhere.
