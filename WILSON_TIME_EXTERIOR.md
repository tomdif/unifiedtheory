# Predicting a local difference from the two remote time directions

27 December 2026 (New York) · Proof for review under the pressure assumptions · [Two-strip information D26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md) · [Interior pressure](WILSON_INTERIOR_PRESSURE.md) · [Four-cut application](WILSON_SHARP_TIME_RATE.md)

## 1. An estimate without a history

Let $\mathcal T_R$ be the ordinary fine Wilson record of **all** links whose starting times are at circle distance at least $R$ from zero, with no spatial restriction. Take $R$ large after the ordered mesh and volume limits. Use an even integer $\ell>0$, a real $|F|\le1$ supported in a fixed bounded physical region about zero and $B=2^{-p}(1-\tau_\ell)^p F$, $p\ge1$. Assume the one-reference pressure and cell continuation hypotheses of [the sign estimate](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost) on the actual Wilson coefficients. Then
$$
  \boxed{\displaystyle
      \overline{\lim}\ \|\mathbb E[B\mid\mathcal T_R]\|_2^2
                   \le
         \begin{cases}
                  C R^{-p/(p+2)} & 1\le p\le4,\\
                  C/R & p\ge5 .
         \end{cases}}                                             \tag{1}
$$
The constant uses the support bound and $p,\ell$. Bounded tests may vary in the limits. No posterior comparison, blocked generator or upper bound on the zero-energy multiplicity is used. In particular this supplies the weak end condition of [the four-cut implication](WILSON_SHARP_TIME_RATE.md#1-statement) at order one, without the sampling assumptions of [the all-direction exterior calculation](WILSON_EXTERIOR_PREDICTION.md). The reconstruction assumptions for the selected fields are separate.

## 2. One common observer for order $R$ time layers

Let the common exterior record $Z$ consist of all links in the long strip outside $[-2R/3,2R/3]$, including the end cuts. Round endpoints outward or inward by boundedly many ticks as needed. This record contains the exterior outside time radius $R$ of any center at time $|t|\le R/8$, including time links. Take $U$ to be any private record generated on the short strip within $[-R/4,R/4]$. For a sufficiently large fixed physical $v$ the two strips can be extended to have gaps of length $vD_N$ ticks on both sides. By the [two-strip inequality D26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md),
$$
           I(U;Z)\le \left(2+\frac{2v}{P-2v}\right)
                              \log\operatorname{Tr}K^{2vD_N}
                     \le C_v P^3 .                                \tag{2}
$$
Here $K$ is the fine spatial transfer in Perron units. Take $v$ integral and above the reference scale. For the last inequality the logarithm of the Perron-normalized trace is at most that of the bulk-normalized rectangle, by spatial pressure monotonicity after sending the time period to infinity. The latter is at most $C(2v)P^3$ by the same one-reference bound and monotonicity as in [D34](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md). In particular one need not know that the coefficient of the area term tends to zero when the gap between strips grows.

For $p\ge5$ take the grid and signs of [the weighted estimate](WILSON_INTERIOR_PRESSURE.md#1-uniform-weights-in-four-directions) with $d_0$ sufficiently large fixed. Use a spatial half-box and every time layer of the grid centered in $[-R/8,R/8]$. Then $M\ge c_{d_0}R P^3$ for $R$ large, $P$ sufficiently large at fixed truncation $K_{\rm tr}$ and then $N$ sufficiently large. All supports fit the short strip. By translation invariance and projection contraction,
$$
          \|\mathbb E[B\mid\mathcal T_R]\|_2^2
                      \le M^{-1}\sum_i\|\mathbb E[B_i\mid Z]\|_2^2 .
$$
Apply (3) of the weighted estimate, followed by (2). The ordered upper limit is at most $C(R^{-1}+K_{\rm tr}^{-2\beta})$. Send the truncation to infinity.

For any $p\ge1$ one can instead take $d$ comparable to $R^{1/(2p+4)}$, and use $m=2\lceil P/(2d)\rceil$, $L=2\lfloor s/(2m)\rfloor$. Choose the center at the required fractional offset of each occupied cell as in [the order $p$ proof](WILSON_INTERIOR_SIGNS.md#2-product-bound-on-a-fixed-finite-lattice-of-centers). Use a spatial half-box of cells and the time rows centered within $[-R/8,R/8]$. Here $M\ge c R P^3/d^4$. Although $M$ grows with $P$, all centers are at the specified cell offsets and at fixed $P$ all lists and signs are finite in the mesh limit. Each single-cell seminorm has mesh upper bound $C d^{-p}$ for large $P$ independently of the other occupied cells. The trimming applies to every subset since there are blank seams in each direction, and its factor tends to one at each fixed $P$. Thus the same product, Parseval and entropy argument as in that proof gives
$$
            \overline{\lim}\ \|\mathbb E[B\mid\mathcal T_R]\|_2^2
                         \le C(d^{-2p}+d^4/R).
$$
This proves the first line of (1).

## 3. Effect on the bridge argument

For a construction using (1) alone, the two pins of the long interval in [the four-cut proof](WILSON_SHARP_TIME_RATE.md) are a subrecord of the exterior of either reading once the interval is long enough, for any fixed $R$ and fixed separation of those readings. The square of the predicted norm is bounded by (1). No quantitative uniformity in the length of the interval is necessary. Taking $R\to\infty$ removes the end term there.

Alternatively one can use $p=5$ throughout that argument. The reflected measure acquires the factor $2^{-10}(1-x)^{10}$, strictly positive on every compact positive energy band. The same rate follows, and the error from the two predicted norms is then $O(1/R)$. This still needs both open four-cut estimates. Equation (1) by itself gives only a power bound, compatible with zero mass.

