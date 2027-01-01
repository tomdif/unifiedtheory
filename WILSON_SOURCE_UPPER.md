# Testing the remaining even signal by a real source

[Quadratic bound](WILSON_BAND_UPPER.md) · [Scaling limit](WILSON_BAND_RIGIDITY.md) · [Odd readings](WILSON_ODD_UPPER.md) · [Chessboard comparison](WILSON_LOCAL_PRESSURE.md) · [Finite checks](scripts/wilson_source_upper.py) · [Record](data/wilson_source_upper.json)

The [higher-moment argument](WILSON_SOURCE_RIGIDITY.md) strengthens the necessary lower bound below to a divergent ratio relative to $|h|^{4/3}$ on the stated growing cubes.

The part of a bounded reading that is even under all four coordinate reflections is the only part that can retain a quadratic low-energy signal. For that part one can test the coefficient with two real Wilson integrals. The criterion concerns a weak real source coupled to that particular observable. The required regularity in the source is an additional hypothesis.

## 1. An upper bound using a block variance

Take the ordered limits of [the band estimate](WILSON_BAND_UPPER.md), a centered bounded reading $F$ in a four-cube of physical side $a$, even in every coordinate, and grid spacing $b=2a$. Fix one common simultaneous extraction. For integers $L\ge2$ write
$$
 W_L=\sum_{z\in\{0,\ldots,L-1\}^4}\tau_{bz}F,\qquad
 V_L=\lim\mathbb E W_L^2 .
$$
For each direction $i$ as time, include any limiting static mass in the next bound. With $c_*=(11/12)^3/4>0$,
$$
 \boxed{\displaystyle
     c_* L^8 \nu_i\{0\le E\le 1/(bL)\}\le V_L .}                   \tag{1}
$$
To see this, write $T_L(n)=(1-|n|/L)_+$ and expand $V_L/L^4$ as the sum of the ordinary covariance with weight $\prod_j T_L(z_j)$. The contribution of $z_i=0$ is nonnegative by variance positivity in the other three directions. For the remaining terms use [the four transfer expansions (3)](WILSON_ODD_UPPER.md#2-an-ordinary-variance-with-four-transfer-expansions), now with positive sign. Each transverse factor is
$$
 \sum_n T_L(n)e^{in\theta}=L^{-1}
                     \left|\sum_{j=0}^{L-1}e^{ij\theta}\right|^2\ge0.
$$
On $bE\le1/L$ we have $|\theta|\le1/L$. Use $1-\cos(n\theta)\le n^2\theta^2/2$ and $\sum_n n^2 T_L(n)=L(L^2-1)/6$ to get at least $11L/12$ for each factor. In the time direction
$$
 2\sum_{n=1}^{L-1} (1-n/L)e^{-(n-1/2)bE}
 \ge (L-1)\left(1-\frac{L+1}{3L}\right)\ge L/4.
$$
This follows by $e^{-x}\ge1-x$ and the weighted mean $(L+1)/3$ of $n$. The multiplier stays nonnegative elsewhere. Multiplying the four estimates proves (1).

## 2. Two source integrals

For a direct block version put
$$
 p_L(h)=L^{-4}\limsup\log
              \big[\mathbb E e^{h W_L}\,\mathbb E e^{-h W_L}\big].
$$
Both expectations use the original Wilson cube and the same coefficient. Only local real source insertions differ. The upper limit uses the common extraction. Taking independent copies $W,W'$ of $W_L$ gives
$\mathbb E e^{hW}\mathbb E e^{-hW}=\mathbb E\cosh(h(W-W'))\ge1+h^2\operatorname{Var}W$.
Thus
$$
 \boxed{\displaystyle
 \nu_i\{0\le E\le1/(bL)\}
       \le\frac{\exp(L^4 p_L(h))-1}{c_* h^2 L^8}
                 \quad(h\ne0).}                                 \tag{2}
$$

There is also a thermodynamic version when the grid periods permit the following tiling. Use an even number $M/L$ of blocks per axis of the original torus, with $M$ observation cells per axis. Use exact rounded cells and the same reading at all centers. For each fixed $L$ assume compatible sizes on the extraction and equality of the limiting block variances with the ones in §1. For example a sequence of cell counts divisible eventually by every fixed $2L$ suffices, with the same compatibility at the mesh level. Let $p(h)$ be the upper limit of $M^{-4}\log[\mathbb E e^{hW_M}\mathbb E e^{-hW_M}]$. Center the reading in its cell. Apply [the ordinary chessboard estimate (3)](WILSON_LOCAL_PRESSURE.md) separately to the two insertions $e^{\pm h W_L}$ with unit insertions in the other blocks. The reflected copies agree with the ordinary translations by all four parities. Hence $p_L(h)\le p(h)$ for each fixed $L$. This last step requires the stated tiling. The direct block version (2) does not.

## 3. Which source responses exclude the signal?

In what follows $p(h)$ can be any common envelope of the block quantities $p_L(h)$.

* If $p(h)\le K|h|^\alpha$ near zero for $1<\alpha\le2$, choose $h=L^{-4/\alpha}$ in (2). The band mass is $O(L^{-8+8/\alpha})$. The bound is quartic at $\alpha=2$.
* Even a sequence $h_j\to0$ with $p(h_j)=o(|h_j|^{4/3})$ suffices to eliminate the quadratic coefficient. Choose $L_j=\lfloor |h_j|^{-1/3}\rfloor$. Then $L_j^4 p(h_j)\to0$ and the band mass is $o(L_j^{-2})$. The [existence of the quadratic limit](WILSON_BAND_RIGIDITY.md) upgrades this one sequence to $\nu_i(0<E\le v)=o(v^2)$ for all $v\downarrow0$.
* Conversely, if the band coefficient $c=\lim_{v\downarrow0}v^{-2}\nu_i(0<E\le v)$ is positive, (1) implies $\liminf L^{-6}V_L\ge c_* c/b^2$. For $L=\lfloor |h|^{-1/3}\rfloor$ this forces
$$
        \liminf_{h\to0}\frac{p(h)}{|h|^{4/3}}
                      \ge \log(1+c_* c/b^2)>0 .
$$
This is a necessary response of the actual two-source integrals for a surviving quadratic signal. Centering changes neither the product of the two integrals nor the positive-energy spectral weight. A bound of order $h^2$ would still allow a gapless fourth-power tail. Deciding the response of a generating family for the unmodified Wilson measure remains a dynamical problem.
