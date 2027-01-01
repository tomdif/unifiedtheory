# Testing the local gap with polynomial counts or two projected periods

26 December 2026 · Proof for review · [Rank of products](WILSON_PRODUCT_RANK.md) · [Symmetry estimate](WILSON_INVARIANT_MULTIPLICITY.md) · [Constant-count test and projected integrals](WILSON_INVARIANT_CUBE_TEST.md) · [Long boxes](WILSON_LONG_TIME_COLUMNS.md)

## 1. The weaker count hypothesis

Use the same four-dimensional $SU(2)$ Wilson setup as in the first link with spatial side $P$, $D$ ticks per physical unit and time period $T=P^5$. Use the original positive axial and diagonal transfers and the one-reference pressure bound. Take limits first in the mesh, then along any sequence $P\to\infty$ of compatible integer widths. As before one can use the other polynomial clocks with $P\mid T$ and $T/P^3\to\infty$. Write $E_i$ for logarithmic energies in physical units above the Perron level. In the simultaneous invariants $\mathcal V$ of spatial translations, electric center flips and signed permutations of the spatial axes let
$$
                 N_{\mathcal V}(G)=\#\{i\in\mathcal V:E_i<G\}
$$
count with multiplicities, including the Perron vector.

Suppose that, for some $G>0$ and finite $h\ge0$, eventually in the ordered limits
$$
                         N_{\mathcal V}(G)\le C P^h .                \tag{1}
$$
Then for **every even integer $n\ge2$ with $3n-3>h$**, the limiting reflected spectral measures of bounded local readings in those boxes have no weight at
$$
                          0<E<G/(2n).                              \tag{2}
$$
For example every $h<3$ gives the same $G/4$ as for constant count. The strictly smaller exponent can also be imposed as an upper limit for $\log N_{\mathcal V}(G)/\log P$. It is enough to impose the estimate on the extraction defining the claimed limit.

In the other direction, if the limiting measures detect arbitrarily small **positive** energies, then at **each** fixed $G>0$ the invariant count grows faster than every fixed power of $P$ on that extraction. One can use different readings at different energies. The bound on the support radius is fixed for each reading, with arbitrary regulator dependence inside that support.

### Proof

Suppose there is weight at $0<E<m<G/(2n)$. One can take the reading real and of modulus at most one by separating real and imaginary parts, using the quadratic form of the energy projection and rescaling. Fix
$$
                     nm<v<g/2<G/2 .
$$
By [the product estimate (3)](WILSON_PRODUCT_RANK.md#1-claim), at some single momentum there are at least $cP^{3n-3}/(\log(2P))^{9n}$ states through $v$. In the linear energies $D(1-e^{-E_i/D})$ they are still through $v$, while every state below $g$ in linear energy has $E_i<G$ for sufficiently large $D$. Hence [the symmetry estimate (1)](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) gives
$$
      N_{\mathcal V}(G)\ge
       \frac{1-2v/g}{384}\frac{cP^{3n-3}}{(\log(2P))^{9n}}.          \tag{3}
$$
This contradicts (1). Each $n$ is fixed throughout both limits. No rate uniform in $n$ is used.

These statements concern positive energy. The zero-energy measure is supported at zero momentum by the first cone. Under [the spectral boundary result](WILSON_SPECTRAL_ROUNDNESS.md) and its [long-period extension](WILSON_LONG_TIME_COLUMNS.md#3-local-limits-and-the-column-argument), the positive support in (2) obeys the corresponding stronger bound $E^2-|\mathbf p|^2\ge (G/(2n))^2$. In using that result take the lower energy threshold for **all** bounded local readings. The count argument up to (3) does not use a reconstruction of the continuum field or any assumption of a one-particle pole.

The [projected symmetric-function formula (3)–(5)](WILSON_INVARIANT_CUBE_TEST.md#3-a-finite-test-using-projected-partition-functions) remains applicable with $R=\lceil CP^h\rceil$. Its two errors still vanish since $\log(R+1)=O(\log P)$ and $P^3/T\to0$. Thus a strictly positive ordered lower limit of $-T^{-1}\log L_R$ suffices. A different test avoids an alternating sum with a growing number of terms.

## 2. Two short clocks and a sharper constant

Fix $\alpha>0$ and use an integer number of ticks $\tau D$ for which
$$
                   \tau=\alpha\log P+o(\log P).
$$
Logarithms here are natural. For example take $\tau=\lceil\alpha\log P\rceil$. Denote the raw projected partition function by $Z_{\mathcal V}(t)$ and put $z_{\mathcal V}(t)=\sum_{i\in\mathcal V}e^{-tE_i}$. It suffices to show
$$
 \boxed{\displaystyle
           \log \frac{Z_{\mathcal V}(\tau)^2}{Z_{\mathcal V}(2\tau)}
                                    = O(\log P) .}                 \tag{4}
$$
Then every positive energy in the local limits of §1 is at least **$3/\alpha$**, independently of the constant in (4). The periods in (4) are used to test the same spatial transfer. The local measurements in this conclusion are still on the long boxes. Both projected quantities are averages of positive ordinary lattice integrals with the group element in the time closing. There is no subtraction of an infinite-volume pressure in the ratio.

To prove this, first note
$$
 z_{\mathcal V}(\tau)
  \le \frac{Z_{\mathcal V}(\tau)^2}{Z_{\mathcal V}(2\tau)}
  =\frac{z_{\mathcal V}(\tau)^2}{z_{\mathcal V}(2\tau)}
  \le z_{\mathcal V}(\tau)^2,                                      \tag{5}
$$
using monotonicity and the invariant Perron vector. In particular (4) is equivalent to a polynomial upper bound on $z_{\mathcal V}(\tau)$.

For a spatial momentum $k$ let $z_k(\tau)$ sum over the full space of that momentum. At an integer number of ticks,
$$
                         z_k(\tau)\le384 z_{\mathcal V}(\tau).       \tag{6}
$$
Indeed write $a_g=\operatorname{Tr}(U_g Q^{\tau D})$ in Perron units. Every $a_g$ is nonnegative by kernel positivity, including for center flips and reflections, which act on the spatial slice by measure-preserving maps. For the translation group $A$ inside the full group $H$, Fourier inversion gives
$$
 z_k(\tau)\le |A|^{-1}\sum_{g\in A}a_g
            \le [H:A]\,|H|^{-1}\sum_{g\in H}a_g .
$$
On the gauge quotient $[H:A]\le384$. This estimate is for positive transfer powers. It allows the same time on both sides without the factor two in the **count** estimate. There is no claim of pointwise positivity of a sharp spectral projector.

If some bounded reading sees positive weight in $0<E<m<3/\alpha$, fix $m<m'<3/\alpha$. Apply the product estimate with any fixed even $n$ and $v=nm'$. At some momentum,
$$
        384 z_{\mathcal V}(\tau)
                \ \ge\ c_n\frac{P^{3n-3}}{(\log(2P))^{9n}}
                                             e^{-\tau n m'} .       \tag{7}
$$
It follows that the ordered lower limit of $\log z_{\mathcal V}(\tau)/\log P$ is at least $n(3-\alpha m')-3$. Taking fixed even $n$ arbitrarily large makes this infinite, contradicting (4). This proves the stated constant. Equivalently, a single local reading below $3/\alpha$ forces **superpolynomial** growth of the ratio. If (4) holds only on a subsequence the conclusion concerns local limits taken on that subsequence.

A sufficient version of (4) uses the ordinary unprojected partition functions. Indeed $1\le z_{\mathcal V}(\tau)\le z(\tau)$ and (5) applies also without projection. In this version one can use (2) in the product estimate directly, dropping the momentum restriction and the need to count momentum labels.

## 3. Status

The one-reference estimate only gives $\log z_{\mathcal V}(\tau)\le C P^3$ once $\tau$ exceeds a fixed clock. The missing Wilson estimate (4) costs $O(\log P)$ on that scale. Neither (1) nor (4) has been obtained here for a physical refining trajectory. The two conditions are alternative sufficient tests. No converse from a local gap to either finite-box test is claimed. In particular global states that decouple from local measurements may contribute to the traces.

For a gap above the zero-energy space in a continuum Hilbert space one needs a reconstruction with a dense family controlled by these measures or suitable approximation bounds. A nontrivial theory with a suitable vacuum, its identification with the desired Yang–Mills theory and extension beyond this gauge group all require further work.
