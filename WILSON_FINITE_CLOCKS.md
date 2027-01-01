# A finite list of physical geometries from a starting pressure bound

27 December 2026 (New York) · Conditional proof for review · [Single spatial shape](WILSON_CURVATURE_BARRIER.md) · [Clock subdivision](WILSON_CLOCK_NET.md) · [Physical gap input](WILSON_ENTROPY_SEED.md#1-results)

## 1. Specify all tests in advance

Use the notation and hypotheses of [the single-shape theorem](WILSON_CURVATURE_BARRIER.md). Fix a starting index $j_0\ge20$ with the required earlier times above the thermal series and pressure thresholds. In particular take $P_{j_0}/(256j_0\cdot128)$ above the reference with slack. Make the same choice for the initial $Z_k$ if needed. Fix a bound for the four $Z_k$ before $j_0$ and for all $X_k$ through $j_0$ using the reference pressure. One can use the quadratic bound [in (4) here](WILSON_SIX_SHAPES.md#2-two-scalar-pressure-comparisons) on the shortest cube and multiply by the ratio of volumes. Use these bounds to fix $R_*$ and any
$$
    A\ge R_{j_0}+16/9,\qquad
           B_j=A\left(\frac{j}{j_0-1}\right)^{9/16}\quad(j\ge j_0).
$$
Choose an integer $J>j_0$ such that
$$
                    3 B_{2J}/J \le .020 .                          \tag{1}
$$
Since $9/16<1$, this is finite. All these data may be chosen before knowing any new covariances.

At each $j_0\le j<2J$ take the spatial $P_j$ cube. In $[P_j/(256j),4P_j/5]$ take times with successive ratios at most
$$
                         1+1/(2^{25}B_j) .                         \tag{2}
$$
Include the endpoint gaps in the same rule. Require the mesh lower limit of $D_s$ on this list to be at most $10^{-20}$. Simultaneous spatial symmetries may be imposed in these tests. In addition require the sign estimate (2a) of the single-shape theorem at the exact cubes for $J\le j<2J$. Then under the stated hypotheses the selected gap is at least
$$
                        \frac{1}{30P_{2J-1}} .                     \tag{3}
$$
A geometric net uses $O(B_j\log(2j))$ periods per size. The initial constant $A$ may be very large. All the tests concern genuine Wilson laws at arbitrarily fine spatial cutoff. Finiteness of the set of **physical shapes** does not make these numerical checks on finite matrices.

## 2. Verifying the scale used to choose the net

Use the induction in [§4 of the single-shape theorem](WILSON_CURVATURE_BARRIER.md#4-growth-and-finding-one-useful-size), at the start of index $j$ knowing $Z_k\le4R_k$ at the earlier indices in use. Take $R_k$ for the four starting indices to include $R_*$ as there. We have $R_j+16/9\le B_j$ from earlier steps. Indeed
$$
 \prod_{m=j_0}^{j-1}(1+9/(16m))\le
 \exp\left(\frac9{16}\sum_{m=j_0}^{j-1}1/m\right)
                      \le(j/(j_0-1))^{9/16}.
$$
The induction step still has to prove (5) in that theorem at this $j$. Crucially it may bound its net spacing by an **earlier** rectangle, independently of the current short side.

Fix $\ell_j\le t\le3/4$, times here in units of $P_j$. With $Y=Y_j$ the estimate at the end of [§3 there](WILSON_CURVATURE_BARRIER.md#3-integrate-the-curvature-once-with-a-linear-weight) gives
$$
    Y(\ell_j/8)\le8192 Z_{j-4}\le2^{15}B_j.
$$
Hence $M=1+Y(t/8)-Y(2t)\le2^{16} B_j$. For $|a-1|\le1/4096$ and energy $E$ in units inverse to $P_j$, convexity gives
$$
        t\,\mathbb E_{p_{at}} E\le(2/a)Y(at/2)\le 2^{17}B_j .
$$
Thus successive grid ratios $a=w/(tP_j)$ in this window differ by at most $1/(2^{24} B_j)$. The TV distance between such successive thermal laws is at most $1/128$ by [the tilt bound (3)](WILSON_CLOCK_NET.md#2-why-a-large-thermal-jump-cannot-hide-between-grid-points). At $L=2048\sqrt M$ the same spacing is less than $1/(4L)$. In fact $4L\le 2^{21}\sqrt{B_j}$. The entire interval $|a-1|\le1/(2L)$ is in the test range with slack.

The [finite-grid reweighting argument](WILSON_CLOCK_NET.md#2-why-a-large-thermal-jump-cannot-hide-between-grid-points) now bounds the root distance between the two thermal laws at $a=1\pm1/(4L)$ by $26\sqrt{189\cdot10^{-20}}$. It first compares the enclosing grid points using the intermediate grid points, then uses monotonicity of the affinity when shrinking the interval. The variance estimate loses only the factor four from halving the radius. This gives (5) with $a$ there equal to $4\cdot10^{-7}$. The remainder of the induction at $j$ follows verbatim, including $R_{j+1}\le(1+9/(16j))R_j+1/j$.

## 3. The last index and a lattice of permitted clocks

By (4) and §4 of the single-shape proof, $c_k\le(12/128)B_{2J}/k$ for $J-1\le k<2J$. Summing (9) of that proof gives
$$
 \frac1J\sum_{j=J}^{2J-1}[Y_j(1/2)-Y_j(1)]
        \le \left(1+\frac{15}2\frac{12}{128}\frac{J}{J-1}\right)
                                     \frac{B_{2J}}J
        \le \frac{3B_{2J}}J .
$$
This proves (3) by (1) and the sign and purity argument. In particular the tested size giving the small decrement need not be identified in advance.

If using the [blocking calendar](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits), take $P_0$ an admissible multiple of 16. At each $j$ a time lattice of spacing $16/D_h$ suffices provided
$$
           16/D_h \le \frac{P_j}{256j}\frac1{2^{27}B_j}.
$$
Indeed a geometric list of relative step $1/(2^{26}B_j)$ can be rounded inside the interval, with the endpoint gaps included, since the absolute error is at most the spacing. Alternatively use the full lattice in the interval. At a given start and $A$ the displayed restriction eventually permits $h=0$ because $P_j$ is exponential in $j$. There may be many initial indices needing finer resolution. All shape, history, and divisibility assumptions of a particular blocking argument are additional inputs if that argument is used to prove the covariance estimates. The present implication is entirely about the original fine laws and their limits.
