# The full plaquette weight after eleven Migdal–Kadanoff iterations

22 December 2026 · [Interval calculation](scripts/wilson_mk_interval.py) · [Record](data/wilson_mk_interval.json) · [Gemini Wave 12, Route C](mass_gap_swarm_20261221/route_c_crossover/WAVE12_CROSSING_14541_AND_VORTEX_RP.md) · [One-scale test](WILSON_ASPECT_SEED.md)

## 1. Which lattice is controlled?

Take $SU(2)$ with probability Haar, $\tau=\operatorname{Tr}/2$, and normalize a central plaquette weight to Haar integral one. Use the recursion in Gemini's equation (3.1) with $\alpha=4$,
$$
 f_0(U)=\frac{e^{b\tau(U)}}{\int e^{b\tau}},\qquad
 f_{j+1}=\left(\frac{f_j^4}{\int f_j^4}\right)^{*4}.
$$
The fourth power inside the parentheses is pointwise. Outside, the symbol denotes fourfold group convolution. Write $\chi_k$ for the character of dimension $d_k=k+1$, $f=\sum a_k\chi_k$, $c_k=a_k/d_k$ and $\|f\|_A=\sum d_k|a_k|$. The following bounds include all characters and **every real $b\in[0,5/2]$**:
$$
     c_1(f_7)\le0.16280,\qquad
     \|f_{11}-1\|_\infty\le\|f_{11}-1\|_A\le2\cdot10^{-28}.       \tag{1}
$$
Consequently the four-dimensional periodic gauge model with weight **$f_{11}$** has a transfer gap of at least **59 per coarse tick** on spatial rectangles with sides at least three. Section 3 gives the proof. Section 4 describes how far the comparison back to the original Wilson measure reaches. There is no assertion of exact integration of the fine gauge field by this recursion.

The [Wave 12 script](mass_gap_swarm_20261221/route_c_crossover/verify_wave12_chasm_and_vortex.py) compares $c_1$ with the Wilson value at $0.820$ at selected inputs. Matching that number alone does not identify the action. For example the first iteration gives $c_k(f_1)=(I_{k+1}(4b)/I_1(4b))^4$ for $b>0$. At fixed argument $x>0$ the Bessel series gives $I_{k+1}(x)\sim (x/2)^{k+1}/(k+1)!$. Thus no positive Wilson coefficient reproduces this entire sequence after even one iteration. Even among positive central weights with nonnegative characters, normalized $\cosh(B\tau)$ has $c_1=0$ while $c_2$ tends to one as $B$ grows, by concentration at the two central elements.

## 2. Enclosing all modes on each interval

The character rule $\chi_i\chi_j=\sum_{k=|i-j|,\,\mathrm{step}\,2}^{i+j}\chi_k$ and its evaluation at the identity give $\|fg\|_A\le\|f\|_A\|g\|_A$. In particular $\|\tau\|_A=1$. All true coefficients remain nonnegative. Normalization divides by $a_0$ and fourfold convolution maps a normalized coefficient $a_k$ to $a_k^4/d_k^3$ by character orthogonality.

Partition the coefficient interval into 20 closed intervals $[i/8,(i+1)/8]$. On each write $b=b_*+hX$ with midpoint $b_*$, $h=1/16$, $|X|\le1$. Use Arb polynomials in $X$ through degree $K=12$ and retain characters $k\le N=16$ between steps. A ball in the constant coefficient may bound a remainder that depends on $X$. The sum of the absolute coefficient bounds controls the uniform error. Polynomials proposed by formal division are checked by multiplication back against the entire denominator.

**Initialization.** Put $x=4b_*$ and $d=4h$. The first unnormalized input can be taken to be $e^{(x+dX)\tau}/Z(x)$ with $Z(x)=2I_1(x)/x$. Its degree zero coefficients are $d_j I_{j+1}(x)/I_1(x)$. Starting with modes through $N+K$, multiply successively by $d\chi_1/(2r)$ at Taylor order $r$. The maximum needed character index drops by one each time. The total omitted Taylor norm is bounded by
$$
   \frac{e^x}{Z(x)} e^d\frac{d^{K+1}}{(K+1)!}.
$$
Divide this bound by $d_j$ for the error in $a_j$. For the independent character tail use the endpoint $x+d$, since the Taylor series in $4b$ has nonnegative character coefficients before dividing by the fixed $Z(x)$. Subtract the first $N+1$ weighted coefficients from the value at the identity. This tail does not affect $a_0$ or any of the retained input coefficients.

**Pointwise powers.** Write $g$ for the retained character series and $E$ for the upper bound on the omitted norm. Both squarings in $g^4$ retain all output characters and polynomial degrees. With $D$ a uniform upper bound for $\|g\|_A$, the omitted terms have norm at most $4E(D+E)^3$ by telescoping. This error may affect *every* mode including zero.

**Normalization and convolution.** For a polynomial proposal $p$ for $a_j/a_0$, the coefficient sum bound on $p a_0-a_j$, divided by a strictly positive uniform lower bound on $a_0$, encloses its error. Raise the resulting polynomial to the fourth power by two squarings, charging discarded degrees to a ball after each, and divide by $d_j^3$. If the normalized input tail is bounded by $H$ in the character norm, its outgoing norm is at most
$$
 \sum_{j>N}\frac{(d_j|a_j|)^4}{d_j^6}
       \le\frac{H^4}{(N+2)^6}.
$$
The script takes $H$ from all the high modes of $g^4$ and the full omitted error divided by the same lower integral bound. There is no quadrature error or presumed vanishing of high modes. At iteration eleven the largest upper endpoint rounded upwards in units of $10^{-30}$ is 185. Both `python3 -B scripts/wilson_mk_interval.py` and the same command with `--bits 256` produce the saved record.

This also proves convergence of the iteration throughout the interval. If $\delta=\|f-1\|_A\le0.01$, the nonconstant mass of $f^4$ is at most $(1+\delta)^4-1\le5\delta$ and its constant coefficient is at least one. The same convolution estimate with $N=0$ gives at most $(5\delta)^4/64\le10\delta^4$ at the next step.

## 3. Gap for the action produced by the recursion

Here $f=f_{11}$ and $\delta=2\cdot10^{-28}$. Work first on a finite time circle of length $L>2t$ with all lengths at least three. Compare laws with the spatial links at time zero fixed to any two values. A free link has six incident plaquettes. For one affected factor in its conditional density the ratio of the two normalized densities is at most $((1+\delta)/(1-\delta))^2$. Hence the total variation distance is at most $4\delta/(1-\delta)^2$. Telescope if several factors change. Counting the other three links on each incident face, with multiplicity, the row sum of the matrix of influences is at most
$$
             \rho=\frac{72\delta}{(1-\delta)^2}<e^{-59}.
$$
An influence step changes the link midpoint time by at most one tick.

For detail, start each pinned law in stationarity and at each step update the same uniformly random free link by maximal coupling. If $D_i$ is the probability of a mismatch at link $i$, the updated mismatch is bounded by the sum of the influences times the former $D_j$, with pinned mismatches bounded by one. Average over the update times and take a subsequential limit of the finite list of average probabilities. The change in each average telescopes to zero, so the resulting list satisfies that same linear inequality for every free link. Iterate it $t$ times at a spatial link at time $t$. No pin can be reached before the last step. Thus the average mismatch there is at most $\rho^t$. The two marginals have stayed stationary throughout. The difference between any two conditional means of a bounded real cut reading $F$ at time $t$ is at most $2\|F\|_\infty$ times the number of spatial links times $\rho^t$ by the union bound. In particular the covariance with the same reading at time zero is $O_{\mathbf M,F}(\rho^t)$ uniformly in $L$.

At fixed spatial size the symmetric transfer has continuous strictly positive kernel by integration over the intervening links. It is positive semidefinite by the nonnegative character expansion of the temporal factors, gauge projection and multiplication on both sides by the square root of the spatial weight. The leading eigenfunction $\psi_0$ is strictly positive and the eigenfunctions with nonzero eigenvalue are continuous. Send $L$ to infinity first. For a normalized real excited eigenfunction $\psi$ take $F=\psi/\psi_0$, bounded by compactness. In Perron units the limiting covariance is exactly $\lambda^t$ for its eigenvalue $\lambda$, by the spectral expansion and orthogonality. Taking $t$-th roots gives $\lambda\le\rho$, proving the stated gap.

## 4. A missing comparison involving ordinary integrals

For a spatial cube of side $n$ define the dimensionless cost
$$
 D(f,n)=2\log Z_f(n/2;n,n,n)-\log Z_f(n;n,n,n)
       =2\log z_f(n/2)-\log z_f(n).
$$
Any common per-plaquette normalization cancels. At $n=40$ the two terms contain the same total number of plaquettes with multiplicities. By (1),
$$
 0\le D(f_{11},40)
 \le 6\cdot40^4\log\frac{1+\delta}{1-\delta}
 < 6.2\cdot10^{-21}.
$$
Set $n_j=40\cdot2^{11-j}$, $0\le j\le11$. A sufficient **additional** upper bound for the original action would be
$$
      \sum_{j=0}^{10}\left[D(f_j,n_j)-D(f_{j+1},n_{j+1})\right]
                    \le0.065013.                                  \tag{2}
$$
Indeed telescoping gives $D(f_0,n_0)<h_2(6.785/2)$ with the binary function of [the aspect test](WILSON_ASPECT_SEED.md#2-passing-to-a-common-time). The [binary comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) implies $U(n_0/2;n_0,n_0,n_0)\le e^{-6.785/2}$. This gives a gap of at least $1/(25n_0)$ on the original rectangles of sides at least $n_0$.

**Status of (2).** The [open-column estimate](WILSON_MK_COLUMN.md) gives the entire comparison through $0.4358$ without path inputs. The [direct continuation](WILSON_MK_STRONG.md) and its [thermal refinement](WILSON_WINDOW_THERMAL.md) extend it through $b=0.82027$ under the stated path, projection, feature and numerical assumptions. On the full interval $0\le b\le2.5$ the [nonlinear comparison](WILSON_MK_COMPARISON.md) gives
$$
           \sum_{j=8}^{10}|D_j-D_{j+1}|<6.86\cdot10^{-23},
            \qquad D_j=D(f_j,n_j).
$$
The first eight signed differences are still uncontrolled at the upper end. A [reverse inequality](WILSON_MK_DIRECTION.md) shows that $D_9>D_{10}>D_{11}$ at every positive $b$ in this range. Thus monotonicity in the desired direction fails even where the cost is tiny.

Two sufficient tests bypass those first eight differences. The [signed one-window estimate](WILSON_MK_WINDOW.md) uses two ordinary rings, proves $|\mathbb E L_6|<0.012$ on the entire interval and leaves a sum of six mean changes to bound by $0.600$ for a 64-tick window. The [two-window interpolation](WILSON_MK_INTERPOLATION.md) instead requires nine normalized costs totaling at most $0.0033$. Both requirements remain open at $2.5$. The [reflection test](WILSON_WINDOW_REFLECTION.md) permits $0.821$ for the same six changes, and the [bounded odd score](WILSON_WINDOW_GAUGE.md) requires an upper bound of $0.0622$ on five different changes. A one-sided upper estimate on each unnormalized partition function gives the wrong direction for the subtracted term. Even (2) on this fixed interval would leave the growing-coupling problem. A continuum application would need estimates with increasing depth and bounded physical starting side.
