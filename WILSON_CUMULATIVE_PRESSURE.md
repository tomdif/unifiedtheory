# A cumulative Wilson pressure test for a gap above finitely many states

[Earlier pressure windows](WILSON_PRESSURE_WINDOWS.md) · [Three-clock criterion A215–217](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md) · [Finite propagation K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) · [Field implication A198–200](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md) · [Finite checks](scripts/wilson_cumulative_pressure.py) · [Record](data/wilson_cumulative_pressure.json)

A bounded sum of ordinary pressure differences along a subsequence of endpoints suffices. The bound can be **any finite constant**. The key estimate keeps the loss in a clock interpolation. At each spatial doubling this loss pays for a second difference of the log partition at three short clocks. That second difference detects a cluster of nearly equal eigenvalues.

The new inequality is at finite cutoff and is proved below. The spectral conclusion uses the companion finite propagation argument and the field hypotheses stated in §4. The required large-size pressure bound on the actual refining sequence is open.

## 1. Two sufficient tests

On every periodic isotropic four-dimensional $SU(2)$ Wilson reference of physical side $P$ with $D$ ticks per physical unit, use its actual bare coefficient $b$ on **every** auxiliary torus in the comparison. Include all sectors. Write $Z(t,n,n,n)$ for the raw partition integral with probability Haar. Choose an even $n_1$ with $n_1/D$ approaching a fixed positive physical length, and take
$$
 n_j=2^{j-1}n_1,\qquad m_j=j+1,\qquad
 B_j=\frac{\log Z(m_j n_j,n_j,n_j,n_j)}{m_j},\qquad
 \Delta_j=B_j-\frac{B_{j+1}}{16}.
$$
The $B_j$ here include the bulk. It cancels from $\Delta_j$, which is nonnegative by monotonicity of the log partition per site in every period. This is the [two-integral observable](WILSON_DYADIC_TEST.md) evaluated at the indicated clocks.

Use $\mathcal U$ for $\limsup_{P\to\infty}\limsup_{D\to\infty}$ on the field extraction, or the corresponding upper limit on a single sequence. Apply it at each **fixed** finite endpoint $N$. Either of the following suffices for separation of zero from the positive spectrum of the reconstructed Hamiltonian under §4.
$$
 \boxed{\displaystyle
   \liminf_{N\to\infty}\mathcal U
      \sum_{j=1}^N (j/N)^{7/2}\Delta_j<\infty .}                \tag{1}
$$
$$
 \boxed{\displaystyle
   \liminf_{N\to\infty}\mathcal U
      \frac{1}{\log N}\sum_{j=1}^N\Delta_j<\infty .}          \tag{2}
$$
Only the long-clock integrals at $N+1$ consecutive sizes are inputs. One may use upper bounds on each ordered upper limit in either sum. Individual limits of $\Delta_j$, decay of every $\Delta_j$ and a separately bounded reference pressure are unnecessary here. No individual-level transport between different spatial triples is used.

## 2. An exact finite comparison

More generally allow integer $m_j\ge2$ with $m_1=2$ and $2m_{j+1}\ge m_j$. The latter condition ensures $\Delta_j\ge0$. At a fixed index write
$$
 F_j(u)=\log Z(u n_j,n_j,n_j,n_j),\qquad
 R_j=2F_j(1/2)-B_j,\qquad Y_j=2F_j(1/2)-F_j(1),
$$
$$
 \Theta_j=F_j(1/2)+F_j(3/2)-2F_j(1),\qquad
 \lambda_j=\frac{m_j-1}{m_j-1/2}
                  \left(\frac{m_j-2}{m_j-1}\right)^3.
$$
All periods used are integral. The transfer power sums give $R_j\ge Y_j\ge0$ by clock power-norm monotonicity and $\Theta_j\ge0$ by log convexity. The quantity $Y_j$ is minus the log purity at clock $n_j/2$ on the spatial cube of side $n_j$. Both $Y_j$ and $\Theta_j$ are exactly the observables of A215.

We have
$$
 \boxed{\displaystyle
      R_{j+1}+2\lambda_j\Theta_j
                   \le \lambda_j R_j+16\Delta_j .}                \tag{3}
$$
For the proof abbreviate $m=m_j$, $n=n_j$. From every log partition of four-volume $V$ subtract $V B_j/n^4$ and call the result the residual. It vanishes at $(mn,n,n,n)$ and is nonpositive on every rectangle obtained from that one by enlarging periods. This follows by applying $\|a\|_p\ge\|a\|_q$ for $p\le q$ to the positive transfer eigenvalues on each spatial triple in turn, exchanging axes. The residual is separately convex at integer clocks by Hölder on the same power sums, since the subtraction is affine in each period. These facts hold for the [ordinary Wilson transfer](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods).

Put $f(u)=F_j(u)-u B_j$. Thus $f(m)=0$ and $2f(1/2)=R_j$. Interpolation at $3/2$ between $1$ and $m$ gives
$$
 f(3/2)\le\left(1-\frac{1}{2(m-1)}\right)f(1),\qquad
 f(1)\le\frac{m-1}{m-1/2}\big[f(1/2)-\Theta_j\big].              \tag{4}
$$
The second inequality follows by substituting the first into the second difference. The factor multiplying $f(1/2)$ is the usual chord factor from $1/2$ to $1$ with endpoint $m$.

From the cube of side $n$, double each of the three spatial periods in turn. At each step the value at length $2n$ is bounded above by $(m-2)/(m-1)$ times the preceding residual. Indeed, the other interpolation endpoint is at $mn$ and all spectators are at least $n$, so its residual is nonpositive. This includes $m=2$. The final box has time $n$ and space $(2n)^3$. Twice its residual equals
$$
           2F_{j+1}(1/2)-16B_j=R_{j+1}-16\Delta_j .
$$
Multiplying (4) by twice the three spatial factors now proves (3). In particular $\lambda_1=0$, so $R_2\le16\Delta_1$ regardless of the initial pressure.

## 3. Extracting a bounded purity cost and a small second difference

We show that either test yields the following finite selection. There is a finite $M$ such that for each $a>0$ we can fix a single finite $N$ and then, on every sufficiently large reference and every sufficiently fine mesh there, find some $2\le j\le N$ with
$$
                        Y_j\le M,\qquad \Theta_j\le a .          \tag{5}
$$
The index may depend on the reference and mesh. The bound $M$ is independent of $a$.

**Weighted sum.** Define
$$
 G_N=16\sum_{j=1}^N\Delta_j\prod_{i=j+1}^N\lambda_i .
$$
Iterating (3) from the zero first multiplier gives
$$
   R_{N+1}+2\sum_{j=1}^N\Theta_j\prod_{i=j}^N\lambda_i\le G_N .
                                                                    \tag{6}
$$
For $j\ge2$, $R_j\le G_{j-1}$, and nonnegativity gives
$G_N\ge G_{j-1}\prod_{i=j}^N\lambda_i$.

For $m_i=i+1$,
$$
  \prod_{i=j+1}^N\lambda_i
     =(j/N)^3\prod_{i=j+1}^N\frac{2i}{2i+1},\qquad
  (j/N)^{7/2}\le\prod_{i=j+1}^N\lambda_i
                     \le\sqrt2\,(j/N)^{7/2}.                    \tag{7}
$$
Square the individual bounds $\sqrt{(i-1)/i}\le 2i/(2i+1)\le\sqrt{i/(i+1)}$ and telescope to check this. In particular on $I_N=\{j:j-1\ge 9N/10,\ j\le N\}$, $\prod_{i=j}^N\lambda_i\ge(9/10)^{7/2}>1/2$.

Test (1) therefore gives a constant $C\ge1$ and arbitrarily large fixed $N$ at which $G_N\le C$ eventually in the ordered limits. With this strict allowance over the limiting bound, we have on $I_N$
$$
                R_j\le2C,\qquad \sum_{j\in I_N}\Theta_j\le C .
$$
Take $M=2C$ and choose such an $N$ with $|I_N|\ge C/a$. This proves (5). More generally the argument with $G_N$ works for any of the allowed clocks tending to infinity if $\liminf_N\mathcal U G_N<\infty$. The final segment on which $\prod_{i=j}^N\lambda_i\ge1/2$ has length tending to infinity since every fixed number of last multipliers tends to one.

**Unweighted sum.** Summing (3) and cancelling the first term gives
$$
 R_{N+1}+\sum_{j=2}^N\big[(1-\lambda_j)R_j+2\lambda_j\Theta_j\big]
                 \le16\sum_{j=1}^N\Delta_j .                      \tag{8}
$$
Put $A_N=\sum_{j=2}^N(1-\lambda_j)$. For the displayed clocks,
$1-\lambda_j=7/(2j)+O(j^{-2})$, so $A_N\sim(7/2)\log N$. In general this argument works for $m_j\to\infty$, $A_N\to\infty$ and (2) with denominator $A_N$.

Choose a fixed $C\ge1$ such that the right side of (8) is at most $C A_N$ eventually at arbitrarily large fixed $N$. Set $M=2C+1$. For each desired $a>0$ choose $J\ge2$ so that $2\lambda_j a\ge M(1-\lambda_j)$ for $j\ge J$. If (5) fails at every $j\in[J,N]$, then each summand there is at least $M(1-\lambda_j)$. For a sufficiently large selected $N$, $M(A_N-A_{J-1})>C A_N$, contradicting (8). This proves the second assertion.

## 4. What the selection implies

We spell out the use of [A215–217](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md). For the $M$ just obtained set $K=\lceil e^M\rceil$. Use the companion [finite propagation theorem K1381–82](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) with common tolerance $\epsilon>0$, rate $c>0$ and minimum tick count $n_*$ over $1\le k\le K$, at aspect bound $\max(8,K+1)$. These are existential constants from an analytic argument. Choose $0<e_0<1/6$ with $3e_0\le\epsilon$ and use
$$
                    a=\log(1+e_0^2/K^3)
$$
in (5). This fixes $N$ **before** refinement or the large-reference limit. Thus $n_*\le n_j\le U D$ eventually for a common finite physical bound $U$, since $n_1/D$ tends to a fixed positive length. In particular $U$ may be very large.

For clarity, normalize the nonnegative eigenvalue powers at clock $n_j/2$ to probabilities $p_i$, with $p=\max_i p_i$ and $u=\sum_i p_i^2=e^{-Y_j}\ge1/K$. Then
$$
 p\ge u,\qquad
 p(p-u)^2\le\sum_i p_i(p_i-u)^2=u^2(e^{\Theta_j}-1)
                                                     \le u^5 e_0^2 .
$$
It follows that $p-u\le u^2 e_0$. The two Perron-normalized traces at the half and whole clocks are $1/p$ and $u/p^2$. They differ by at most $e_0$ and $0\le1/u-1/p\le e_0$. For $x_i=p_i/p$, use $|x_i-\mathbf1_{x_i\ge1/2}|\le2(x_i-x_i^2)$. Both traces are consequently within $3e_0$ of the same integer $k=\#\{i:x_i\ge1/2\}$, as is $1/u$. Thus $1\le k\le K$ and the finite propagation hypothesis holds.

Under that theorem this gives separation above at most $K$ levels on all sufficiently large comparable spatial boxes at this very coefficient. On the original spatial cube the $(K+1)$-st Perron-normalized energy in physical units is at least $c/U$. The [half-clock bound in the proof of A217](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md#2-proof-and-tolerances) gives the rest of A198. Assume the field hypotheses of [A199](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md#1-inputs-at-the-actual-large-volume), including the common limits of bounded cylinder approximations, separated-copy and translation estimates, continuity away from coincidences, reconstruction by a nonnegative Hamiltonian $H$ and density of the resulting words and smearings. Then
$$
                  \dim E_H([0,c/U))\mathcal H\le K^2.             \tag{9}
$$
A finite-dimensional spectral subspace below this positive threshold already separates zero from the positive spectrum by some positive amount. With the Poincaré covariance and spectrum assumptions of A200, or the two Euclidean directions specified there, the whole interval $(0,c/U)$ is empty. The argument allows more than one vacuum. It neither constructs the continuum fields nor establishes the quantitative pressure input.

## 5. Comparisons and controls

* A scalar sequence taking value one at powers of two and zero elsewhere passes both (1) and (2). In (1) its weighted sum is at most $1/(1-2^{-7/2})$. It fails the [earlier pointwise and square-root window tests](WILSON_PRESSURE_WINDOWS.md). Conversely, $\Delta_j=(\log(j+1))/(2(j+1))$ passes the earlier pointwise test but fails (1) and (2), as seen from the last half of the indices and the harmonic integral respectively. These examples compare input conditions only.
* For $Z(t,X)=k\exp(f t\prod X_i)$, with the same integer $k$ at all shapes, $\Theta_j=0$ and $\Delta_j=(1/m_j-1/(16m_{j+1}))\log k$. Both tests allow this for every fixed $k$. Any uniform numerical requirement on an individual clock purity near one would exclude $k\ge2$.
* In the [gapless rectangular example](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry) the vacuum correction is a strictly positive constant, and the excitation correction in $B_j$ tends to zero. Hence $\Delta_j$ tends to a positive constant and both sums fail. Positivity of the spectral readings and axis symmetry alone do not prove the pressure estimate.

The new step is (3), a finite inequality for the ordinary Wilson integrals. All index selections in §3 use that inequality before taking limits. The propagation and field arguments in §4 are separate analytic inputs. In particular the constants in (9) are not numerical bounds for the mass in the refining Wilson theory.

The [finite checks](scripts/wilson_cumulative_pressure.py) use rational arithmetic for the coefficients of (3) at $2\le m\le65$, the weighted products in (7) through $N=129$, both telescoping formulas and finite examples of cluster rounding. They also evaluate (3) on 11,480 synthetic positive power sums in floating point with absolute tolerance $10^{-12}$. Run `python3 -B scripts/wilson_cumulative_pressure.py` to reproduce the [record](data/wilson_cumulative_pressure.json). The checks do not evaluate a Wilson pressure or verify the companion propagation theorem.

The [Lean proofs](UnifiedTheory/Audit/WilsonCumulativePressure.lean) derive (3) from the clock and spatial secants and endpoint signs. They cover both finite summations, the squared form of (7), the last-tenth bound, the harmonic bounds and the two finite selections in §3. Lean indices start at zero. The [axiom audit](scripts/CheckWilsonCumulativePressure.lean) lists the 16 declarations. Transfer positivity, the ordered limits and the field implication remain analytic inputs.
