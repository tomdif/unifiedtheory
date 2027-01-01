# The Wilson fourth moment in all eight sectors at \(b=0.817\)

[Checker](scripts/wilson_swarm_sectors.py) · [Record](data/wilson_swarm_sectors.json) · [Earlier shifted comparison](WILSON_SHIFTED_RESOLVENT.md) · [Gemini's route C](mass_gap_swarm_20261221/route_c_crossover/WAVE3_ATTACK.md)

## 1. Result and dependencies

Let $U(t\,;\mathbf M)$ be the excited transfer trace at integer time $t$ in Perron units for ordinary four-dimensional periodic isotropic $SU(2)$, with log weight $b\sum_p\operatorname{Tr}(U_p)/2$. Under the analytic and numerical inputs below, uniformly for $0\le b\le B=817/1000$,

$$
 U(4\,;5,5,5)\le\frac{268955}{10^8}=0.00268955.                 \tag{1}
$$

The [rectangular propagation argument](WILSON_SWARM_BRIDGE.md) turns (1) into a gap of at least $27/200$ per tick. It is a strong-coupling lattice bound. It gives no estimate along the weak-coupling continuum trajectory.

| Calculation | Endpoint | Upper bound on the fourth moment |
|---|---:|---:|
| [Shifted comparison in the neutral sector](WILSON_SHIFTED_RESOLVENT.md#5-endpoint-witnesses-and-propagation) | 0.814 | 0.00284326 |
| [Route C, wave 3](mass_gap_swarm_20261221/route_c_crossover/wilson_b0817_certified_result.json) | 0.817 | 0.00272087 |
| Revised mode bounds and chords, same route C path input | 0.817 | 0.00268955 |

Use the [projected character expansion, path majorants and local comparison inputs](WILSON_STRONG_EXTENSION.md#scope-of-the-proof) of the earlier argument, the [two-link residual bound](WILSON_ENTROPY_EXTENSION.md#3-keep-the-covariance-of-two-link-averages) and the [two-inverse trace argument](WILSON_SHIFTED_RESOLVENT.md#3-combining-the-two-inverses). The endpoint-specific hypotheses here are the route C local dual and tree cut inequalities and the validity of its path, edge and pair budgets **in each electric sector**, including their shared endpoint normalization. We use the [route C result table](mass_gap_swarm_20261221/route_c_crossover/wilson_b0817_certified_result.json) for those estimates. Each row indexed by $r$ applies to **one** sector with $r$ odd axes, with multiplicities $1,3,3,1$.

The [source verifier](mass_gap_swarm_20261221/route_c_crossover/verify_b0817_certified.py) uses Arb/Acb for inversions and determinants. Its Fourier assembly inside `compute_456_resolvent_flint` uses NumPy binary64 matrix products with explicit error allowances. Thus the source table depends on mixed-precision error control, including the behavior of the BLAS products and conversion radii. The imaginary-part diagnostic has an additive tolerance. Realness follows analytically from conjugate modes. The [red-team review](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE4_ACD.md) checks several constituent arguments. The source Lean file checks scalar implications. The standalone checker for (1) takes the expensive table as input and uses Arb and exact arithmetic for the subsequent estimates. It does not regenerate or independently certify the path determinants, the local duals or the analytic Wilson inputs.

## 2. Interpreting the path input

Write $c_j(t)=I_{j+1}(t)/I_1(t)$ by continuous extension at zero, $x=c_1(b)$ and $u=c_1(B)$. Put

$$
 L(x)=1+1500x^6+246000x^{12},\qquad
 Q=1.12861,\quad Q_c=Q-4u^2,\qquad P=1+3c_2(4B)^3 .
$$

The additional vacuum term follows by the [single-seam reflection argument](WILSON_STRONG_EXTENSION.md) with two edge-disjoint crossing plaquettes. Remove both, then insert characters of arbitrary degrees on both. Their product is a positive definite kernel across the seam. Thus after factoring out the two single-face partition functions, the remaining character series has nonnegative coefficients in $c_i(t_1)c_j(t_2)$. The first and mixed derivatives are nonnegative by monotonicity. Differentiating the full partition function once in each coupling gives $\mathbb E[\chi_1(U_{p_1})\chi_1(U_{p_2})]\ge 4x^2$. Each pair contributes at least $x^8(4x^2)^2$ to the constant Rayleigh quotient. The checker finds 15,375 pairs with 15,375 distinct unions of eight links, so their unit Haar features are orthogonal. The single squares contribute $375x^4(2x)^2$. This proves $\lambda_0(K)\ge L(x)$ for the transfer normalization used in the earlier argument.

Use the compression of $K$ to the centered gauge-invariant functions in sector $f$, scaled by $L(u)/\lambda_0(K)$, and denote it by $D_f$. The source subtracts the single-square centering discount after forming the path sum. Uniformity follows from monotonicity of $x^N/L(x)$ for $N\ge4$ and $x^4(Q-4x^2)/L(x)$ up to $u$. The checker verifies the sufficient derivative bound
$$
 4-8u^2/Q_c-9000u^6-12\cdot246000u^{12}>0 .
$$
The endpoint lower bound used in (1) is $L(u)\ge1.09352224$.

For clarity, the longer-walk input from [route C Lemma 1.2](mass_gap_swarm_20261221/route_c_crossover/REPORT.md) needs the vertex reservations explained in the [multi-loop audit](mass_gap_swarm_20261221/route_e_redteam/AUDIT_ROUTE_C.md). With $\rho_4=2(1.008)^2/3$ and $\rho_6=4/5$, the **charged coefficient** must admit both the old visit bound and the new bound from cyclic gaps of lengths four, five and six. One can then use their minimum, retaining the old bound for the excess term. A literal comparison $\rho_4^M\le\rho_4^{a_4}\rho_6^{a_{56}}$ between the powers alone fails on four circuits of a square, where $M=12$ and $a_4=16$.

In detail, at a vertex with total multiplicity $m\ge3$, let $h_3,h_4$ count loops with all cyclic gaps there at most six and respectively three or at least four visits, for loops of length at least 13. Then $3h_3+4h_4\le m$ and
$$
 1.02^m\frac{2^m}{(m+1)!}\le (2/3)^{m-1+h_4}(4/5)^{h_3}.
$$
After division by $(2/3)^{m-1}$ the left side is below $4/5$ at three and below $2/3$ at four. Its successive ratio $3.06/(m+2)$ is at most $0.612$ for $m\ge3$, which proves the bound by adding groups of three or four. Each such loop requires at most one extra reservation beyond its ordinary visit charges. Three short gaps must include a five or six since the length exceeds 12. For four or more visits one extra $2/3$ suffices. The common-vertex charges for different loops remain available. This is the interpretation of the return weights used here.

## 3. Sectorwise operator bounds

Use $H=\sum_i(I-E_i)$ with the magnetic one-link conditional expectations. Each $E_i$ preserves the electric sectors by equivariance under center flips. The centered subspace is invariant, and sectors of nonzero flux already have mean zero. From the source take $H\ge\gamma I$, $\gamma=0.643$, local constants $\mu=0.721$, $\alpha=0.550$, and pair bound $C=0.200100$. Let $X,y$ be the per-sector upper path trace and maximal edge budget from `trace_upper` and `edge_upper`. For a fixed sector the [two comparisons](WILSON_SHIFTED_RESOLVENT.md#2-a-second-bound-from-the-same-cuts) give
$$
 D_f\preceq y(I+JH^{-1}),\qquad
 D_f\preceq y((1-s)I+J_1H^{-1}),\qquad v=y(1+J/\gamma).
$$
Here the orbit calculation precedes rounding $y$ up. Increasing $y$ in these two final bounds preserves both inequalities. The first uses the cut credit, the second uses only nonnegativity of every shifted distinct-pair weight and the local plaquette and pair bounds. At shift $s$ the second loss is the uncredited first loss minus $(3-4\mu)s$. The checker uses
$$
 J\ge \text{loss\_upper}/10^8,\qquad
 s_{\rm old}\le s\le\text{s\_min\_lower}/10^8,\qquad
 J_1\ge\text{J1\_upper}/10^8-0.116(s-s_{\rm old}),
$$
where $s_{\rm old}$ is the shift in the source row.

The first seven parameters below use units of $10^{-3}$. The two feature bounds $a_r,d_r$ use units of $10^{-4}$. Only $d_1$ enters the trace.

| $r$ | $J$ | $s$ | $J_1$ | $p$ | $q$ | $c_0$ | $c_1$ | $a_r$ | $d_r$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 251 | 705 | 764 | 986 | 360 | 114 | 1259 | 8461 | 6250 |
| 1 | 297 | 648 | 804 | 936 | 399 | 65 | 1328 | 8372 | 6040 |
| 2 | 269 | 658 | 758 | 981 | 402 | 65 | 1328 | 8372 | 6040 |
| 3 | 252 | 653 | 730 | 985 | 390 | 112 | 1262 | 8458 | 6242 |

For $h\ge\gamma$ put $f_0=(v/y)h/(h+J)$ and $f_1=(v/y)h/((1-s)h+J_1)$. Define
$$
 G_r(h)=\max\left\{1-(p+p^2+p^3)(f_0-1),\
 p^3-\frac{p^3-q^3}{1/q-1/p}(f_1-1/p),\ q^3\right\}.
$$
For a unit eigenvector of $D_f$ with eigenvalue $\lambda v>0$, rank-one comparison with each upper operator gives $\langle f_i(H)\rangle\le1/\lambda$. The decreasing chords of $z^{-3}$ on $[1,1/p]$ and $[1/p,1/q]$, then the constant $q^3$, yield $\lambda^3\le\langle G_r(H)\rangle$. Summing first gives
$$
 \operatorname{Tr}D_f^4\le v^3\operatorname{Tr}(D_f G_r(H)).
$$
This requires no commutation between $H$ and $D_f$. On 8,192 intervals of $[\gamma,4]$ in each row the checker compares the decreasing envelope at the left endpoint with the quadratic at the right. Above four use $G_r(4)<c_0$. As in the earlier comparison, for all $m\ge4$,
$$
 0\le G_r(h)\le c_0+c_1 k_m^2(1-h/m)^2,\qquad
 k_m=\frac{1-\gamma/4}{1-\gamma/m}.
$$

## 4. Revised feature estimates

Apply the [support and cofacial pair argument](WILSON_SHIFTED_RESOLVENT.md#4-averaging-links-outside-a-feature) to each feature with its magnetic mean removed. The squared conditional-mean fraction on link $i$ of degree one is at most $4c_1(t)^2/(1+3c_2(t))$ at tilt $t\le4B$. Here $c_j(t)$ denotes a character ratio, distinct from the quadratic coefficients. The checker bounds this fraction by each line $(k+\ell t^2)/1000$ for
$$
 (k,\ell)=(360,48),(408,40),(464,32),(531,24),(784,0)
$$
on 4,096 cells. For degrees at least two it verifies $9c_2(4B)^2/(1+3c_2(4B))<0.367$, sufficient by the decreasing Bessel numerator bound for $4B<6$.

For $h_i$ occupied parallel-opposite links, averaging the remaining opposite links as in the earlier proof gives an integrated upper fraction $\min(0.784,0.625+0.043h_i)$. The checker evaluates each line at the corresponding upper bound on the conditional second moment of $t$. The graph counting argument uses the absence of degree-one vertices and holds in every flux sector. For $m\ge6$ the squared residual of $I-H/m$ relative to the centered norm is therefore bounded by
$$
 R_m=\min(0.784,0.625+0.043b_m)
       -0.216\cdot0.625(1/4-1/m),\qquad
 b_6=1,\quad b_m=\lfloor m/2\rfloor/2\ \ (m\ne6).
$$
Checking $c_0+c_1k_m^2R_m<a_r$ for $6\le m\le16$ suffices since both factors decrease thereafter. For four- and five-cycles of higher degree use $c_0+0.367c_1<a_r$.

The remaining five-cycles wind straight. For each of the 25 cycles in a single-odd sector every link has $h_i=0$. For distinct links $i,j$ on the cycle, $E_i,E_j$ commute and the four opposite links of $i$ belong neither to the cycle nor to a staple of $j$. Thus $E_j\phi$ retains degree one on $i$ and is fixed under variation of those four links. Applying the integrated estimate twice gives
$\langle E_i\phi,E_j\phi\rangle=\|E_iE_j\phi\|^2\le0.625^2\|\phi\|^2$.
The checker verifies the geometry on all 1,500 ordered pairs in the three directions. Diagonal terms cost $0.625$, so
$$
 c_0+c_1k_5^2(0.625/5+4\cdot0.625^2/5)<d_r .
$$
The isolated five-cycle budget is $Pu^5$ since the five edges are mutually noncofacial and cannot split into two closed walks. For the 375 elementary fundamental squares the two-link residual estimate gives $D_*\le0.21370835$ from the source single and pair bounds.

## 5. Summation and replay

With row parameters as above, upper bounds $T_r$ for $\operatorname{Tr}(D_fG_r(H))$ are
$$
\begin{aligned}
 T_0&=a_0(X_0-375u^4Q_c)+375u^4(c_0Q_c+c_1D_*),\\
 T_1&=a_1(X_1-25u^5P)+25d_1u^5P,\\
 T_r&=a_r X_r\qquad(r=2,3).
\end{aligned}
$$
These subtractions extract individual terms of the positive path budget. The checker applies them after the trace comparison. The rounded outputs have denominator $10^8$.

| $r$ | Number of sectors | $T_r$ upper | $v_r$ upper |
|---:|---:|---:|---:|
| 0 | 1 | 154965180 | 12438777 |
| 1 | 3 | 42456445 | 8060521 |
| 2 | 3 | 25277974 | 6035609 |
| 3 | 1 | 20160565 | 5277235 |

Compression interlacing and the scale $L(u)$ give
$$
 U(4\,;5,5,5)\le L(u)^{-4}\sum_{r=0}^3\binom3r v_r^3 T_r
 \le 0.00268954060868 < 0.00268955 .
$$
The middle bound already allows separate upward rounding of both columns and downward rounding of $L(u)$. Before rounding the two columns, Arb gives $0.00268954036847$ as an upper bound.

Run `python3 -B scripts/wilson_swarm_sectors.py` for deterministic JSON on stdout. Add `--write` to regenerate the record. The top-level `fourth_upper_1e8` is the input to propagation.
