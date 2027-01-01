# A signed one-window test on two ordinary Wilson rings

22 December 2026 · [Target (2)](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) · [Open kernels](WILSON_MK_INTERPOLATION.md) · [Replay](scripts/wilson_mk_window.py) · [Record](data/wilson_mk_window.json)

## 1. The test

Use the isotropic periodic four-dimensional $SU(2)$ Wilson model with $0\le b\le 5/2$, spatial side $81920$, symmetric transfer $K$ and $Z(t)=\operatorname{Tr}K^t$. Write
$$
 T=40960,\qquad D_0=2\log Z(T)-\log Z(2T),\qquad
 \Pi=e^{-D_0},\qquad \Delta=1-\Pi .
$$
Take two independent **ordinary** time-$T$ rings. For an integer $m\ge2$ dividing $T$, put $w=T/m$. Read spatial cuts $(x_1,y_1),(x_2,y_2)$ at times $0,w$ on the two rings. Define
$$
 A=K^w(x_1,y_1)K^w(x_2,y_2),\quad B=K^w(x_1,y_2)K^w(x_2,y_1),\quad
 L_0=\log(A/B),\quad d=\frac{A-B}{A+B}=\tanh(L_0/2).
$$
This uses the sampling scheme of the [one-window estimate GBR1008](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_short.md). Here we use a different signed statistic on an exact tiling of the entire ring. For
$$
 h_m(d)=\frac{2d\,|d|^{m-2}}{1+|d|^{m-2}},\qquad
 c_m=\sup_{x>0}\frac{h_m(\tanh(x/2))}{x},
$$
with zeroth powers equal to one, we obtain **three separate upper bounds**
$$
 \boxed{\Delta\le\mathbb E h_m(d),\qquad
 \Delta\le\mathbb E\frac{2|d|^m}{1+|d|^m},\qquad
 \Delta\le c_m\,\mathbb E L_0.}                                      \tag{1}
$$
All expectations use the original Wilson samples. We do not require successive windows to be independent.

For $w=64$ we have $c_{640}<0.1028$. Define $L_j$ by replacing the open kernel in the ratio by the $j$-times blocked open kernel on straight products of the same fine cuts, as detailed in §3. We show in §4 that $|\mathbb E L_6|<0.012$. Consequently
$$
 \boxed{\quad \sum_{j=0}^5 \mathbb E (L_j-L_{j+1})\le0.600
      \quad\Longrightarrow\quad D_0<0.065013.\quad}                    \tag{2}
$$
Indeed $\Delta\le 0.1028\cdot0.612=0.0629136<1-e^{-0.065013}$. The [original comparison](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) follows since $D_{11}\ge0$. **The antecedent is proved on part of the interval.** The [direct column estimate](WILSON_MK_COLUMN.md) gives a bound below $0.492$ through $b=0.431$. The [thermal estimate](WILSON_WINDOW_THERMAL.md) gives at most $0.03944553$ through $b=0.81315$ with the earlier operator inputs. That argument also verifies longer windows through $b=0.82027$ under the additional path assumptions. The 64-tick estimate through $b=2.5$ remains open. These six terms concern open windows evaluated on fine samples. They differ from the first six differences of periodic costs $D_j-D_{j+1}$.

A second possible route at $w=64$ would suffice if $\Pr(|L_0|>5.2)\le0.06$. The unsigned bound in (1) is at most $0.001714$ off this event and at most one on it. The requisite probability bound is also open.

## 2. Signed estimate by conditioning on the unordered cuts

Integrate the window interiors. At each of the $m$ boundaries forget the ordering of the pair of cuts, then choose measurable reference orders. Let $A_i,B_i$ be the parallel and crossed products for the edge joining consecutive boundaries in this reference order. Write $d_i=(A_i-B_i)/(A_i+B_i)$, $t_i=|d_i|$ and $r=\prod_i d_i$. A relabeling at one boundary changes two adjacent signs, preserving $r$.

On this orbit, the ordinary labelings give edge signs $\sigma_i=\pm1$ with probabilities proportional to $\prod_i(1+\sigma_i d_i)$ subject to $\prod_i\sigma_i=1$. Each allowed pattern has two labelings, and the law is that of independent signs with means $d_i$ conditioned on even parity. Twisting the final gluing gives the single time-$2T$ ring, with the opposite parity and the same multiplicity. Hence the relative weight of the twisted orbit is $(1-r)/(1+r)$ and
$$
 \Delta=\mathbb E_{\rm ord}\frac{2r}{1+r}.
$$
Coincident cuts may equivalently be handled by random reference order with multiplicities. In all cases $t_i<1$ by strict positivity.

The observed signed argument at edge $i$ is $\sigma_i d_i$. Its sign has ordinary conditional mean $(t_i+r/t_i)/(1+r)$ for $t_i>0$. Multiplication by $h_m(t_i)$ gives, also at zeros by continuity,
$$
 \mathbb E[h_m(\sigma_i d_i)\mid\text{orbit}]-\frac{2r}{1+r}
 =\frac{2(t_i^m-r)}{(1+t_i^{m-2})(1+r)}.
$$
If $r\le0$ the right side is nonnegative. Otherwise put $v_i=m\log t_i\le0$ and $a=1-2/m$. The $v_i$ average to $\log r$. For $G(v)=(e^v-r)/(1+e^{av})$, writing $x=e^v$, $y=e^{av}$ gives
$$
 (1+y)^3 G''(v)=
 x[(1-y)+(1-a)(3+a)y+(1-a)^2 y^2]+ra^2y(1-y)\ge0 .
$$
Jensen bounds the mean of $G(v_i)$ below by $G(\log r)=0$. For the unsigned estimate use convexity of $2e^v/(1+e^v)$ on $v\le0$ in the same way when $r>0$, and positivity otherwise. Both estimates attain equality on an orbit with $r>0$ and all $t_i$ equal.

For the logarithmic estimate, if $r\ge0$ multiply $h_m(t_i)\le c_m\,2\operatorname{atanh}t_i$ by the nonnegative conditional sign mean, omitting zero terms. If $r<0$, the average conditional log ratio is still nonnegative. Sort $t_1\le t_2\le\cdots$. Before division by $1+r$, the coefficient of $2\operatorname{atanh}t_i$ is $t_i-\prod_{j\ne i}t_j$. Only the first can be negative. The first is at least $t_1-t_2$, the second at least $t_2-t_1$, and the log magnitude is increasing. Their sum with these weights is nonnegative. This suffices since the orbit deficit is negative. Translation invariance turns each window average into a single expectation and proves (1).

## 3. Six changes of open kernel with fixed sampling law

Use the [MK plaquette functions](WILSON_MK_INTERVAL.md) $f_j$, spatial sides $n_j=81920/2^j$, transfers $K_j$ and spatial weights $M_j$. For a fixed origin let $\pi_j$ replace every coarse spatial edge by the ordered product of $2^j$ fine links on the corresponding straight path. For $64\mid w$, define
$$
 C_j(x,y)=(M_j^{-1/2}K_j^{w/2^j}M_j^{-1/2})(\pi_jx,\pi_jy),\qquad
 L_j=\log\frac{C_j(x_1,y_1)C_j(x_2,y_2)}{C_j(x_1,y_2)C_j(x_2,y_1)}
 \quad(0\le j\le6).
$$
The two spatial end factors cancel, agreeing with §1 at $j=0$. All expectations of $L_j$ keep the fine joint distribution of the endpoints, with no hypothesis on its coarse marginal.

There is a local integral formula for each change. Use the [open-window construction](WILSON_MK_INTERPOLATION.md#2-actual-window-integrals) with fixed even transverse parities at each stage. At level $j<6$, let $I_p$ indicate that the two coordinates transverse to face $p$ are both even. On temporal and strictly interior spatial faces interpolate by $f_j^{1+u(4I_p-1)}$ for $0\le u\le1$. Write $\mathbb E_{u;x,y}$ for the normalized integral with the two projected boundaries pinned. At $u=1$, Haar integration inside the surviving $2\times2$ tiles leaves $C_{j+1}$ up to a constant. The pinned boundary paths enter only by their products. Differentiating the positive finite integrals gives
$$
 S_j=\sum_p (1-4I_p)\log f_j(U_p),\qquad
 g_j(x,y)=\int_0^1 \mathbb E_{u;x,y} S_j\,du
         =\log C_j(x,y)-\log C_{j+1}(x,y)+\mathrm{const}.
$$
Thus with $X,Y$ on a single original ring and $Y'$ on an independent original ring,
$$
 \mathbb E(L_j-L_{j+1})=2\big[\mathbb E g_j(X,Y)-\mathbb E g_j(X,Y')\big].
$$
The constant and any additive one-end terms cancel. A total same-ring minus independent mean at most $0.300$ suffices at $w=64$. No absolute value or volume division enters this requirement.

Other window lengths give the following alternatives. Each row alone suffices, subject to its last column.

| $w$ | $m$ | Upper bound on $c_m$ | Required upper bound on $\sum_{j<6}\mathbb E(L_j-L_{j+1})$ |
|---:|---:|---:|---:|
| 64 | 640 | 0.1028 | 0.600 |
| 128 | 320 | 0.111688 | 0.540 |
| 256 | 160 | 0.122447 | 0.500 |
| 512 | 80 | 0.135724 | 0.450 |
| 1024 | 40 | 0.152623 | 0.398 |
| 2048 | 20 | 0.175109 | 0.345 |

## 4. The sixth open kernel on the original samples

We prove $|\mathbb E L_6|<0.012$ simultaneously for the six rows. Set $V=1280^3$. At the two observation times, condition in each Wilson ring on all links except the **middle 62** on every length-64 spatial path in $\pi_6$. The first and last link of each path stay fixed. Two free links cannot appear in the same plaquette. Consecutive collinear links do not share a face, different parallel lines have spacing at least 64, the perpendicular corners have been excluded and the two cuts are at least 64 ticks apart in both directions. Thus the free links are conditionally independent, even across the two ends of the window.

Each has the law of a translate of a central Wilson tilt of strength at most $6b\le15$. For representation $k$ of dimension $d_k=k+1$, its central multiplier is $I_{k+1}(H)/I_1(H)$ at strength $H$, with the continuous limit at zero. The [successive ratios decrease in order](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer), and the first increases in $H$ by the variance formula. Arb gives $I_2(15)/I_1(15)<q=0.902$. Thus each conditional coarse edge has a translated central law with multipliers $0\le\lambda_{e,k}\le q^{62k}$, since central factors commute under convolution and all end links are fixed. Different coarse edges are independent given the conditioning.

**Gauge averaging on a single cut.** Denote its product density by $p$ and its vertex gauge average by $G=\mathcal Pp$. The open kernel and its logarithm are gauge invariant separately at each end by changing variables on the intervening links. We can therefore replace each density by $G$. To bound its distance from product Haar, write $\|G\|_2^2=\langle p,\mathcal Pp\rangle$. By character orthogonality each edge from $u$ to $v$ contributes, for some center $g_e$ and independent vertex Haar rotations $h$,
$$
  1+\sum_{k\ge1}d_k\lambda_{e,k}^2
             \chi_k(g_e h_v g_e^{-1}h_u^{-1}).
$$
Set $r=q^{124}$ within this section and $s=4r/(1-3r)$. The nonconstant part is bounded in absolute value by $\sum_{k\ge1}(k+1)^2 r^k\le s$. The successive dimension-squared ratios are at most $9/4$.

Expand in selected edges. A vertex of degree one kills the term by Haar integration. Distinct vertex components factor. In the simple bipartite cubic torus the smallest surviving connected set is a square, with $3V$ choices. There is no five-edge possibility since it would need to contain a four-cycle with an additional chord or a leaf. On a square successive vertex integrations enforce a common character index. In detail, the two character matrices at each vertex contract by orthogonality with a factor $1/d_k$. The two remaining traces around the square have absolute values at most $d_k$ each. Hence its absolute weight is at most $\sum_{k\ge1} d_k^2 r^{4k}\le4r^4/(1-3r^4)$.

For $\ell\ge6$ use $s^\ell$ per connected set and at most $3V\,30^{\ell-1}$ sets. Indeed the edge adjacency graph has degree 10. Starting at any edge, explore a connected set in a fixed neighbor order, recording the child slots on its discovery tree. The labeled slots recover every discovered edge, so this injects into rooted 10-ary subtrees. Their generating function satisfies $F=z(1+F)^{10}$, giving $\binom{10\ell}{\ell}/(9\ell+1)\le30^{\ell-1}$ by $10e<30$. Summing over ordered component lists divided by the factorial, allowing overlaps for the upper bound, gives
$$
 \|G-1\|_2^2\le\eta=
 \exp\left(3V\frac{4r^4}{1-3r^4}+
            3V\frac{30^5 s^6}{1-30s}\right)-1
 \le1.820438\cdot10^{-12}.
$$

**Cancellation of the two differences.** Use $F$ for the logarithm of the level-six open kernel in coarse variables. In the conditional expectation of $L_6$ it pairs with
$$
 (G_{x_1}-G_{x_2})\otimes(G_{y_1}-G_{y_2}).
$$
This has integral zero and $L^2$ norm at most $4\eta$. On product Haar of the two coarse cuts, changing one endpoint link affects only one temporal face. Thus the oscillation per variable of $F$ is at most $\operatorname{osc}\log f_6\le5\cdot4^6$. The initial bound is $2b\le5$, the fourth power multiplies it by four, and convolution with a positive probability density stays between the input extrema. A normalization cancels in log oscillation. Efron–Stein on the $6V$ links gives $\operatorname{Var}_{\rm Haar}F\le3V(5\cdot4^6)^2$. Subtracting its Haar mean, applying Cauchy–Schwarz and then removing the conditioning proves
$$
 |\mathbb E L_6|\le4\eta\sqrt{3V}\,5\cdot4^6
                  \le 0.011828816638 .
$$
The cancellation bounds the magnitude of the **mean**, with no bound claimed for $\mathbb E|L_6|$.

## 5. Checks and limitations

The [script](scripts/wilson_mk_window.py) uses outward balls for §4 and for $c_m$. On $0<x<1$ use $\tanh(x/2)\le x/2$ to obtain $2^{2-m}$, and for $x\ge10$ use $1/x$. On $[1,10]$ use 4608 intervals of width $1/512$, evaluating the increasing numerator at the right endpoint and the denominator at the left. The script also exhausts the sign patterns of 84 rational examples with both product signs and checks the equal-magnitude case with positive product. Run `python3 -B scripts/wilson_mk_window.py` or add `--bits 256` to reproduce the [record](data/wilson_mk_window.json).

The [Lean file](UnifiedTheory/Audit/WilsonMkWindow.lean) covers the scalar score identity, negative-sign compensation, derivatives, convexity, weighted Jensen step and final rational arithmetic. The gauge-law calculations and passage to conditional expectations above are analytic arguments. At $b=2.5$, the [stronger reflection criterion](WILSON_WINDOW_REFLECTION.md) allows $0.821$ on the left of (2), and the [bounded-score comparison](WILSON_WINDOW_GAUGE.md) needs only five changes totaling at most $0.0622$ for a different statistic. The required fine estimates are open there. Even a verification on this fixed coupling interval would leave continuum scaling and construction open.
