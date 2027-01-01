# A thermal bound for the signed Wilson window on an $81920^3$ cut

[Signed test](WILSON_MK_WINDOW.md) · [Starting trace](WILSON_MK_STRONG.md) · [Small replay](scripts/wilson_window_thermal.py) · [Record](data/wilson_window_thermal.json)

## 1. Results

Use $N=81920$, $T=N/2=40960$, two independent ordinary $SU(2)$ Wilson rings of length $T$ and the endpoint log ratios $L_j$ of [the signed test](WILSON_MK_WINDOW.md#3-six-changes-of-open-kernel-with-fixed-sampling-law). With the starting assumptions below, the **mean on the original samples** satisfies the following bounds for every real $b$ from zero to the listed endpoint.

| Width $w$ | Upper endpoint of $b$ | Upper bound on $\lvert\mathbb E L_0\rvert$ | Upper bound on $\lvert\sum_{j<6}\mathbb E(L_j-L_{j+1})\rvert$ | Required upper bound |
|---:|---:|---:|---:|---:|
| 64 | 0.81315 | 0.02744553 | 0.03944553 | 0.600 |
| 128 | 0.82017 | 0.31954256 | 0.33154256 | 0.540 |
| 256 | 0.820255 | 0.44290246 | 0.45490246 | 0.500 |
| 512 | 0.82027 | 0.00946218 | 0.02146218 | 0.450 |
| 1024 | 0.82027 | 0.00000499 | 0.01200499 | 0.398 |
| 2048 | 0.82027 | 0.00000001 | 0.01200001 | 0.345 |

The fourth column uses $|\mathbb E L_6|<0.012$ from [the conditional gauge calculation](WILSON_MK_WINDOW.md#4-the-sixth-open-kernel-on-the-original-samples). The bound is on the signed sum. Individual summands could be much larger.

The first row starts with the [0.813 comparison](WILSON_SHIFTED_RESOLVENT.md), using no later twisted path calculation. All subsequent rows require the [0.820 sector inputs](WILSON_820_REPLAY.md#1-what-is-checked), including the path classification, uniform endpoint normalization, local operator and feature hypotheses and mixed-precision error control of the saved matrices. Section 6 improves the conditional $5^3$ trace at $b=0.820$ to $0.00271769$. Section 7 gives **conditional gaps of at least $0.14460107$ per tick through $b=0.820007$ and $0.01303046$ through $b=0.82027$** on every spatial rectangle of sides at least five. The same inputs already force a tiny deficit at time $T$ by the long clock. The new issue here is controlling the logarithmic statistic at much shorter separations and extremely large aspect ratios. The rest of the interval up to $2.5$ and the continuum limit remain open.

## 2. From the ring to a stationary log mean

Let $K$ be the symmetric transfer divided by its Perron value on the spatial cube $N^3$. Put $z(t)=\operatorname{Tr}K^t$, $U(t)=z(t)-1$. With positive normalized ground vector $h$, write $\pi(dx)=h(x)^2dx$ in probability Haar and
$$
 p_t(x,y)=K^t(x,y)/(h(x)h(y)).
$$
These are transition densities of a reversible Markov operator $P$ relative to $\pi$. Its spectrum is nonnegative and $\|p_t-1\|_{L^2(\pi^2)}^2=U(2t)$. In particular all following norms and integrals are on the **whole cut**. The Perron factors cancel in $L_0$.

For any $b\le b_*$,
$$
                 |\log p_w(x,y)|\le B:=12 b_* N^3 .               \tag{1}
$$
Indeed factor the spatial half weight at $x$ out of the open kernel. Changing $x$ affects only $3N^3$ temporal plaquettes in the first step. The ratio of the remaining positive integrals is at most $e^{6b_*N^3}$. Integration against $h(y)$ gives the same bound for the corresponding quotient of the Perron function. Thus $p_w(\cdot,y)$ has log oscillation at most $B$, and it integrates to one.

The joint density of the two cuts on a single time-$T$ ring and the one-cut density are
$$
 r(x,y)=p_w(x,y)p_{T-w}(x,y)/z(T),\qquad d(x)=p_T(x,x)/z(T)
$$
relative to $\pi^2$ and $\pi$. Consequently
$$
 \tfrac12\mathbb E L_0=\int (r-d\otimes d)\log p_w\,d\pi^2.
$$
Since $p_T(x,x)\ge1$ by the half-time square, $\|d-1\|_1\le2U(T)$. By Cauchy and $2(T-w)\ge T$,
$$
 \|r-p_w\|_1\le\sqrt{z(2w)U(T)}+U(T).
$$
Subtracting the stationary expression now gives
$$
 \left|\tfrac12\mathbb E L_0-J_w\right|\le
 B[\sqrt{z(2w)U(T)}+5U(T)],\qquad
 J_w=\int(p_w-1)\log p_w\,d\pi^2\ge0 .                           \tag{2}
$$
$J_w$ is the sum of the two relative entropies between the stationary pair and the product of its marginals. The direction with $\pi^2$ in the numerator is sensitive to small $p_w$. Paying (1) on all of this contribution would lose the short windows.

## 3. A lower-tail bound using shorter times

This step holds for a symmetric positive semidefinite Markov transition with the finite traces used here. Write $E_l=\{p_w<e^{-l}\}$, $a_l=\pi^2(E_l)$. Fix an even $2\le k<w$. For every integer $k\le j\le w$,
$$
        \int_{E_l}p_j\,d\pi^2\le
             \sqrt{a_l}\, e^{-l/4}\sqrt{z(k)}.                    \tag{3}
$$
In fact split $j=i+i'$ as evenly as possible and put $f=p_i(x,\cdot)$, $g=p_{i'}(y,\cdot)$. By symmetry and nonnegativity of the transition measure, then nonnegativity of the spectrum,
$$
 p_w(x,y)=\langle f,P^{w-j}g\rangle
 \ge\langle\sqrt{fg},P^{w-j}\sqrt{fg}\rangle
 \ge\left(\int\sqrt{fg}\,d\pi\right)^2 .
$$
The first inequality averages the two orderings and uses the arithmetic-geometric mean inequality. It also holds for the identity at $j=w$. Thus $\int_{E_l}\int\sqrt{fg}\le a_l e^{-l/2}$. Moreover, on $\pi(dx)\pi(dy)\pi(dz)$,
$$
 \int f(z)^{3/2}g(z)^{3/2}
 \le\int \sqrt{p_{2i}(z,z)p_{2i'}(z,z)}\,d\pi(z)
 \le\sqrt{z(2i)z(2i')}\le z(k).
$$
The first step uses separate Cauchy inequalities in $x,y$ and the probability normalizations. Cauchy between the half and three-halves moments gives (3).

Suppose $U(T)\le e^{-\gamma T}$. Then every excited eigenvalue is at most $\rho=e^{-\gamma}$, directly from the finite sum. Let $m=w-k$ and use the Chebyshev polynomial of the first kind,
$$
 Q(x)=x^k\frac{T_m(2x/\rho-1)}{T_m(2/\rho-1)},\qquad
 H_m=T_m(2/\rho-1),\qquad C_m=\frac{T_m(2/\rho+1)}{H_m}.
$$
$Q(1)=1$ and $|Q(x)|\le x^k/H_m$ on $[0,\rho]$. Its nonzero roots lie in $(0,\rho)$, so its coefficients alternate and their absolute sum is $|Q(-1)|=C_m$. For the constant projection $\Pi$,
$$
 \|Q(P)-\Pi\|_{\rm HS}\le R_k:=\sqrt{U(2k)}/H_m.
$$
Integrate the identity $1=(1-Q(P)(x,y))+Q(P)(x,y)$ over $E_l$, use this Hilbert–Schmidt bound on the first term and (3) on every monomial of the second. Dividing by $\sqrt{a_l}$ when positive proves
$$
 \boxed{\quad\sqrt{a_l}\le R_k+C_m\sqrt{z(k)}e^{-l/4}.\quad}       \tag{4}
$$
In particular the attenuation in $R_k$ uses $m\operatorname{arcosh}(2e^\gamma-1)$, whose small-gap behavior is $2m\sqrt\gamma$. Equation (3) is what permits signed polynomial coefficients in a lower-tail estimate.

## 4. Integrating the logarithm

Take decreasing thresholds from $B$ in (1) to a last $L>0$. A band $[l_0,l_1]$ may use any even $k$ as above with
$$
 l_0\ge4\log C_m+2\log z(k)+s,\qquad s>0.
$$
Squaring and integrating (4) gives
$$
 \int_{l_0}^{l_1}a_l\,dl\le(l_1-l_0)R_k^2+8R_k e^{-s/4}+2e^{-s/2}.
 \tag{5}
$$
For $x>0$,
$$
 (x-1)\log x\le\frac{L}{1-e^{-L}}(x-1)^2+(-\log x-L)_+ .
$$
For $x\ge e^{-L}$ use the decreasing ratio $\log x/(x-1)$, extended at one. Below $e^{-L}$ use $L(1-x)\le L(1-x)^2/(1-e^{-L})$ on the first $L$ units and $1-x\le1$ on the rest. Thus $J_w$ is bounded by $L U(2w)/(1-e^{-L})$ plus the sum of (5). The replay uses the following degrees in order, with $k=w-m$.

| $w$ | Degrees $m$ from deepest to last band | $s$ |
|---:|---|---:|
| 64 | 24, 20, 14, 10, 6, 2 | 24 |
| 128 | 46, 36, 26, 14, 8, 4 | 24 |
| 256 | 62, 46, 30, 16, 8, 4 | 24 |
| 512 | 92, 64, 36, 20, 12, 6 | 32 |
| 1024 | 98, 48, 20, 10 | 56 |
| 2048 | 88 | 64 |

All log thresholds are computed with upper endpoints and checked to decrease. The volume-sized length $B$ affects only the deepest band in (5), paired with the strongest polynomial attenuation. Equation (2) keeps the finite return arc separately.

## 5. Accounting for the large spatial side

A bound on $U(t;2t,2t,2t)$ alone cannot be substituted for $U(t;N,N,N)$. Let $H(a)$ bound $\log z(a;\mathbf M)$ on **every** rectangle $5\le M_i\le2a$ needed in the calculation. At $a\ge a_*$ take $H(a)=e^{-\gamma a}$. For smaller times the record gives individual lower binary parameters $x_a$, so $H(a)=e^{-x_a}$. For $2t\le N$ the bound used is
$$
 \log z(t;N,N,N)\le
 \left(\frac{N}{2t}\right)^3
 \left[H(t)+2\sum_{j\ge0}16^{-j} H(2^{j+1}t)\right].             \tag{6}
$$
Only finitely many terms are necessary. To see this, write $p$ for the raw log partition divided by volume. By [axis exchange and the power norm inequality](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods), $p(t;N,N,N)\le p(t;2t,2t,2t)$. Raising the time to $2t$ costs at most $H(t)/(8t^4)$ in pressure. Now at a cube of side $a=2^{j+1}t<T$ double each axis in turn. At each change the pressure drop is at most $H(a)/a^4$, by choosing that axis as time. All spectators are at most $2a$. At the first $T\le a\le N$ increase the three spatial sides to $N$ and send the time to infinity, still costing at most $4H(a)/a^4$ in total, since $N\le2a$. This ends at $p(\infty;N,N,N)$, the Perron log per spatial volume. Multiply the sum by $tN^3$ to obtain (6). After the first dyadic term at or above $a_*$, the verifier bounds the remaining sum including that term by $16/15$ times it. The finite pressure proof only needs the clock estimates through side $N$.

For example at $w=512$ the calculation uses $x_{1024}\ge20.86507044$ and the prefactor in (6) is $40^3$. It gives $\log z(1024;N,N,N)\le0.00005589$. Formula (2) uses $T$ itself, at which the ordinary rectangle bound applies directly because $N=2T$.

## 6. The starting trace and the clocks used here

All statements about the starting moments refer to $U_b=U(4;5,5,5)$ for the original Wilson action. The new replay takes the existing local and path inputs, with no fresh determinant calculation.

### Smaller single-link residual

In [the single-link calculation, equation (6)](WILSON_MK_STRONG.md#4-the-elementary-plaquette-at-b), keep the left side at $B=0.820$ and verify the following majorant
$$
 0.001+\frac{r^2}{1+r^2/16}\big(0.008+0.218t^2\big).
$$
Here $r$ is the three-staple exterior field length and $t$ the real coordinate of the other three links' product in its frame. The same series and tail enclosures on squared arguments through 11 verify the inequality on 26,519 cells. With $u=c_1$, $a=3B$, $X=B^2(3+6u(4B)^2)$, the previous averaging now gives
$$
 D_1\le \frac{0.001+\frac{X}{1+X/16}
    (0.008+0.218(1+3c_2(a)^3)/4)}{0.94913291}\le0.19119875 .
$$
Keep $D_2\le0.07204255$ and $C=0.2008$. The squared four-link residual is bounded by $[(1+3C)D_1+3(1-C)D_2]/4\le0.11977653$, rounding after the unrounded $D_1$ calculation. The [same allocation and support bound](WILSON_MK_STRONG.md#5-an-improved-support-bound) with cap $0.53773$ gives effective traces
$$
   10^{-8}(133810443,\ 40745375,\ 24571256,\ 19555716).
$$
The operator bounds, multiplicities and vacuum factor are unchanged. Hence $U_{0.820}\le271769/10^8$.

For $0.813\le b\le0.820$ use the earlier right side $0.001+r^2(0.008+t^2/4)/(1+r^2/14)$. The replay covers the coupling cells $[0.813,0.815]$, $[0.815,0.817]$, $[0.817,0.820]$ by substituting the entire interval into the single-link test, including the endpoint $3b$ for the field. The respective rectangle counts are 7,707, 7,718 and 9,417. The remaining bounds use $3B$, $4B$ and $X(B)$ as upper limits. In particular the two-link estimate factors out $u(r_i)u(r_j)/u(3B)^2$ before averaging, always with that fixed denominator. The deleted normalizers, pair derivative bounds, heat and mode comparisons use their uniform endpoint hypotheses. In the [endpoint normalization](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) the residual term is multiplied by $u(b)^4L(u(B))/\lambda_0(K_b)\le u(B)^4$, by monotonicity of $x^4/L(x)$. The separate centered norm term uses the existing monotonicity of $x^4(Q-4x^2)/L(x)$. Thus the previous bound $U_b\le272716/10^8$ applies throughout these three cells. Below $0.813$ use $225415/10^8$.

For $0.820\le b\le0.82027$ repeat [the differential calculation](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer) with the enlarged upper endpoint. The single-eigenvalue spatial and temporal contributions are bounded by $55.64430731$ and $71.59506485$, giving the same $1/8$ norm ratio. The thermal contributions are bounded by $45.86796869$ and $69.71482035$, so $4$ times their sum is below $463$. The threshold remains $U_b\ge0.0027$. Consequently
$$
              U_b\le(271769/10^8)\,e^{463(b-0.820)}
$$
on this last interval. Both derivative checks use the same number of pressure cells, trace bounds and hypotheses as the cited calculation.

### An earlier start for width 64

For $0.813\le b\le0.81315$ start at $F=225415/10^8$. In the same differential estimate use $q=\lambda_1/\lambda_0\le U_b^{1/4}$ directly. The two factors $q^3/U_b$ and $q^2/U_b$ in its mixture comparison are bounded by $F^{-1/4}$ and $F^{-1/2}$ whenever $U_b\ge F$. The verifier reevaluates both pressure and convolution bounds with lower endpoint $0.813$ and upper endpoint $0.81315$. This gives $(\log U_b)'\le467$ above the threshold, hence $U_b\le241772/10^8$ throughout. This step does not require the 0.820 path table.

### Enlargements

| Upper $b$ | Uniform upper bound on $10^8 U_b$ | $a_*$ used in (6) | $\gamma$ |
|---:|---:|---:|---:|
| 0.81315 | 241772 | 256 | 0.20000000 |
| 0.82017 | 294025 | 384 | 0.06266975 |
| 0.820255 | 305827 | 1800 | 0.03142249 |
| 0.82027 | 307958 | 1800 | 0.01303046 |

For the first row use the [two-interval schedule](WILSON_SWARM_BRIDGE.md#4-side-lengths-rectangles-and-the-infinite-tail) with first side eight, ratio $1.46$, offset 28 and credit through $t=71$. At every requested time branch off the main trajectory by three plain changes to side $2t$ at the same time $t$. At $t=256$ the binary parameter is at least $55.13650661$. The order after the changes can be lifted to two at the same parameter by the binary order comparison. Subtracting $3.003/255$ from $55.13650661/256$ leaves more than $0.20$ and $256(0.20)>15$. The [ordinary tail induction](WILSON_820_REPLAY.md#4-independent-clock-calculation) applies.

For the other rows use the [short schedule](WILSON_MK_STRONG.md#6-clock-propagation) with ratio $1.55$, offset 110, credit through $t=139$ and the same-time plain branches. Frozen and partial clipping comparisons are rechecked at each relevant step. The second row's starting trace fits the [300221 clock](WILSON_820_REPLAY.md#5-reaching-every-clock-from-four), which applies already from time four. We use its exponential bound from time 384, retaining the more precise branches earlier. The last two rows fit the respective recorded clock budgets $306183$ and $308031$ at time four. Each gives the stated rate for every $a\ge1800$ on rectangles of sides between five and $2a$. These rate comparisons use monotonicity in the **input upper bound**, with no assumed monotonicity of the Wilson gap in the coupling.

## 7. Uniform lattice gaps from the five trace bounds

Under the hypotheses of §6 let $0.820\le d\le0.82027$. For every $0\le b\le d$ the two estimates of that section give
$$
 U_b\le10^{-8}\max\{272716,\ 271769\exp(463(d-0.820))\}.
$$
The first entry covers the full interval through $0.820$. The second covers the continuation. For each [previously checked clock](WILSON_MK_STRONG.md#6-clock-propagation) we round $d$ down to millionths and verify the displayed bound at that rational number, rounding the trace up. If the result fits the clock's starting cap, its proof applies unchanged on the entire interval.

| $d$ | Upper bound on $10^8 U_b$ | Clock cap in the same units | Gap per tick for $0\le b\le d$ |
|---:|---:|---:|---:|
| 0.820007 | 272716 | 272716 | $\ge0.14460107$ |
| 0.820207 | 299105 | 299176 | $\ge0.06518294$ |
| 0.820257 | 306110 | 306183 | $\ge0.03142249$ |
| 0.820267 | 307531 | 307604 | $\ge0.01877699$ |
| 0.820270 | 307958 | 308031 | $\ge0.01303046$ |

This proves the conditional rates on periodic spatial rectangles with each side at least five. In particular the first rate, previously obtained at a single coupling, now holds on an interval starting at zero. The argument only compares trace bounds. It requires neither monotonicity of the true gap in $b$ nor a fresh path determinant. The short-window means in §1 have their own width-dependent estimates.

Run `python3 -B scripts/wilson_window_thermal.py` for the [record](data/wilson_window_thermal.json), or add `--write` to refresh it. The `--bits 256` run reproduced the 160-bit output byte for byte. Values in integer units in the record use denominator $10^8$ except for `beta_upper_1e6` in millionths, counts, time lengths, degrees, the integer derivative ceiling and the log padding $s$. The script checks scalar enclosures, clipped branches and the application of (2)–(6). The operator arguments and the numerical accuracy of the imported path budgets remain separate assumptions or proofs for review.
