# Which finite observations suffice for the pair moment test?

30 December 2026 (New York) · Proof for review · [Pair inequality](WILSON_PAIR_RENYI.md) · [Strip comparison](WILSON_CUT_PARTITIONS.md#2-a-separate-channel-for-each-cut) · [Earlier one-cube proof](WILSON_ONE_CUBE_SEED.md) · [One-link test](WILSON_CUBE_CHANNELS.md)

## 1. An error bound before taking any limits

Use the [pair moment notation](WILSON_PAIR_RENYI.md#2-from-one-pair-to-a-spectral-moment) at separation $s/r$. Let two independent channels on a pair of records of joint law $V$ regenerate the fine pair to total variation error at most $\delta$, with the correct one-slice marginals. Total variation is the supremum over events. Write $D_\alpha(V)$ for the Rényi divergence from the product of the two actual record marginals. With $B\ge z(s/r)$ put
$$
 \theta=1-1/\alpha,\qquad k=1+(1-2/r)\theta,\qquad
 q=r/k,\qquad \eta=\frac{r-q}{q-1}.
$$
Then
$$
 \boxed{\quad kY(s/k)-Y(s)
       \le \theta D_\alpha(V)+r\big(\delta B^\eta\big)^{1/r}.\quad}  \tag{1}
$$
In particular at $r=4,\alpha=3/2$, $k=7/6,\eta=4/17$. It suffices that
$$
 D_{3/2}(V)\le .006,\qquad \delta\le10^{-16} B^{-4/17}.             \tag{2}
$$
Indeed the right side of (1) is then at most $.0024<\frac23\log(1.00375)$. This is the input to [the spatial enlargement](WILSON_PAIR_RENYI.md#4-enlarge-three-sides-at-one-clock) including the rounded version. A finite observation can hide rare modes. The cost of this in (1) is expressed in terms of the earlier trace. The exact pair comparison with $\delta=0$ needs no such bound.

**Proof.** The regenerated likelihood $\widetilde m$ relative to the product of the slice marginals has moment at most $\exp((\alpha-1)D_\alpha(V))$ by conditional Jensen under the independent input law. Average the regenerated pair with its transpose if necessary. This preserves the moment bound and cannot increase the error. Retain $m_g=\min(m,\widetilde m)$ and put $u=m_g/m$, with value zero where the denominator vanishes. Then $0\le u\le1$ is symmetric and $\int m(1-u)\le\delta$.

Use $A=Q^{s/r}/Z^{1/r}$ with kernel $a$ in thermal coordinates and $B_0$ with kernel $a u$. By (3) of the main note,
$$
 \|B_0\|_{S^q}\le e^{\theta D_\alpha(V)/r},\qquad
 \|A-B_0\|_{S^r}^r\le\delta .
$$
The second bound follows by the nonnegative cycle integral for the even power, discarding all but one factor $1-u$. Although $A-B_0$ can have negative eigenvalues, its even trace power is exactly the required Schatten power.

Let $T=\operatorname{Tr}A^q=\sum_i p_i^{1/k}\ge1$. Pair both terms of $A=B_0+(A-B_0)$ against $A^{q-1}$ and apply trace Hölder. The first contribution is at most $\|B_0\|_{S^q}T^{(q-1)/q}$. For the second put $h=(r-q)/((r-1)(q-1))$. Since $q>2$, $0\le h\le1$ and
$$
 \operatorname{Tr}A^{(q-1)r/(r-1)}
       \le(\operatorname{Tr}A)^h T^{1-h}\le B^h T^{1-h}.
$$
After division by $T^{(q-1)/q}$ this gives
$$
 T^{1/q}\le e^{\theta D_\alpha(V)/r}
               +(\delta B^\eta)^{1/r}T^{-\eta/(rq)} .
$$
Drop the last power, take logs and use $\log(1+x)\le x$. The result is (1).

An initial error $\delta$ without marginal control may be replaced by $3\delta$. Postcompose each output channel with a coupling to the desired marginal, changing that coordinate with probability at most $\delta$. Use independent randomness at the two coordinates.

## 2. A fixed sampling level at weak coupling

This section uses the [complete-slice version of V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) and the [earlier pressure estimate](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate) on a common refining family of Wilson cubes. Use physical side $P$, with $4\mid s$ and $s=P D_N$ ticks, and take mesh limits first for each fixed admissible $P$. For sufficiently large $P$ and sufficiently fine meshes at that $P$, assume
$$
    B=e^{C_* P^2}\ge z(s/4)
$$
with $C_*>0$ independent of $P$. The cited pressure hypotheses allow any $C_*>5.5 C_0$ above the reference threshold. Use V17 with separation parameter $w=w(P)$ between $K\log P$ and $P/4$. From two level-zero strips of half-width $w/4$ about the two cut times one can independently regenerate the fine pair with
$$
       \delta\le C(1+P)^4 e^{-c_0 w},\qquad c_0>0,                  \tag{3}
$$
absorbing rounding and marginal correction into the constants. Use the actual joint level-zero law with a fixed calendar. The two input strips are allowed to be dependent.

Here is one resulting open estimate. Choose $K>80/c_0$ and $0<c<c_0/(4C_*)$, and put
$$
 d=cw/P^2,\qquad \alpha_P=1/(1-2d).
$$
On the two strips take their ordinary law $V$, or the finite records of §3. It suffices, with the same hypotheses as above, to have
$$
 \boxed{\qquad D_{\alpha_P}(V)
        =o\big(d^3\log^3(1/d)\big).\qquad}                         \tag{4}
$$
For example, either of the following rates on an unbounded sequence of fixed physical sizes suffices. Interpret the left sides as bounds on the mesh lower limits on the common extraction.

| $w$ | Order minus one | Sufficient divergence bound | Links in the two strips |
|---|---|---|---|
| $P/4$ | $\asymp 1/P$ | $o((\log P)^3/P^3)$ | $O(P^4)$ |
| $K\log P$ | $\asymp(\log P)/P^2$ | $o((\log P)^6/P^6)$ | $O(P^3\log P)$ |

To verify this, first quantify the gain in the [three spatial comparisons](WILSON_PAIR_RENYI.md#4-enlarge-three-sides-at-one-clock). For $\varepsilon>0$ set $v_3=.03880$ and define the earlier thresholds by equality,
$$
 v_{j-1}=\exp\!\big(\tfrac23 G_{1+\varepsilon}(v_j)\big)-1
       \quad(j=3,2,1),\qquad
 H_*=\log(1+v_3)-\frac{v_3\log v_3}{1+v_3}.
$$
A **strict** starting cost below $G_{1+\varepsilon}(v_0)$ suffices when $s/a_0\ge1+\varepsilon$. The strictness continues at each later step because $\log(1+U_j)$ is strictly increasing in $U_j$. Write $\ell=\log(1/\varepsilon)$. As $\varepsilon\downarrow0$,
$$
 \begin{aligned}
 v_2&\sim (2/3)H_*\,\varepsilon,\\
 v_1&\sim (2/3)^2 H_*\,\varepsilon^2\ell,\\
 v_0&\sim 2(2/3)^3 H_*\,\varepsilon^3\ell^2,\\
 G_{1+\varepsilon}(v_0)&\sim (16/9)H_*\,\varepsilon^4\ell^3 .
 \end{aligned}                                                       \tag{5}
$$
For the first step differentiate $G_R(v_3)$ in $R$ at one. For a varying $v\sim C\varepsilon^a\ell^b$ with $a,C>0$, the mean value theorem in $R$ gives $G_{1+\varepsilon}(v)\sim a\varepsilon v\ell$, since $\varepsilon|\log v|\to0$. Apply this at $a=1,2,3$ and use $\exp(x)-1\sim x$.

In (1) now $k=1+d$ and $\eta=4d/(3-d)\le2d$ eventually. Choose $a_0=4\lceil s/(4k)\rceil$, so $s/a_0\ge1+d/2$ eventually in the mesh at each fixed $P$. Use $\varepsilon=d/2$ in (5). Equation (3) gives
$$
       (\delta B^\eta)^{1/4}
          \le C'(1+P)e^{-c_0w/8}
          =o\big(d^4\log^3(1/d)\big).
$$
Indeed $c_0 K/8>10$ and $d\ge cK(\log P)/P^2$. The first term in (1) has the same little-oh bound by (4) and $\theta=2d$. This proves the required strict starting inequality. It is enough to choose **one sufficiently large fixed $P$** with slack, and then take the successful subsequence of meshes at that size. Under the [same selection assumptions](WILSON_PAIR_RENYI.md#7-physical-scope-and-verification), the limiting rate is at least $.10904903/((3/2)P)$ since the enlarged side is at most $3s/2$. No joint limit with unbounded $P$ is taken in this last step.

## 3. Finite labels with a linear total bit budget

There is an option for (4) with a deterministic bound of $O(m_0)$ **bits in total** on each strip of $m_0$ links. It uses the last sampling step and measures an auxiliary random label. It does not require a deterministic quantization of the final link values.

Assume the [joint generation with predictors and tags](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled) and [smooth last noise bound](WILSON_SPATIAL_ENTROPY_BOXES.md). Conditional on all inputs to this step, the link outputs are independent with densities $f$ relative to probability Haar on $SU(2)$. Assume a common uniform bound and Lipschitz constant in quaternion distance, independent of the volume and depth at this fixed level. Bounded log density and bounded log Lipschitz constant suffice. Only the noise is required to factor in this way.

Take nested dyadic partitions of the four coordinates in $[-1,1]^4$ restricted to the quaternion sphere. Each cell at generation $j\ge0$ has diameter at most $4\cdot2^{-j}$ and a name of $4j$ bits. Ignore Haar-null cells and use a consistent convention on boundaries. Let $f_j$ be the cell infimum at generation $j$, with $f_{-1}=0$. Then $f_j\uparrow f$ and $\int(f-f_j)\le C 2^{-j}$. A label $(j,E)$ consisting of a generation and one cell has conditional probability
$$
          \int_E(f_j-f_{j-1})\,d{\rm Haar}.
$$
These probabilities sum to one. Given the label, sample Haar conditionally on the cell. This produces **exactly** $f$ after averaging, by telescoping the nonnegative increments. Cell infima are measurable in the predictors by continuity and a countable dense list for each cell. Generate the labels using the original predictors and tags for both strips in the same history. Thus the two lists can be dependent even though the link labels are conditionally independent.

The generation $J$ of a label has $\Pr(J>j\mid\text{inputs})\le C2^{-j}$. Hence $\mathbb E(2^{J/2}\mid\text{inputs})\le C_1$ uniformly. Encode a generation in unary with a terminator, followed by the cell name, for length $5J+1$. By conditional independence and Markov,
$$
 \Pr\left(\sum_{i=1}^{m_0} J_i>H m_0\right)
              \le (C_1 2^{-H/2})^{m_0}.
$$
Choose a fixed integer $H$ large enough for a bound $e^{-m_0}$. Replace a whole over-budget strip list by one flag. Pad the other lists to a fixed length $1+(5H+1)m_0$. For the flag decode the strip from its true conditional distribution given this flag. For an ordinary list decode independently inside the named cells. This keeps each marginal exact, and changes the joint law by at most the probability that either flag is used. Since $m_0\asymp P^3w$, this is absorbed into (3). Postcompose the regeneration channels there.

The statistic for this option is the divergence of the **two finite label lists**. Their probabilities are defined by a local randomized readout of the last inputs. An estimate for already sampled continuous links need not pass to these labels. The budget bounds the representation size. It gives no efficient algorithm for estimating a tiny divergence on an exponentially large alphabet.

## 4. The role of rare labels

Consider the [uniform projection model](WILSON_QUARTER_PAIR_RECORDS.md#4-what-rare-events-can-hide) with $N=10^{12}$, $a=N^{-1/2}$ and $Q^{s/4}=P+a(I-P)$. Here $P$ is the uniform projection on $N+1$ states. The [interval check](scripts/check_wilson_pair_renyi.py) gives
$$
       1.00099<M_{3/2}<1.00101,\qquad
       \chi^2>1,\qquad z(s/2)-1=1 .
$$
The new pair test passes and the earlier second-moment test fails on these data. The earlier clock recovered from (2) in the main note is $6s/7$. No small half-time trace is claimed on the original spatial side. For any fixed $c>0$ use $a=\sqrt{c/N}$ and send $N$ to infinity. The order-$3/2$ moment tends to 1 while $\chi^2\to c$, so this distinction persists for arbitrarily large second moments. These examples need no realization by a Wilson lattice.

To see why an error estimate needs some tail control, take the diagonal model with $N$ equal smaller eigenvalues $a=N^{-7/24}$ of $Q^{s/4}$ and one eigenvalue 1. Then $z(6s/7)-1=1$ while $z(s)-1=N^{-1/6}$. The pair is within $2N^{-1/6}$ of the product of its true marginals in total variation. Independent records with this error can therefore miss a full unit of the target trace. Here $z(s/4)=1+N^{17/24}$ diverges. This example concerns general positive semidefinite transfers with nonnegative kernels. It gives no obstruction particular to the Wilson action.

## 5. An improvement for existing one-link bounds

The same spatial calculation improves an earlier criterion **without imposing a likelihood moment of order greater than one**. On a cube of side $s$ assume $Y_s(s/2)\le L$ with $L$ large. For any fixed
$$
             0<c<2 H_* e^{-3}
$$
it suffices to have
$$
             Y_s(s)\le c\,\frac{(\log L)^2}{L^3}.                  \tag{6}
$$
Use sufficiently fine meshes at fixed $L$, or take $s/L\to\infty$. This is an asymptotic improvement over the [single-size allowance](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry).

Indeed take $\varepsilon=3/(2L)$ and $a_0=4\lfloor s/(4(1+\varepsilon))\rfloor$, so $s/a_0\ge 1+\varepsilon$ and $\lambda=2(1-a_0/s)$ obeys $\lambda L=3+o(1)$. The sides $s$ and $3a_0/2$ are in the required order for large $L$. Interpolate the **excited sum** between $s/2$ and $s$ by Hölder. With $w=\exp(c(\log L)^2/L^3)-1$ this gives
$$
 U_s(a_0)\le w^{1-\lambda} e^{\lambda L}
       \le (c e^3+o(1))\,(\log L)^2/L^3 .
$$
But $v_0$ in (5) is $(2H_*+o(1))(\log L)^2/L^3$ at this $\varepsilon$. Start at $U_s(a_0)<v_0$ and perform the three changes. This direct use of $v_0$ avoids paying for the first binary inversion. The conclusion is again the $.03880$ input on the enlarged cube.

For example take $L=C_*P^2$ in the [level-zero one-link estimate](WILSON_CUBE_CHANNELS.md#1-test-on-the-actual-law) with its assumptions. Denote its sum of squared norms by $\mathcal S(P)$ and its fixed upper density constant by $M_0$. The estimate gives
$$
 1-e^{-Y_s(s)/2}\le (M_0/2)\mathcal S(P)+O(P^{-20}).
$$
Consequently $\mathcal S(P)=o((\log P)^2/P^6)$ suffices. More generally it suffices that the upper limit of $P^6\mathcal S(P)/(\log P)^2$ be strictly below $8H_*e^{-3}/(M_0 C_*^3)$. Use $-2\log(1-x)=2x+O(x^2)$ at zero and $\log L\sim2\log P$. The same improvement applies to the stationary alternative in that note. None of these upper estimates on the slow spectral weight has been proved for the refining law.

## 6. A finite version of the logarithmic gain

Here is an explicit range for §5. At every real $L\ge1000$ and every integer $s\ge100L$ assume
$$
  Y_s(s/2)\le L,\qquad
  \boxed{\quad Y_s(s)\le .010\,(\log L)^2/L^3.\quad}                \tag{7}
$$
Use spectral interpolation at $s/2$ if $s$ is odd. Under the same finite Wilson comparisons the conclusion is
$$
            \gamma(c)\ge .07269935/s\qquad(c_i\ge 3s/2).
$$
One can replace the second assumption in (7) by total variation at most $.0049(\log L)^2/L^3$ between **any two distinct complete cuts** and any product law, by the [unequal-arc affinity bound](WILSON_QUARTER_PAIR_RECORDS.md#3-a-total-variation-test-with-the-optimal-power-of-the-earlier-trace). Indeed $Y_s(s)\le-2\log(1-\mathrm{TV})\le2\mathrm{TV}/(1-\mathrm{TV})$. At $L=1000$ the allowance on $Y_s(s)$ in (7) is over 97 times the [earlier $.0049/L^3$ allowance](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry). Both are sufficient bounds. This comparison says nothing about the actual size of $Y_s(s)$ in the weak-coupling regime.

**Starting clock.** Put $l=\log L$, $\varepsilon=1.5/L$ and choose $a_0$ by rounding down as in §5. Then $l/L\le .007$, $l\ge 6.9$ and $0\le\lambda=2(1-a_0/s)\le3.08/L$. In particular $s/2<a_0<s$ and $3a_0/2\ge s$. Write $y=.010\,l^2/L^3$ and $w=e^y-1$. We have $y\le w\le1.0001y$ since $y<10^{-6}$. Hence
$$
 \lambda(L-\log w)
 \le 3.08(1+(3l+\log 100)/L)<3.17 .
$$
Use $e^{3.17}<24$ and the excited interpolation of §5 to get
$$
    U_s(a_0)\le w\,e^{\lambda(L-\log w)}<.25\,l^2/L^3 .
$$

**Three spatial changes.** Take
$$
 v_0=.25\,l^2/L^3,\quad v_1=.14\,l/L^2,\quad
 v_2=.15/L,\quad v_3=.03880 .
$$
At $0<v<1$ and $t=\log(1/v)$,
$$
 G_{1+\varepsilon}(v)
   \ge \frac{\varepsilon v}{1+v}
                 \left(1+\frac{t}{1+\varepsilon t}\right).           \tag{8}
$$
Indeed $\log(1+v)\ge v/(1+v)$, the log difference between $1+v$ and $1+v^{1+\varepsilon}$ is at least $(v-v^{1+\varepsilon})/(1+v)$, and $1-e^{-x}\ge x/(1+x)$. The right side of (8) at fixed prefactor is increasing in $t$.

For $v_3$ use $t>3.2$ since $e^{3.2}<25$. For $v_2$ use $t\ge l$. For $v_1$ use $t\ge1.9l$ because $.14\,l\le L^{.1}$ by maximizing $l e^{-.1l}$. At $v_2,v_1$ use $1+v\le1.001$, $\varepsilon l\le.0105$ and discard the 1 in parentheses. The necessary three strict comparisons $1.5v_{j-1}<G_{1+\varepsilon}(v_j)$ follow respectively from
$$
 \begin{aligned}
 .15&<\frac{.0388}{1.0388}\left(1+\frac{3.2}{1+.0015\cdot3.2}\right),\\
 .14&<\frac{.15}{1.001(1+.0105)},\\
 .25&<\frac{.14\cdot1.9}{1.001(1+1.9\cdot.0105)} .
 \end{aligned}
$$
Use $\log(1+v)\le v$, the three spatial comparisons in the main note and $.10904903/(3a_0/2)\ge .07269935/s$. The [rational replay](scripts/check_wilson_pair_renyi.py) checks the scalar constants and exponential enclosures.
