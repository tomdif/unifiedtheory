# From one neutral cube at side eighteen times the clock to all larger rectangles

29 December 2026 · Analytic proof for review · [Product comparison](WILSON_NEUTRAL_SPECTRUM_PRODUCTS.md) · [Two cuts](WILSON_QUOTIENT_OVERLAP.md) · [Outward arithmetic](scripts/wilson_shifted_neutral_checks.py) · [Linear steps](UnifiedTheory/Audit/WilsonShiftedNeutralBounds.lean)

## 1. Three sufficient inputs for a gap

Let $L=18j$ for an integer $j$. Use the same Wilson coefficient on every shape at a given $j$. On the spatial cube of side $L$ let $Z_a$ be the partition with temporal center twist $a\in\mathbb F_2^3$, $Z=Z_{\mathbf0}$ and $N=\sum_a Z_a/8$. Write $\ell$ for the ordinary Perron value, $z(t)=Z(t)/\ell^t$ and $z_0(t)=N(t)/\ell^t$.

**Claim.** For all sufficiently large $j$, uniformly in the bare coefficient, each of the following alternatives on that one spatial cube suffices.

1. The [same-character excess](WILSON_TWIST_PAIR_DEFICIT.md) satisfies $\sum_a Z_a(j)^2/(8 Z(2j))-1\le1/12$.
2. For $j$ even, the [ordinary opposite cuts](WILSON_QUOTIENT_OVERLAP.md#1-the-criterion) at time period $j$, modulo vertex gauge and the three center flips independently, have joint law within $1/32$ in total variation of the product of their marginals.
3. The two moment bounds are
$$
                  z_0(j)\le 1.5,\qquad z_0(2j)-1\le .34^2.                    \tag{1}
$$

Then for **one** of $D=Z,Z^*$, where $Z^*$ sums the eight magnetic backgrounds at zero electric label,
$$
     U^D_{12j}(L,L,L)=D(12j)/\ell^{12j}-1 < .03150.                           \tag{2}
$$
The same choice of $D$ has, on every spatial rectangle $M$ of sides $M_i\ge L$, the bounds
$$
 \boxed{\begin{split}
       \gamma_D(M)&\ge 1.12028/L,\\
       U_t^D(M)&\le e^{-1.12028\,t/L}
                  \quad(t\ge65536 L,\ M_i\le2t).
 \end{split}}                                                              \tag{3}
$$
The ordinary **neutral** spectrum is contained in either choice. Thus the rate in (3) holds for connected decay of bounded nonwrapping Wilson readings in the stationary vacuum. On a refining family with $d_{\rm phys}$ ticks per physical unit, $L/d_{\rm phys}\le R$, it would give a rate $\ge 1.12028/R$ for that sector, subject to the corresponding limit and reconstruction hypotheses.

The older [aspect 96 argument](WILSON_ASPECT_NINETY_SIX.md) used the first two tests at a wider aspect. The present proof changes the permitted shape and the resulting bounds. None of these tests has been established at bounded physical size along the required weak-coupling family. The onset in $j$ is not explicit.

For the first alternative, [the pair bound (6)](WILSON_SECTOR_PAIR_UPPER.md#3-a-dimension-free-bound-at-a-longer-clock) gives $z_0(j)-1<.34$ and powering gives (1). For the second, [the two-cut estimate (4)](WILSON_QUOTIENT_OVERLAP.md#4-two-clocks-and-six-clocks) and the preceding bound $w<3a^2/2$ there give (1).

## 2. A short transverse power with very little excess

Use the notation and extraction in [the shorter-period argument](WILSON_NEUTRAL_SPECTRUM_PRODUCTS.md#1-the-comparison), with
$$
       p=1/18,\quad H=3/2,\quad B=12,\quad
       t=2/3,\quad d=(t-p)/(1-p)=11/17,\quad a=.34 .
$$
Take the grid value $tL=12j$, divisible by four. In any resulting subsequential limit the excited weights satisfy $\sum_{i>1}\lambda_i^{2p}\le a^2$ by (1). In particular $\sum_{i>1}\lambda_i^d\le a^{18d}$.

Group the list starting just after the vacuum into consecutive pairs. Put $x=\lambda_{2i}^{2p}/a^2$ and $y=\lambda_{2i+1}^{2p}/a^2$ in one pair. The sum of all $x+y$ is at most one. The contribution of each pair to the two sums in the second inequality of [that argument (3)](WILSON_NEUTRAL_SPECTRUM_PRODUCTS.md#1-the-comparison) is
$$
          a^6(x^3+y^3)+2B^{3(1-d)/4} a^{9d}(xy)^{9d/4}.
$$
For $x+y=1$ this is at most $a^6$, since $x^3+y^3=1-3xy$, $0\le xy\le1/4$, $9d/4>1$ and
$$
       2B^{3(1-d)/4} a^{9d-6}(1/4)^{9d/4-1}<2.483<3 .
$$
By scaling it is at most $a^6(x+y)$ for any $x+y\le1$. In particular the negative shift contribution and the rotated excited trace use the **same** second moment. We obtain
$$
      \sqrt{c_1(t)}\le1+a^6,\qquad
      4(A(1,t)-1)\le4[(1+a^6)^2-1+B^{2(1-d)}a^{18d}]<.01245=:E .               \tag{4}
$$

Now use the quarter-weight list $b_i(1)$ of [identity (7)](WILSON_NEUTRAL_SPECTRUM_PRODUCTS.md#3-limits-on-intersecting-half-planes). Its first entry may be chosen to be the ordinary vacuum, with value one. All entries are at most one. The remaining entries, still sorted, have sum $3+\epsilon$ with $0\le\epsilon\le4a^{18}$ by (1). Put $x_i=3b_{i+1}(1)/(3+\epsilon)$ and $T=\sum_{i>3}x_i$. Then
$$
          \sum_i x_i=3,\qquad \sum_i(x_i^t-x_i)\le E .
$$
Here the rescaling decreases every $t$-power, and the sum of all $b_i(1)^t$ is $4A(1,t)$. First $T\le 3E$, since $x^t-x\ge(1-t)x(1-x)$ and $\sum_i x_i^2\le\sum_{i=1}^3 x_i$. For the latter inequality maximize the dot product against $x$ over lists between zero and one with sum three. Thus each leading $x_i$ is at least $1-T$. On the first three terms keep the same estimate and on the remainder use the power of their sum. This gives
$$
         T^{2/3}-T+(1-T)T/3\le E,\qquad T<.00157 .                           \tag{5}
$$
The left side increases on $[0,3E]$ and exceeds $E$ at $.00157$. The unscaled sum of $t$-powers **beyond the vacuum and the three leaders** is therefore bounded by
$$
        K=E+\tfrac23(.00157)(1-.00157)^{-1/3} .                              \tag{6}
$$
Indeed $4A(1,t)\le4+E$, and the first three nonvacuum entries lose at most $t(1-T)^{t-1}T$ in taking their powers relative to three ones. The checks give $a^{12}+7K/3<.03150$.

## 3. Selecting the trace at the shorter time

In the reading with $y$ as time the spatial sides are all $L$. Write $P,u,v,w$ for the normalized weights per ordinary electric character of Hamming weight zero through three at any fixed clock on this cube. By [the character comparison](WILSON_NEUTRAL_DISC.md#7-selecting-the-symmetric-trace) one has
$$
              w\le u,\qquad v\le u,\qquad v\ge 2u-P .
$$
In detail the temporal star weights $P+u-v-w,\ P-u-v+w,\ P-3u+3v-w$ decrease and are nonnegative, since erasing a leaf increases a twist integral. This uses spatial permutation symmetry and holds at either clock in this section. No time-space permutation of unequal lengths is made in comparing star weights.

The ordinary characters with even $x$ bit other than the neutral one are two of weight one and one of weight two. Their terms all occur in the quarter-weight list before division by four. At clock $L$, if any of these characters has a leader among the three in (5), $u\ge1-T$ and $v\ge1-2T-a^{18}>(1+\epsilon/3)T$. Each of the three characters must therefore have one of the three leaders. This proves a dichotomy with labels that can be retained at time $tL$ because taking a positive power preserves the list.

**No such character has a leader.** At time $tL$, $2u+v\le K$. Since $v,w\le u$,
$$
             3u+3v+w\le (7/3)(2u+v)\le7K/3 .
$$
Adding the neutral excited sum $\le a^{12}$ proves (2) in the limit with the ordinary trace.

**All three have leaders.** Now the other entries include every magnetic summand in that list. At time $tL$ put $a_1,a_2,a_3$ for one normalized zero-electric weight per magnetic label of weight one through three. Let $b$ be the weight with a single magnetic bit and electric label equal to that bit. All four values are nonnegative. The transverse list has magnetic and electric labels with $x$ bits both zero, so
$$
                  2a_1+a_2+2b\le K .
$$
In fact $a_2,a_3\le a_1+b$. In each temporal Fourier average defining $a_2$ or $a_3$, erase all signs at a spatial vertex $i$ leaving one static edge opposite $i$. For two incident static edges choose a leaf, for three choose any vertex. This bounds the original integral above by the one with this remaining edge and with the temporal bit at $i$ omitted. Averaging the remaining two temporal bits retains exactly electric zero and electric unit $i$ on that magnetic background, giving $a_1+b$. The argument uses the [four transfer directions](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes) on the same rectangle. Hence
$$
         3a_1+3a_2+a_3\le (7/3)(2a_1+a_2+2b)\le 7K/3
$$
because $2a_2+3a_3\le5a_1+5b$. Adding the neutral excited sum proves (2) in the limit with $Z^*$.

All selected sector sums used here can be extracted at $tL$, including any magnetic ones outside the transverse list by $Z^*\le8Z$ and $Z(tL)/\ell^{tL}\le 8 z_0(tL)$. The transverse labels themselves have no lost mass at $t$, by (6) of the product proof at exponent $p<t$. If there were arbitrarily large $j$ violating (2) for both choices, take such a sequence and this extraction. The two limiting lower bounds $.03150$ contradict the strict alternatives just proved. This gives (2) on the original finite lattices for all sufficiently large $j$.

## 4. Amplification and checks

Apply the [half-period table](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) at side $L$ and clock $12j$, ratio $3/2$. The [cochain proof](WILSON_MAGNETIC_SHIFT.md) supplies the same table for $Z^*$. At seed $.03150$ the recorded lower bound times the original side is $1.12028453$, giving (3) after rounding down. Both tests on the ordinary law thus have the same conclusion even if the useful symmetric trace is magnetic. The proof does not yield an ordinary electric gap in that case.

~~~sh
python3 -B scripts/wilson_shifted_neutral_checks.py
python3 -B scripts/wilson_neutral_product_models.py
python3 -B scripts/wilson_half_shift_steps.py
~~~

The [arithmetic](data/wilson_shifted_neutral_checks.json) and [models](data/wilson_neutral_product_models.json) check numerical comparisons and finite identities. The analytic continuation, compact extraction and the Wilson inputs at a physical size remain outside these checks.
