# An invariant-sector criterion with polynomial tube lengths

27 December 2026 (New York) · Conditional proof for review · [Translation average](WILSON_TRANSLATION_AFFINITY.md) · [Two lengths](WILSON_TWO_LENGTH_FOLD.md) · [Exchange](WILSON_EXCHANGE_CLOCKS.md) · [Invariant grid](WILSON_INVARIANT_TUBES.md)

## 1. Inputs on one fixed family

Use the real rectangular Wilson limits, compact bounds at all positive ratios, compatible ordinary meshes, positive transfers and momentum comparisons of the linked arguments. A physical width $r$ is fixed, lengths are expressed in its units, and energies are multiplied by $r$. The scaled gap $G_I(s)$ on spatial sizes $(1,1,s)$ is measured from the ordinary Perron level, vacuum removed once, in the simultaneous invariants of the electric center flips, all spatial translations, the three site reflections and exchange of the two equal axes. Use lower limits over the given meshes. Put
$$
   P=1+Y(1/8;1,1,1),\quad L=1+\log Q,\qquad
   Q\ge Q_*,\qquad P\le c_*Q^4/L^5 ,
$$
where $Y$ is the log ordinary thermal trace in Perron units. The threshold $Q_*$ is sufficiently large and $c_*$ sufficiently small. We keep their dependence from the invariant and root potential arguments. Define
$$
 \begin{split}
 B&=2^{\lceil(17/3)\log_2 Q\rceil},\qquad
 \delta=Q^{-13/3},\qquad t=\lceil Q^{13/3}/L^2\rceil,\\
 R&=P(1+\lceil\log_2(BQ)\rceil),\\
 a&=\lceil B+10^8 R/\delta\rceil,\qquad
 A=\lceil32 Q B/\delta\rceil .                                     \tag{1}
 \end{split}
$$
Use the following two inputs:

1. At $(1,1,B)$ and the two clocks $t,2t$, require
$$
       \liminf_{\rm mesh}\left[
       \frac{(\mathbb E_\alpha Z_t(\alpha)^{1/3})^3}{4 B_t}
                          -1+\frac{B_{2t}}{B_t^2}\right]\ge 1/L .   \tag{2}
$$
Here $Z_t(\alpha)$ is the integral averaged over electric center flips and longitudinal translations at the closing, with transverse translation $\alpha$ fixed. $B_t=\mathbb E_\alpha Z_t(\alpha)$ averages the transverse translations too. Use the original lattice and uniform averages as in [the fractional moment proof](WILSON_TRANSLATION_AFFINITY.md).
2. Require $G_I(s)\ge Q$ on the [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$, the seven lengths $B/8,B/4,B/2,B,2B,4B,8B$, and at
$$
                             2a,\ 4a,\ 2A,\ 4A .
$$
The small fraction $\beta$ in the choice of the grid below is an absolute constant. The grid either uses a bracket on the indicated pressure crossing or the longer choice using $P$ alone.

**Consequence.** These inputs imply a uniform positive neutral gap on all sufficiently large even spatial cubes of all sufficiently fine meshes in this extraction, with the ordinary half-period trace bound of [neutral amplification](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md). All direct energy tests are in the single invariant sector defined above. The additional test is one scalar from ordinary translated partitions. Every tested length is $O(Q^{11})$ and there are $O(1+\log Q)$ tested aspects with the crossing, $O(1+P/Q+\log Q)$ without it. In particular (2) replaces the sequence extending to exponential lengths in [the exchange criterion](WILSON_EXCHANGE_CLOCKS.md). It is an additional dynamical hypothesis.

There is also an unproved part for the continuum problem. The physical lower bounds in these tests, including (2), have not been established for a refining Wilson family. To obtain the selected Wightman conclusion one also needs the corresponding [local estimates](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) and [reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md) on the same extraction.

## 2. The long tube and the clock budgets

Let $G_y(s)$ impose only neutrality and zero longitudinal momentum, so it allows arbitrary transverse momentum. The [two-phase estimate](WILSON_TRANSLATION_AFFINITY.md#3-using-the-second-clock) and (2) give
$$
                    G_y(B)\ge 1/(tL)\ge L\delta/2>\delta .           \tag{3}
$$
No estimate for a moving level has to be supplied at any other length. The required budgets of the two-length proof hold with arbitrarily large fixed slack:
$$
           \frac{QB}{R}\to\infty,\qquad
           \frac{Q\delta B^2}{PR}\to\infty,\qquad
           1/\delta\le QB^2.                                      \tag{4}
$$
Indeed $R=O(P L)$, $Q\delta B^2\ge Q^8$ and $P^2 L\le c_*^2 Q^8/L^9$. Also $a=O(Q^{25/3})$ and $A=O(Q^{11})$. These estimates are uniform in the permitted $P$.

We explain how to perform both stages with only **exchange-even** energy tests. Let
$$
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,v)=v h(s)+Y(v;1,1,s).
$$
The planar pressure $p_2$ has been removed and $p_3$ uses the same infinite-volume bulk subtraction. From the [ordinary comparisons](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle), $s h(s)$ is nonnegative and nonincreasing, $h(s)\le P/(4s)$ for $s\ge1/8$, and $Y(B/4;1,1,s)\le8R$ for $B/4\le s\le B$ by the square bound and monotonicity of pressure. The marked comparison gives, for $0\le v<1/2$,
$$
                  G_y((1-v)B)\ge (1-2v)\delta-2v h(B/2) .          \tag{5}
$$
We use rational lengths throughout the comparisons of folded traces.

## 3. Two clock multiples on a short range of lengths

Use a clock $b$ and its double $2b$, and
$$
            s_i=B(1-w+iw/4)\qquad(0\le i\le4),\quad 0<w\le1/4,
$$
with the width $w$ rational. Write $K(c,s)$ for the **untranslated** neutral trace with closing reflection in the long axis, including the planar subtraction. This measurement is used to prove the implication. It differs from (2). Suppose the time reading at $c=b,2b$ has
$$
                |e^{-c h(s_i)}K(c,s_i)-1|\le\epsilon .             \tag{6}
$$
By the [time reading](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) the left side is bounded by $\exp(8R-(c-B/4)G_y(s_i))$, since only longitudinal momentum zero remains at bounded energy.

In the folded reading assume $G_I(2b),G_I(4b)\ge Q$. The estimate of [the exchange argument §3](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level) applies on this equally spaced list. To recall the reasoning, the endpoints are invariant under translations, center flips and coordinate reflections. Separate their two short-axis exchange parities. In the even contribution only the vacuum needs to be retained below $Q/9$. At most one odd level can occur below this threshold by the modulus and two-vector argument applied to the even gap. The odd contribution is at most the even one, since the difference is a kernel pairing of the positive endpoint with its exchanged image. The endpoint coefficients are nonnegative and independent of the length along the fold. For $B/4\le s_*<s_0$, the total discarded contribution in absolute units at $s_i$ is at most
$$
                \exp\{c h(s_*)+8R-(s_i-s_*)Q/20\},                 \tag{7}
$$
using $h(2c)\le Q/90$ and the earlier sum at $s_*$. The estimates allow slack before the mesh limit. They only use the earlier input at $s_*$ as an ordinary upper bound.

Suppose (7) is also at most $\epsilon$. Normalize both clock lists by their respective $e^{c h(s_0)}$. Put $p_i=e^{b(h(s_i)-h(s_0))}$, so $0<p_i\le1$, $p_0=1$. The two lists satisfy
$$
            |p_i-r_i|\le2\epsilon,\qquad |p_i^2-q_i|\le2\epsilon ,
$$
with $r_i=u x^i+v y^i$, $q_i$ another sum of two nonnegative geometric sequences. Here $x=\exp(Bw h(2b)/8)\ge1$, $0\le y\le x$, $u\ge1/3$ from the comparison of parities at $i=0$, $v\le2$ and $x\le2$ for small $\epsilon$. The sign of the first inequality in (6) need not be fixed.

For $H(d)=(d_{i+j})_{0\le i,j\le2}$ the two-node determinant $\det H(q)$ vanishes, while
$$
          \det H(r^2)=2u^3 v^3 x^2 y^2 (x+y)^2(x-y)^6
                              \le3000\epsilon .
$$
This is [the squared Vandermonde calculation](WILSON_EXCHANGE_CLOCKS.md#4-the-three-by-three-determinant), with the same entry bounds independent of the spacing. If $y<1$, $[v y(1-y)]^6\le108\det H(r^2)$, and $r_1-r_4\le3v y(1-y)$. Otherwise $r$ is nondecreasing. Thus $p_1-p_4\le C\epsilon^{1/6}$, $p_1\ge1/4$, and $p_4\ge1/8$ for small $\epsilon$. Since $s h(s)$ is nonincreasing,
$$
       \frac{3w}{4} b h(B)
       \le b[h(s_1)-h(B)]=\log(p_1/p_4)\le C'\epsilon^{1/6}.        \tag{8}
$$
The cost of a very short range is just the factor $1/w$ in the resulting estimate.

## 4. Reaching the vacuum estimate

Use $b=a$, $s_*=B/4$ and a rational $w$ between $w_0$ and $2w_0$, with $w_0=\min(1/16,\delta B/(64P))$. Equation (5) gives $G_y(s_i)\ge\delta/2$ at all five lengths. In (6) both error exponents are at most $8R-5\cdot10^7R$. In (7), $s_i-s_*\ge B/2$ and
$$
        2a h(B/4)+8R \le 4P+2\cdot10^8 PR/(\delta B)+8R=o(QB).
$$
Use $\epsilon=e^{-10^7 R}$ for the two errors by (4). Since $1/w$ is at most polynomial in $Q$ and $R\ge1+\log_2(BQ)$, (8) implies $h(B)\le e^{-10^5 R}$ for large $Q$.

The seven dyadic tests and the [isolation disk and slit estimate](WILSON_TWO_LENGTH_FOLD.md#4-an-intermediate-continuation) now give
$$
                        h(B/2)\le e^{-1000R}\le10^{-8}\delta .       \tag{9}
$$
Those arguments use $QB/P\to\infty$, $\log Q\le R$ and $\log(1/\delta)=O(\log Q)$, all available here. In particular no lower bound on a moving level at $B/2$ is used.

Next take $b=A$, $w=1/4$, $s_*=B/2$. By (5) and (9), $G_y(s_i)\ge\delta/3$. The error exponent for (6) is below $-QB$ and in (7)
$$
         2A h(B/2)+8R\le 66\cdot10^{-8}QB+8R,\qquad
                              s_i-s_*\ge B/4 .
$$
Both estimates therefore hold with $\epsilon=e^{-QB/200}$. By (8),
$$
                          B h(s)\le e^{-QB/2400}\quad(s\ge B).       \tag{10}
$$

For completeness, apply the [invariant grid comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with $g=\beta Q$ for a fixed sufficiently small $\beta<1/2400$. Start at $s=1/4$ if $h(1/4)\le\epsilon_*g$ for the [root potential estimate](WILSON_ROOT_POTENTIAL.md), and at its first crossing otherwise. Equation (10) gives a crossing by $B$ in the latter case. The projected gap $g$ through $11B$ and (10), with $T=gB$, imply $h(1/2)+p_3(1,1,1)\le e^{-cQ}$ as in [the two-length return](WILSON_TWO_LENGTH_FOLD.md#5-second-time-length-and-the-return-to-a-cube). That proof only needs the two clock budgets (4), the vacuum estimate with a fixed positive exponent, and the original bound on $P$.

Transport (3) back to length one with left endpoint $1/2$. This gives $G_y(1)\ge\delta/(2B-1)-h(1/2)\ge\delta/(4B)$. By cubic symmetry and [product compression](WILSON_KLEIN_TUBES.md#4-transport-to-the-unit-cube), the entire neutral space above the vacuum on this cube has gap at least $\delta/(400B)$. Use the clock $v=\lceil10^6 B(P+Q)/\delta\rceil$ on the cube and then [enlarge](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The log of the Perron-normalized neutral trace at clock $v$ on the $2v$ cube is bounded by $e^{-Q}+8v^4 p_3(1,1,1)\le e^{-c' Q}$. Here $v$ is polynomial in $Q$. This last length is part of the deduction, requiring no additional input test. Neutral amplification gives the conclusion.

Equation (2) concerns a fractional moment of translated probabilities. It may be small even when the other grid hypotheses hold. We have no general lower bound meeting (2). In particular this reduction leaves open the uniform positive physical mass of the Wilson extraction.


## 5. Checks of the schedules

The [integer and rational checks](scripts/wilson_polynomial_tubes.py) take $Q=2^{3k}$ at seven choices of $k$ and four pressure budgets each. For bounding the clocks the calculation deliberately allows $P$ up to $\lfloor Q^4/(1+2k)^5\rfloor$, using $1+2k<L$ and $c_*\le1$. This relaxation only tests clock arithmetic. It cannot replace the pressure hypothesis of the root potential argument. The [record](data/wilson_polynomial_tubes.json) gives bit lengths of $P,B,a,A$ and the integer parts of the first two ratios in (4), following $k$ and the budget index. The [finite Lean checks](UnifiedTheory/Audit/WilsonTranslationAffinity.lean) include the short spacing and scalar clock implications.

~~~sh
python3 -B scripts/wilson_polynomial_tubes.py
~~~

