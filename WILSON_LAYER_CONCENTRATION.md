# Concentration of a spatial average with a growing observation radius

31 December 2026 (New York) · Conditional proof for review · [Translations](WILSON_SEPARATED_INSERTIONS.md) · [Earlier fixed-period argument](WILSON_LOOP_CONCENTRATION.md) · [Application](WILSON_SEAM_FLUCTUATIONS.md) · [Checks](scripts/check_wilson_layer_concentration.py) · [Record](data/wilson_layer_concentration.json) · [Lean](UnifiedTheory/Audit/WilsonLayerConcentration.lean)

## 1. The estimate and the extra input

Use the periods, single coefficient, strip identities and central pressure hypothesis of [the translation estimate](WILSON_SEPARATED_INSERTIONS.md#1-what-the-estimate-controls). On the actual fixed reference cube of even side $n_0$, use the following quantitative opposite-slab comparison, with constants allowed to depend on the fixed reference,
$$
    P_{\rm ind}(E)\le \exp[C(1+t)^{1.02}] P_{\rm joint}(E)+e^{-t},
                        \qquad t\ge1.                            \tag{1}
$$
Here $E$ is any event on two regions contained in opposite time slabs of half-width $n_0/32$. The independent law uses their true marginals. This is the [S1 hypothesis with $\epsilon=.02$](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md), including its history and sampling requirements. The earlier qualitative no-splitting assertion does not by itself give (1).

Let $F$ be any real gauge-invariant reading supported in a box of radius $O(N^{.190})$ in ticks, with sup norm at most $N^2/4$. Let $p$ be the largest even integer at most $N^{.028}$. Assume only on the reference that $\|F\|_p\le N^{.028+o(1)}$. Over a spatial cube of side $N/16$ average the translates of $F$ at time $j$, with no change of their orientation. Write $C_j$ for this average. There is a deterministic center $c_N$ such that
$$
  \boxed{\Pr\{|C_0-c_N|>N^{-.040}\}\le \exp(-c N^{.027})}             \tag{2}
$$
both on the reference and on the ordinary torus of time $N$ and spatial periods $2N$. Here $c>0$ can depend on the reference. On the latter torus we may average over the whole spatial layer by tiling, with a change of $c$. If we use the expectation on that torus as center the threshold can be doubled for large $N$.

There are two parts. High temporal differences are small in high moments by moving one distinguished reading. Time reflection and a signed power then give the first difference we need. These steps precede (1), which enters only to remove a possible random constant in time.

## 2. High moments of a filtered average

Use $H$ an integer comparable to $N^{.190}$ larger than ten times the support radius plus ten. First take $G$ supported within $2H$ of its center, with $\|G\|_\infty\le N^2,\ \|G\|_p\le N^{.028+o(1)}$ on the reference. Use the average $A$ and the difference $P=1-A$ of [formula (7)](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials) with stride $8H$, $D$ the nearest positive odd integer to $N^{.031}$ and $q=200000p$. The support radius of $PG$ is $O(N^{.249})$. Its sup norm can exceed $N^2$ by a logarithm if the original bound is attained. When using the translation estimate, expand the filters of the other marks first at total absolute coefficient cost $(C\log N)^p$. Alternatively scale all filtered marks down by this same logarithmic factor per mark. For the unfiltered norms use translation invariance.

Let $M=(N/16)^3$ and $\overline G$ denote the spatial average on those $M$ sites. In the expansion of $\mathbb E|P\overline G|^p$ use the graph on the $p$ labeled positions joining those at spatial distance at most $R=2\lceil N^{.370}\rceil$, including coincidences between distinct labels. A tuple with an isolated position has expected product at most $N^{-19p}$ in absolute value by [the separation estimate (3)](WILSON_SEPARATED_INSERTIONS.md#1-what-the-estimate-controls) at
$$
           (a,h,v,u,r)=(.028,.249,.280,.339,.370).
$$
The expansion of the other filters moves centers by $o(R)$ and leaves the spatial coordinates unchanged. The normalized sum of all such contributions has the same upper bound.

If there is no isolated position, each component has at least two vertices. Choose one rooted spanning tree per component. The parent lists, with root indicated by itself, have at most $p^p$ possibilities. For $l\le p/2$ roots, choose $M^l$ root locations and bound the child choices by $(C R^3)^{p-l}$. Dividing by $M^p$ gives at most $p^p(C R^3/M)^{p/2}$ for the fraction of all the tuples without an isolated position. Apply Hölder with exponent $p$ to their products. Thus
$$
    \|P\overline G\|_p
          \le N^{-19}+Cp(R^3/M)^{1/2}\log(2q)\|G\|_p
          \le N^{-.889+o(1)}.                                     \tag{3}
$$
The exponent is $2(.028)-(3/2)(1-.370)=-.889$. On an unrestricted product the high moment of each factor, rather than its sup norm, is essential.

## 3. Recovering a first difference by reflection

Suppose $G$ is odd under time reflection about its central time. Put $Y=\overline G$, $Y'=\tau_{8H}Y$, and $\psi(x)=\operatorname{sgn}(x)|x|^{p/2}$. The supports fit on opposite sides of the reflection about time $4H$, including the other wall of the periodic reflection. Reflection of $\psi(Y)$ gives $-\psi(Y')$. Hence reflection positivity gives $\mathbb E\psi(Y)\psi(Y')\le0$. Equivalently, the marked operator on a symmetric strip containing $\psi(Y)$ is skew-adjoint, so the trace with two such operators and positive free powers is nonpositive. By translation and Hölder,
$$
  \sqrt2\,\|Y\|_p^{p/2}
     \le \|\psi(Y)-\psi(Y')\|_2
     \le p\|Y-Y'\|_p\|Y\|_p^{p/2-1}.                              \tag{4}
$$
Use the mean value bound with the sum of the two absolute $(p/2-1)$st powers. When $\|Y\|_p=0$ there is nothing to prove. Otherwise use (4) on $Y=PY+AY$ and the coefficient variation in [formula (8)](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials):
$$
      \|Y\|_p\le 2p\|PY\|_p+C p\log(2q)D^{-1}\|Y\|_p .
$$
The last coefficient tends to zero. This proves $\|\overline G\|_p\le N^{-.861+o(1)}$ for odd $G$.

For an arbitrary $F$, decompose it into its even and odd parts about time zero. The difference $\tau_H F_{\rm even}-\tau_{-H} F_{\rm even}$ is odd, and the two terms of the odd part can be bounded individually before translating. All these readings fit §2 by the choices of $H$ and the sup norm. We obtain
$$
             \|C_{2H}-C_0\|_p\le N^{-.861+o(1)}.                  \tag{5}
$$
Choose $l$ the nearest multiple of $2H$ to $n_0/2$. The number of increments is $O_{\rm ref}(N^{.810})$. The triangle inequality therefore gives
$$
       \|C_l-C_0\|_p\le N^{-.051+o(1)},\qquad
       \Pr\{|C_l-C_0|>N^{-.040}\}
                      \le \exp[-cN^{.028}\log N] .                 \tag{6}
$$
No independence of increments is assumed.

## 4. From motion to concentration

The two supports in (6) fit the opposite slabs of (1) because $H=o(n_0)$. Put $t=N^{.027}$. The exponent $.027(1.02)=.02754$ is below $.028$, so the same event has probability at most $2 e^{-N^{.027}}$ for two independent copies. Take $c_N$ a median of $C_0$ on the reference. If the first copy exceeds the median by more than the threshold, the second is at or below the median with probability at least $1/2$, and conversely for the lower tail. Thus the probability in (2) on the reference is at most $4 e^{-N^{.027}}$.

Transfer this single-box event to the test rectangle by [the strip comparison (12)](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). Its projection on each axis fits inside width $N/16+O(N^{.190})<N/4$. Change periods by bounded ratios in a bounded number of steps at fixed reference. At each step the bound is a fixed constant times the square root of the previous bound. This preserves (2) with another $c$. A union over $32^3$ spatial boxes gives the whole layer. Integrating the tail with the sup bound then permits recentering at the expectation as claimed.

## 5. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_layer_concentration.py | diff -u data/wilson_layer_concentration.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_layer_concentration.py --lean
~~~

The finite checks cover the count by rooted trees, the odd signed powers on reversible rings, the absorption step and the exponent margins. They do not verify the input (1) for the Wilson history.
