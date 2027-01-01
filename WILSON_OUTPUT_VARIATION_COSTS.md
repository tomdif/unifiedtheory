# Transporting local variation of readings through every prefix

27 December 2026 · Proof for review · [Exterior errors](WILSON_LOCAL_READING_ERRORS.md) · [Exchange on tiles](WILSON_FIXED_RANGE_EXCHANGE.md) · [Energy application](WILSON_DETERMINISTIC_TEST_REGIONS.md)

## 1. Result

Use the [directly sampled Wilson stack](WILSON_AVERAGED_STACK.md#1-statement) with fine periods divisible by $N=2^s$, either pin precision, and $b\ge P$ a sufficiently large polynomial in $N$. Put $H_i(U^i)=\mathbb E[f(U^0)\mid U^i]$, where $f$ is gauge invariant. Measure distances at any level $i$ **in units of level $s$**. Let $d^{(q)}_{i;x,r}(h)$ denote the $L^q(\mu_i)$ distance of $h$ to the gauge-invariant functions of all links of that level assigned to cells outside the radius-$r$ ball at $x$. Thus [local variation (1)](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation) is $\mathcal V_{i,P}^{(4)}(h)$ with the notation
$$
        \mathcal V_{i,P}^{(q)}(h)=
                  \sum_x\sum_{r\ge0} e^{-r/P} d^{(q)}_{i;x,r}(h)^2.
$$

For any prescribed polynomial $P_1\ge1$, and $1\le q<q'<\infty$ fixed, one has with a polynomial $P$ depending also on these choices
$$
   \boxed{\displaystyle
     \sum_{i=0}^s\mathcal V_{i,P_1}^{(q)}(H_i)
                       \le P\,\mathcal V_{0,P}^{(q')}(f) .}          \tag{1}
$$
In particular the pair $q=4$, $q'=8$ is enough at **every** intermediate position. The exponent loss is used just once for the whole range. No factor depending on $b$ or on the periods occurs in (1).

## 2. A single coupling outside a changing region

Fix $i\ge1$ and take two level-$i$ fields $V,V'$ with their correct individual marginals, agreeing off $B(x,r)$ of level-$s$ cells. They may be dependent. There is a coupling of their conditional lower fields in the simultaneous section, each with its correct conditional law given the two outputs, such that they agree in level zero off $B(x,r+p(K+1))$, where $p$ is a positive integer bounded by a polynomial in $N$ and
$$
           \Pr(K=k)\le P(1+r)^4 e^{-c k},\qquad k\ge0.              \tag{2}
$$
Probabilities include the output pair. This is a version of [the different-data exchange](WILSON_UNRESTRICTED_EXCHANGE.md#4-conditional-laws-with-different-data) with the fixed-range polynomial and the exchange performed on **all** permitted exterior components.

Indeed at fixed $V,V'$ start with independent posterior copies. Use the [density decomposition (6)](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density) at the degree in [the fixed-range construction](WILSON_STACK_ENERGY_MOMENTS.md#2-fixing-the-range-independently-of-the-bare-coefficient) for this prefix. The grouping radius $l$ in level-$i$ units covers both transformed coordinates and dependence on data, including the linear terms. The two changes of variables are each made with their own data. Only the determinants can be nonlocal constants, and these remain unchanged. The size of one final cell in level-$i$ units is at most $N$ on each axis.

Freeze the tiles meeting the $4l$-enlargement of the possibly changed region, enlarging $l$ by a fixed constant if needed. Keep every factor that may have differing data unchanged, since it reads variables only on frozen tiles. On all other grouped factors use the [fixed-range graph §2](WILSON_FIXED_RANGE_EXCHANGE.md#2-exchange-on-tiles) with common data. In this construction the smallness flags on free variables are the tests on $Z$, so the union flags are invariant under whole-tile swaps. Flags originating from data stay fixed. The product of the two linear and Gaussian factors is invariant at unfrozen variables. A common open or forced factor is preserved by a whole swap of its ball and a common closed factor is constant. Thus swapping all components avoiding frozen tiles is an involution preserving the augmented law, including at fixed output pair.

Keep the first sample from **before** this swap and the second from **after** it. They now coincide in $Z$ off the components touching frozen tiles. Take $K$ the maximum size of such a component, zero if none. In counting these sizes there are no forced connections inside the changed region simply because it is frozen. Count components in the graph using only common factors. The [component proof §3](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability) applies to it since the additional openings have the same uniform upper bounds and each copy has the correct unconditioned marginal for all flag inequalities. Frozen tiles themselves need no flag. The bound for one prescribed connected set uses the same $A_0$ for $k\ge2$, and the counts of such sets per tile are unchanged. There are at most $P(1+r)^4$ frozen tiles. Union bounding proves (2), also for $k=0,1$ after enlarging $P$. Each component of size $k$ has diameter at most $C l k$ in prefix units. The raw links are recovered locally from $Z$ and the corresponding data. The section has the same tree entries in both copies. Taking the integer $p$ large enough to cover these enlargements proves the coupling assertion, including on short periods.

## 3. Applying the coupling to a conditional expectation

Take $V,V'$ conditionally independent inside the ball given the same exterior. Their own mean predictor from the exterior is gauge invariant in the averaged version, since the observation and original law are gauge covariant and $f$ is invariant. Conditional Jensen gives
$$
      d^{(q)}_{i;x,r}(H_i)\le\|H_i(V)-H_i(V')\|_q
                               \le\|f(U)-f(U')\|_q ,
$$
where $U,U'$ are the coupled original levels of §2. Conditional expectations of the readings are unchanged by evaluation in the simultaneous section. For $K=k$ subtract a common exterior approximant to $f$ outside $B(x,r+p(k+1))$. Hölder on that event and the true individual marginals of gauge-invariant readings give
$$
 d^{(q)}_{i;x,r}(H_i)
     \le 2\sum_{k\ge0}\Pr(K=k)^{1/q-1/q'}
                       d^{(q')}_{0;x,r+p(k+1)}(f).                  \tag{3}
$$
This argument never averages a conditional error against an unconditioned estimate at a randomly selected center.

Square (3) by Cauchy using (2). After multiplication by $e^{-r/P_1}$ the result is bounded by
$$
              P_2\sum_{k\ge0} e^{-r/(2P_1)-c'k}
                                      d^{(q')}_{0;x,r+p(k+1)}(f)^2.
$$
The polynomial in $1+r$ is absorbed using half the first exponential. Choose $P_3$ so $(r+p(k+1))/P_3\le r/(4P_1)+c'k/2+C$. Summation of the remaining exponential over $r,k$ costs at most a polynomial. Sum over $x$ and $i$, using norm monotonicity for $i=0$, to prove (1).

If the level-$i$ variation is measured in level-$i$ cells, or in any intermediate coarser units through $s$, (1) still holds after a polynomial increase. Map the center to its level-$s$ cell, enlarge the radius in level-$s$ units to $r+1$ by flooring, and count at most $N^4$ preimages. Enlarging a ball can only increase the distance in the definition. This observation is useful when applying (1) to one step at a time.
