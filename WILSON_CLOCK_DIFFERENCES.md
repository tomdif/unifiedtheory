# Exponential moments of translated differences in one Wilson clock

30 December 2026 (New York) · Proof for review · [Earlier translation estimate](WILSON_SPARSE_RECORD_COMPARISON.md#a-finite-translation-estimate-with-many-marks) · [Application to sign records](WILSON_DYADIC_RECORDS.md) · [Moving groups](WILSON_SEPARATED_INSERTIONS.md) · [Checks](scripts/check_wilson_clock_differences.py) · [Record](data/wilson_clock_differences.json) · [Lean](UnifiedTheory/Audit/WilsonClockDifferences.lean)

## 1. A finite bound

Use any ordinary spatial or time axis $e$ as the clock of the periodic Wilson integral. Write $p$ for its even length, $Q$ for the positive transfer in Perron units, $z(t)=\operatorname{Tr}Q^t$ for $t>0$ and $Z=z(p/2)/z(p)\ge1$. Assume the ordinary trace and strip identities. We use nonnegative kernels for real integral powers of $Q$ and the bound of the absolute kernel of a marked strip by the unmarked power times the supremum of the insertion. Use bounded real gauge-invariant readings to have these identities without boundary gauge choices.

Let $h\ge1$ be an integer and suppose $p\ge 1024h$. Allow a finite list of functions $|F_a|\le1$, each within $h$ clock ticks of its specified layer $u_a$ including all link endpoints. There is no transverse support restriction. Write $\tau_v$ for translation by $v$ ticks along $e$, and
$$
     D_h F=(2F-\tau_h F-\tau_{-h}F)/4.
$$
Divide the clock into consecutive blocks $I$ of lengths $h$ through $2h$. For arbitrary real $c_a$ put $A_I=\sum_{u_a\in I}|c_a|$. Then for a numerical constant $C$,
$$
 \boxed{\displaystyle
       \log\mathbb E\exp\left(\sum_a c_a D_h F_a\right)
                         \le C Z\sum_I A_I^2 .}                    \tag{1}
$$
The bound has no additive constant. In particular, if there are at most $U$ indices per layer, the right side is at most $2C Z h U\sum_a c_a^2$. A fixed larger support multiple of $h$ is allowed by increasing the separation and the constant. Applications use the original bound or such a fixed multiple.

We prove (1) with translations in **one direction**. The number of marks in a product is allowed to grow. The key is to use a separate disk for each occupied block, then to sum paths on a circle. This avoids a cutoff on the degree of the moment expansion.

## 2. Independent displacements in the same trace

For $A_I>0$ combine the functions in its block to
$$
        F_I=A_I^{-1}\sum_{u_a\in I} c_a F_a .
$$
It is bounded by one and fits in an interval of radius $4h$ about the first layer of the block. We may include endpoint padding inside that radius. Color the blocks so that first layers of distinct blocks of one color have periodic distance at least $128h$. A bounded number of colors suffices by greedy coloring, since successive first layers are at least $h$ apart. By Hölder over the colors it suffices to consider one such family. Denote its centers by $u_i$, its functions by $F_i$ and its differences by $X_i=D_h F_i$. Then $|X_i|\le1$ and $\mathbb E X_i=0$ by translation invariance.

For a set $S$ of $m\ge2$ distinct centers of this color let $d_i$ be the distance from $i$ to its nearest other member of $S$. We claim
$$
           \left|\mathbb E\prod_{i\in S}X_i\right|
                  \le Z\,\prod_{i\in S} C_0(h/d_i)^2 .             \tag{2}
$$
Enclose each $F_i$ in a row of width $8h$ with kernel $J_i$ in Perron units. By absolute kernel domination $\|J_i\|_{\rm op}\le1$. In cyclic order let $g_i$ be the gap after this row, and $a_i$ the forward distance to the next center. Thus $g_i=a_i-8h$ with $a_i\ge128h$. Let $\xi_i$ be complex displacements with $|\xi_i|<d_i/8$. The function
$$
       H(\xi)=\frac1{z(p)}
                 \operatorname{Tr}\prod_{i\in S}^{\rm cyclic}
                      \big(J_i Q^{g_i+\xi_{i+1}-\xi_i}\big)         \tag{3}
$$
is the correlation of the translated marks at the required integer displacements. All real parts $v_i$ of the gaps are strictly positive since both neighboring radii are at most $a_i/8$. Their sum $l=p-8hm$ is at least $p/2$ and is independent of the displacements. Use positive spectral powers with zero contribution from the null space. The usual holomorphic functional calculus on the open right half-plane, or finite spectral truncation on compact subdisks followed by the trace bound, gives holomorphy. For the latter justification choose slightly smaller positive gap lengths on a neighborhood of any point with sum still greater than $p/2$. Extract those fixed powers before uniformly approximating the remaining positive-real-part powers in operator norm. Trace Hölder applies to the fixed powers. With the actual real parts the Schatten exponents $l/v_i$ give
$$
          |H(\xi)|\le \frac1{z(p)}\prod_i z(l)^{v_i/l}
                        =z(l)/z(p)\le Z .                          \tag{4}
$$
In particular there is just **one** factor $Z$ for the whole product.

On the real intervals $[-h,h]$ use the Cauchy estimate for two derivatives in each variable, with radii $d_i/16$ around the point of differentiation. They fit since $d_i\ge128h$. The mixed derivative is bounded by $Z\prod_i 2(16/d_i)^2$. Integrating over two intervals of length $h$ in each variable gives the second differences. The divisor four per difference is harmless. This proves (2) without assuming independence between any parts of the Wilson field.

## 3. Summing the products by paths

Here is the combinatorial detail for a finite separated family as above. Set $K_{ij}=(h/\operatorname{dist}(u_i,u_j))^2$ when $i\ne j$ and $K_{ii}=0$. This is symmetric, has entries at most one and row sums bounded by an absolute $K\ge1$, by summing inverse squares separately in both directions.

For nonnegative $b_i\le\delta$ with $K\delta\le1/2$, let $j(i,S)$ be a nearest other member of $S$, breaking ties deterministically. Then
$$
   \sum_{\substack{S\\ |S|\ge2}}\prod_{i\in S} b_i K_{i,j(i,S)}
                           \le \exp\left(2K\sum_i b_i^2\right)-1 .    \tag{5}
$$
Every nearest neighbor is adjacent in the cyclic order on $S$. Forget arrow directions and keep just one copy of a doubled edge. Each connected component is a path or a cycle with at least two vertices. Delete one edge of any cycle with at least three vertices. All deletions can only increase the weight. The resulting vertex-disjoint nonempty collection of paths determines $S$ by its union. Give the paths deterministic orientations.

Enlarge to arbitrary collections by the exponential series on ordered paths, allowing repetitions in the upper bound. Every collection originally retained occurs at least once, since the paths are distinct and all permutations cancel the factorial. For $m\ge2$ vertices, even allowing repeated vertices within a path, the sum of path weights is at most
$$
                   K^{m-1}\delta^{m-2}\sum_i b_i^2 .               \tag{6}
$$
Indeed bound internal vertex factors by $\delta$ and replace the endpoint product by half the sum of its two squares. Sum from the free end using the row or column sum $K$ at each edge. Summing (6) proves (5).

## 4. From products to arbitrary strengths

First take $|t_i|\le\eta\le1$ for the given color family, with $C_0\eta K\le1/2$. Since $|X_i|\le1$,
$$
             e^{t_i X_i}\le 1+t_i X_i+t_i^2
                     =(1+t_i^2)(1+s_i X_i),\qquad
                    s_i=t_i/(1+t_i^2).
$$
The factors are nonnegative. Expand the product of the last factors. The degree-one terms vanish. Apply (2) and (5) with $b_i=C_0|s_i|$. With $B=\sum_i t_i^2$ this proves
$$
     \mathbb E e^{\sum_i t_i X_i}
          \le e^B\left(1+Z(e^{2K C_0^2 B}-1)\right)
          \le \exp\left((1+2ZK C_0^2)B\right).                     \tag{7}
$$
The last inequality follows by convexity of the exponential since $Z\ge1$. Larger coefficients cost at most $\sum_{\rm large}|t_i|\le\eta^{-1}\sum_{\rm large}t_i^2$ in the exponent. This gives (7) with a larger constant at all strengths. Apply Hölder over the bounded number of colors with $t_i$ equal to the color count times the corresponding $A_I$ to obtain (1).

An immediate consequence for an arbitrary message $Y$ about the field, when the layer count bound is $U$, is
$$
     \sum_a\mathbb E\left|\mathbb E[D_h F_a\mid Y]\right|^2
                        \le C Z h U\, I(U_{\rm field};Y) .          \tag{8}
$$
Apply the entropy inequality to the posterior relative to the prior with coefficients proportional to the conditional means, optimize and average. The dependence on the number of readings in a layer is important in the sign application.

## 5. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_clock_differences.py | diff -u data/wilson_clock_differences.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_clock_differences.py --lean
~~~

The path replay covers 3,872 subsets of 32 circles and 144 walk bounds. On small two-state transfers it also checks 48 mixed differences exactly and 96 exponential moments numerically. The short spacings in those examples test the finite translation identities. They are separate from the large separation condition used for (2). Lean checks ten finite deductions here, including the endpoint estimate for a nonnegative matrix with bounded row and column sums. The trace analysis and path decomposition are mathematical arguments for review.
