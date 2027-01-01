# Alternating conditional moments on the two open Wilson slices

25 December 2026 AST · Proof for review · [Middle slice](WILSON_MIDDLE_SLICE.md#4-a-normalized-replacement-on-a-finite-seed) · [Gemini Route A, Hunt 1D](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1D_NORMALIZED_TWO_TICK_OMEGA_STAR.md) · [Gemini Route C, Hunt 3G checks](mass_gap_swarm_20261221/route_c_crossover/verify_mech3g.py) · [Interval replay](scripts/wilson_alternating_links.py) · [Walk replay](scripts/wilson_recent_returns.cpp) · [Numbers](data/wilson_alternating_links.json)

## 1. Scope of the improvement

In the ordinary isotropic $SU(2)$ problem consider the open two-slice law with one temporal slab. We obtain an exponentially summable bound on the weights of **all single closed nonbacktracking walks**, including intersections, in a comparison for $\operatorname{Tr}H^2/Z_2$. The rate on even tori is independent of the volume. Here $w$ pays per step before the repeat discount, $h$ bounds the growth after that discount and before paying $w$. The rate is the upper bound for $wh$. The results apply on $0\le b\le B$.

| Spatial torus | $B$ | $w$ up | $h$ up | rate up |
|---|---:|---:|---:|---:|
| All sides even, each $\ge4$ | 1.055 | .20355 | 4.899331028 | .997259 |
| $5^3$ | 1.020 | .20529 | 4.860369309 | .997786 |
| $4^3$ | 1.073 | .20770 | 4.809326891 | .998898 |

The four-color choice also appears in Route C's Hunt 3G. At even sizes its uniform-field bound gives $u(b)\sqrt{u(5b)}$, with $u=I_2/I_1$. We use the response of both color classes to one another, and a separate pair of independent sets on the odd box. We work directly with the weighted return operator. The number $4.68404$ used for the self-avoiding walk in that script is close to [Clisby's numerical estimate](https://arxiv.org/abs/1302.2106). Inserting it in an interval product would require a proof of an appropriate one-sided bound. [Route C's completed §2.3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3G_DYNAMIC_H2_SLAB_AND_2STEP_EXTERIOR.md) also gives a separate integer upper bound $4.8075$ by a shorter memory calculation for self-avoiding walks. The comparison here uses no estimate of that connective constant.

Write $P$ for the open law, $\mu$ for one spatial Wilson probability, and $X,Y$ for its two copies joined by one slab. In the [middle-slice units](WILSON_MIDDLE_SLICE.md) set
$$
 D(X,Y)=\sum_{k,a} d_k\Psi_{k,a}(X)\Psi_{k,a}(Y),
 \quad d_k=\prod_e c_{k_e}(b),\qquad c_j(r)=I_{j+1}(r)/I_1(r).
$$
Use a real gauge-invariant Haar orthonormal basis, with $k$ the vector of nonnegative integer degrees, $a$ the multiplicity label. Then $P=D\mu^{\otimes 2}/Z_2$ and
$$
 \frac{\operatorname{Tr}H^2}{Z_2}
    =\mathbb E_P D
    =\sum_k W_k,\qquad W_k=d_k\sum_a \mathbb E_P\Psi_{k,a}(X)\Psi_{k,a}(Y)
    \ \ge 0.                                                    \tag{1}
$$
The sign is by expanding the first $D$ in the joint density and integrating squares of magnetic matrix elements. The $k=0$ term is 1. We can gauge-fix every temporal link of this single open slab to identity without changing the expectations in (1). Each spatial link then sees its four magnetic faces and a coupling to the same link in the other layer.

A bound on the long walks alone is insufficient for a mass gap. On $5^3$ one sufficient criterion from the middle-slice comparison is
$$
 \frac{\sum_k W_k}{t_2}-1\ \le\ .05176,\qquad t_2=Z_4/Z_2^2.      \tag{2}
$$
Indeed the left side is $\operatorname{Tr} C_2/t_2$, whose square dominates $U(4)$. In (2) it matters how closely $\sum W_k$ matches the vacuum term $t_2$. The upper bound below loses too much on short loops and on many disjoint loops to settle (2).

## 2. Two independent sets with a controlled interaction graph

Select disjoint sets $I,J$ of spatial links, with at most one of each on each magnetic face. Use the classes
$$
   A=I_X\cup J_Y,\qquad C=J_X\cup I_Y .
$$
Each class is conditionally independent given its complement. Given all links outside the two classes, the remaining interactions crossing between the classes are of the form $b\,x_i\cdot O_{ij}x_j$ with $O_{ij}$ orthogonal on the unit quaternions. The remaining single-link fields are sums of $5-r_i$ fixed unit vectors times $b$, where $r_i$ is the number of neighbors in the opposite class. Each neighbor appears once since distinct cofacial links share only one face, and the temporal interaction is separate. In particular conditionally on the complement of its class, spin $i$ has field $b H_i$ with
$$
 H_i=z_i+\sum_{j\sim i} O_{ij} x_j,\qquad |z_i|\le5-r_i,\qquad
 m_i=u(b|H_i|).
$$
Its mean has length $m_i$. Its degree-$k$ representation matrix has expectation $c_k(b|H_i|)$ times the same representation of the field direction by the central character integral. At zero field the direction is arbitrary.

For even periods color the positive link in direction $i$ at $x$ by the bitwise XOR of $a_i$ and the $w_{ij}$ with $x_j$ odd, where
$$
 a=(0,2,3),\qquad (w_{ij})=
 \begin{pmatrix}0&1&2\\1&0&3\\2&3&0\end{pmatrix}.
$$
Every square sees all four colors, as can be checked on the eight parity classes. Take two different colors as $I,J$. Then $r_i=5$ throughout. Each link is selected on exactly one of the two layers with probability $1/2$ under a uniform ordered choice of colors.

On $5^3$ use the sets LEFT and RIGHT in the [verifier](scripts/wilson_alternating_links.py). Each has size 78. For indices in $A$ the counts of $r=3,4,5$ are $16,60,80$ and the other class has the same graph under time reversal. We use the uniform spatial isometries generated by translations and permutations of axes. Every link is equally likely to see each selection type.

## 3. A joint radial bound without a product-law assumption

Fix the exterior of $A\cup C$ arbitrarily throughout this section. Use the following constants on both sides, chosen by the degree $r_i$ and the spatial case. All decimals used in the checks are rationals.

| $B$ | $r$ | $v$ | $Y$ | $d$ |
|---|---:|---:|---:|---:|
|1.055|5|.649|13.425|.01444|
|1.020|3|.689|17.955|.01060|
|1.020|4|.665|15.771|.01224|
|1.020|5|.644|13.860|.01400|
|1.073|5|.656|13.607|.01422|

Write $a_i=5-r_i$ in this section. Put
$$
 s_i=a_i+\sum_{j\sim i}v_j,\quad
 X_i=s_i^2+\sum_{j\sim i}(1-v_j^2),\quad L_{ij}=s_i/v_j-1\quad(j\sim i).
$$
The finite checks give $X_i\le Y_i$, $L_{ij}\ge0$ and
$$
       \max_j\sum_{i\sim j}L_{ij}/Y_i < 2,\qquad
       \max_j\sum_{i\sim j}d_i L_{ij} < 1/3.                       \tag{3}
$$
Condition on the class of $i$ and integrate the opposite class, using the notation $\mathbb E_{\rm opp}$. Each $m_j$ on the opposite class is then fixed and their spins are independent. Expanding the square gives
$$
 \mathbb E_{\rm opp}|H_i|^2
 \le (a_i+\sum_{j\sim i}m_j)^2+\sum_{j\sim i}(1-m_j^2)
 \le Y_i+\sum_{j\sim i} L_{ij}(m_j^2-v_j^2).                       \tag{4}
$$
The second bound uses weighted Cauchy with weights $a_i,v_j$, omitting a zero fixed term. Write $R_i=m_i^2-v_i^2$. We claim that on **either** class $T$,
$$
             \mathbb E\exp\big(\sum_{i\in T}p_i R_i\big)\le1
                      \quad (0\le p_i\le2/5).                     \tag{5}
$$


The scalar checks for the displayed rows give
$$
 e^{2(u(B\sqrt x)^2-v_i^2)}\le1+2d_i(x-Y_i)
       \quad(0\le x\le25).                                         \tag{6}
$$
By monotonicity the bound holds for $b\le B$. Use convexity in the exponent multiplier between 0 and 2, then (4) and $1+y\le e^y$, to get
$$
     \mathbb E_{\rm opp} e^{5p_iR_i}
       \le \exp\big(5p_i d_i\sum_{j\sim i}L_{ij}R_j\big).
$$
Conditionally each opposite spin enters at most five of the factors. Thus the expectation of their product is at most the product of their fifth norms. This version of generalized Hölder follows by integrating one independent variable at a time, using factors 1 to fill unused places in the five-factor inequality. After taking the conditional fifth powers, the remaining variables still enter at most five factors each. This bounds the left side of (5) by the same expression on the opposite class, with weights
$$
                p'_j=\sum_{i\sim j}p_i d_i L_{ij}.
$$
By (3) the largest weight decreases by a factor at least three. Repeating this argument with the original conditional law, and passing to the limit on the finite graph using $|R_i|\le1$, proves (5). In particular no approximation involving an infinite product of conditional distributions is needed.

Set $\kappa=.00781$ and $Q_i=(\kappa B^2Y_i)^{1/5}$. For $0\le t\le5.365$ the scalar checks give
$$
 u(t)^5\le \kappa t^2,\qquad
 c_k(t)\le u(t)\,(.62)^{k-1}\quad(k\ge1),\qquad .62<Q_i<1.
$$
For any $S\subset T$, condition and apply the fifth norm inequality to the product over $S$. By (4) a single conditional fifth moment satisfies
$$
 \mathbb E_{\rm opp} m_i^5
     \le Q_i^5\exp\big(\sum_{j\sim i}L_{ij}R_j/Y_i\big).
$$
Now use (5) with $p_j=\sum_{i\in S,i\sim j}L_{ij}/(5Y_i)$, allowed by (3). This proves the bound needed for **arbitrary multiplicities**,
$$
 \boxed{\displaystyle
  \mathbb E\prod_{i\in T}c_{k_i}(b|H_i|)
            \le\prod_{i\in T}Q_i^{k_i}.}                           \tag{7}
$$
Here $S=\{i\in T:k_i>0\}$. The interaction between the classes was retained in the proof even for a very small $S$.

## 4. Passing from the two slices to walks

Condition on everything except $A$ in (1). The spin matrix elements at all selected links can be replaced by those of the field directions and a common multiplier $\prod_{i\in A}c_{k_i}(b|H_i|)$. Link degrees at matching spatial positions are the same in both features. Apply Cauchy over $a$ at the two resulting configurations and use (7). With $N=\sum_e k_e$ and $M_k=\sup_x\sum_a|\Psi_{k,a}(x)|^2$ this gives
$$
             W_k\le d_k M_k\prod_{i\in A}Q_i^{k_i}.
$$
This holds for every choice of the two classes. Take the geometric mean of the right sides over the choices of §2. The result is $d_k M_k(w/u(B))^N$ with
$$
 w=u(B)
   \begin{cases}
     \sqrt{Q_5},&\text{even periods with the regular coloring},\\
     Q_3^{16/375}Q_4^{60/375}Q_5^{80/375},&5^3 .
   \end{cases}                                                      \tag{8}
$$
Subscripts on $Q$ in (8) denote degrees. All statements at $b=0$ can also be read directly with the nonconstant features having zero coefficient.

For clarity, use the [vertex projection and strand count](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#2-vertex-integrals-and-a-positive-bound). At a vertex with $2m_v$ strand ends the Haar pairing factor is $1/(m_v+1)!$. Pairing two ends of the same incident link gives zero in its symmetric power. Every surviving pairing $\pi$ produces a collection of cyclically nonbacktracking words. Jensen on the edge symmetrizers followed by $|\chi_1|\le2$ gives
$$
 M_k\le\frac{\prod_e(k_e+1)}{\prod_v (m_v+1)!}
                     \sum_{\pi} 4^{\#\text{words in }\pi}.
$$
To use the [repeat discount](WILSON_VISIT_BOUND.md#2-positive-loop-weights) with $\rho=.683$, take $q^2=1.024$. At degree 2 the edge price $6c_2(b)/(2u(b))^2$ is at most $q^2$. For degree $k\ge3$ the price $(k+1)!c_k(b)/(2u(b))^k$ is bounded by $(b/(4u(b)))^k\le1.05^k$. Allocate the square root of the price to each endpoint. The vertex factors $2^m/(m+1)!$ then obey the following bounds.
* At $m=1$ the factor remains 1. At $m=2$ there are at most two doubled incident links, and the result is bounded by $2q^2/3\le\rho$.
* At $m\ge3$ the upper bound $1.05^m\,2^m/(m+1)!$ is at most $(2/3)^{m-1}$ by the initial and ratio tests. Each incident multiplicity is at most $m$.

The total price is bounded by $w^N\prod_e 1/k_e!$ times $4$ per word times $\rho^{N-\#\text{distinct visited sites}}$. Sharing between words can be dropped by charging only revisits within each word. For a rooted directed word $\ell$ let $n=|\ell|$ and $M(\ell)=n-\#\text{distinct sites}$. Thus
$$
 \sum_k W_k z^{\sum k_e}
 \le \exp\left(\sum_{\ell}
            \frac{4(wz)^{|\ell|}\rho^{M(\ell)}}{2|\ell|}\right),
                       \qquad z\ge0,                               \tag{9}
$$
also coefficientwise. Here the sum uses closed nonbacktracking words with the nonreversal constraint at the closing step. The factor $2n$ counts choices of starting strand and orientation before forgetting strand labels, including for repeated words. The edge factorials cancel the labelings of the traversals in the ordered lists. The exponential divides by the factorial of the list size.

## 5. An integer bound on the long words

Use memory $R$ of 10 on the even rows and 12 on $5^3$. At a nonreversing step charge $\rho$ if the arrival returns to any of the previous $R$ sites, and 1 otherwise. For the volume-uniform row count only exact returns in the lift to $\mathbb Z^3$. Use this reward after the initial $R-1$ steps and before the closing step. Each charged return is a repeat among the $n$ sites in the word. **Excluding the closing step** ensures that a simple polygon is never charged a repeat at its initial vertex. Discarding the wraparound memory is also safe.

The matrix $K$ on words of $R-1$ directions appends one of five choices with this weight and forgets the first direction. Identify the states by signed permutations, introducing new axes with a positive sign, in order. The [integer calculation](scripts/wilson_recent_returns.cpp) constructs a positive vector $v$ and checks $Kv\le h v$ in every row. It starts with all entries $10^{12}$, updates 44 times by the ceiling of $Kv/5$, and tests by integer cross multiplication. No limiting eigenvalue computation is necessary. There are 50469 states at memory 10 and 1235466 at memory 12. Modulus 100 in the first check detects exactly the lifted returns since $R<100$.

For $n\ge R$ and $V$ spatial sites the order-$n$ contribution inside the exponential in (9) is at most
$$
        \frac{2}{n} V\,6\,5^{R-2}(wz)^n
                       \frac{\max v}{\min v}\,h^{n-R}.              \tag{10}
$$
The initial segment has at most $6\,5^{R-2}$ choices. The last link returning to the root, if possible, is unique. This proves exponential summability per site when $zwh<1$. At fixed spatial size this also bounds tails in **total** degree, by multiplying the right side of (9) at such a $z>1$ by $z^{-N}$ for degrees $\ge N$. On a fixed finite box the original series has even stronger factorial tails as $N\to\infty$. The main gain here is the reduced price in (8) before invoking any finite-volume cutoff.

## 6. Checks and outstanding estimate

Run `python3 -B scripts/wilson_alternating_links.py` from the repository root with python-flint and a C++17 compiler. The [record](data/wilson_alternating_links.json) includes both conditional column tests, the finite return vectors' ranges and the quotient bounds. The radial check uses $u(t)\le t/4$ through $t=1.9$, then 562 monotone cells. For the extra factors in $c_k$ use monotonicity of $I_{j+1}/I_j$ at $j=2,3$ and the series upper bound $t/(2j+2)$ for $j\ge4$. For (6) use the upper endpoint of each of 1024 cells for the left side and the lower endpoint for the right. The degree-two link test uses 512 cells with monotone normalized series $j! I_j(t)/(t/2)^j$. The maximum of $b/(4u(b))$ is at the right endpoint by the series ratio, since the coefficient ratio in $I_2(b)/((b/4)I_1(b))$ after removing leading powers is $2/(j+2)$ at order $b^{2j}$. The interval tests are repeated at two precisions. [Thirteen Lean deductions](UnifiedTheory/Audit/WilsonAlternatingLinks.lean) verify finite algebra used above. The integration, compiler and enumeration have separate arguments.

For a scale check on the remaining problem, the elementary squares alone in the **upper comparison** on $5^3$ at $B=1.020$ contribute $4\cdot375w^4$ to the exponent at $z=1$, about 2.66. The target (2) is a small normalized excess. A tighter treatment must keep the cancellation with the low-degree part of $t_2$ or control the centered terms directly. Neither (7) nor (10) supplies that cancellation.
