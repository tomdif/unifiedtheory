# The record at the critical path length

29 December 2026 · Proof for review · [Graph notation](WILSON_FRAME_DISCLOSURE.md) · [Sharp threshold](WILSON_SUM_RECORD_THRESHOLD.md) · [Covariance criterion](WILSON_CYCLE_OVERLAP_TEST.md)

## 1. The shortest cycles determine the experiment

Use §1 of [the graph calculation](WILSON_FRAME_DISCLOSURE.md#1-graphs-and-gauges). Suppose the coarse multigraph has $N$ vertices, uniformly bounded degree, no cycle of length less than a **fixed** $g\ge1$ and common path length $m\to\infty$. Assume
$$
                t=2^{-gm},\qquad Nt=O(1).
$$
Use $\mathcal C$ for the set of unoriented simple cycles of length $g$, including loops when $g=1$ and pairs when $g=2$. It has cardinality at most a constant times $N$, and any one cycle shares vertices with at most a bounded number of others. Give each cycle a traversal and put
$$
 \begin{aligned}
       \theta_C(h)&=\chi(X_C)+\chi(Y_C),&
       Z_C(S)&=\chi(B_C),\\
       z(h)&=(\sqrt t\,\theta_C(h))_{C\in\mathcal C},&
       L_h&=\sum_{C\in\mathcal C}\theta_C(h)Z_C .
 \end{aligned}
$$
Here $X_C,Y_C$ are products around the original cycle and $B_C$ uses all its recorded half-sums, replacing reversal by quaternion conjugation. The character is twice the real part. All are independent of traversal choices. Let $p_h$ denote the record density relative to the unconstrained, independent sum law $P$. The following errors are uniform in prescribed pairs $h,k$ along any such sequence,
$$
 \begin{aligned}
 \int p_h p_k\,dP &= \exp\langle z(h),z(k)\rangle+o(1),             \tag{1}\\
 \log p_h &= L_h-\tfrac12\|z(h)\|^2+o_P(1),                        \tag{2}\\
 \int\sqrt{p_h p_k}\,dP
              &= \exp(-\|z(h)-z(k)\|^2/8)+o(1).                    \tag{3}
 \end{aligned}
$$
In (2) the exceptional probability tends uniformly to zero, and can include vanishing densities. Joint laws of any fixed number of linear terms $L_h$ approach centered normal laws under $P$, with covariance $\langle z(h),z(k)\rangle$. This means convergence along subsequences where the finite covariance matrix converges, allowing singular limits. It implies (3). None of the statements requires a spatial mixing assumption on $h,k$.

## 2. The expansion in squared norm

For one cycle $C$ take the function of its edge set in (1) of [the graph calculation](WILSON_FRAME_DISCLOSURE.md). Substitute just the two leading nonconstant terms of [the path density](WILSON_SUM_CHAIN.md#1-a-bound-uniform-in-both-products) on each path. Along a cycle only terms using the same copy throughout survive the terminal integrations. A change of copy at a vertex leaves a single fundamental factor on that copy, which averages to zero.

For one copy, integrating terminal rotations around the cycle gives exactly $\chi(X_C)\chi(B_C)$. To check the factor, orient consistently. An oriented term is $2\chi(g_{i+1}x_i^{-1}g_i^{-1}B_i)$ up to cycling, with the reverse orientation obtained by conjugating the quaternions and reversing order. Use
$$
       \int \chi(a u)\chi(u^{-1}b)\,du=\tfrac12\chi(ab),\qquad
       \int\chi(u a u^{-1} b)\,du=\tfrac12\chi(a)\chi(b).
$$
These follow from the first two Haar moments in the defining representation and extend to arbitrary quaternions by homogeneity. Each of the $g-1$ path joins cancels one factor two, then the final integral cancels the last. Thus the total leading cycle term is $Y_C(h)=\theta_C(h)Z_C$. By independence on paths, (2) of the path estimate and a telescoping product, the cycle error has $L^2(P)$ norm at most $C_g\sqrt t\,(17/18)^{(m-44)/2}$.

Under $P$, $\mathbb E Z_C=0$, $\mathbb E Z_C^2=t$, since the angular product is Haar and the squared radius has mean $1/2$ on each link. Distinct cycles are orthogonal by integrating an edge belonging to exactly one. Likewise the products on different collections of vertex-disjoint cycles are orthogonal, since the connected components recover the collection from its union.

Define the finite polynomial
$$
      Q_h=\sum_{\substack{\mathcal A\subset\mathcal C\\
                            \text{pairwise vertex-disjoint}}}
                             \prod_{C\in\mathcal A}Y_C(h).
$$
Then $\sup_h\|p_h-Q_h\|_2=o(1)$. Indeed the sum of squared bounds on all connected terms in the graph calculation is $O(Nt)=O(1)$, and for sizes greater than $g$ it is $O(Nt\,2^{-m})$. Thus the total squared bound on collections with at least one larger term is $o(1)$ by marking one such term and allowing the full exponential sum for the rest. At size $g$ the connected terms are precisely simple $g$-cycles. On a collection of $r$ such disjoint cycles the norm of the replacement error is bounded by
$$
             r(C_g\sqrt t)^r(17/18)^{(m-44)/2}
$$
after enlarging $C_g$. The replacement preserves centering in each path separately. Consequently the squared errors add over collections. The sum is $o(1)$ by the exponential series with argument $|\mathcal C|C_g^2 t=O(1)$.

In $\int Q_hQ_k\,dP$ only matching collections survive, with a factor $t\,\theta_C(h)\theta_C(k)$ per cycle. Dropping the disjointness restriction costs $O(|\mathcal C|t^2)\exp(16|\mathcal C|t)$ by selecting an adjacent pair. The unrestricted product tends to the exponential in (1) with uniform additive error $o(1)$ by the squared remainder in the logarithm. All norms used above are bounded uniformly. This proves (1).

## 3. From the polynomial to its logarithm

Write $D$ for a uniform bound on the number of neighbors of a cycle, where sharing even one vertex means adjacency. Here are the two small quantities needed under $P$,
$$
       \sum_C |Z_C|^3=o_P(1),\qquad
       \sum_{C\sim C'} |Z_C Z_{C'}|=o_P(1)                          \tag{4}
$$
with distinct neighbors in the second sum. For the first, the expectation is bounded by $8|\mathcal C|(\mathbb E s^3)^{gm}$ where $s$ is a single record radius. Since $s\in(0,1)$ almost surely, $\mathbb E s^3<1/2$. For distinct cycles sharing $j<g$ paths, use
$$
         \mathbb E |Z_C Z_{C'}|
              \le 4\,2^{-jm}(\mathbb E s)^{2(g-j)m}
              =4t\,[2(\mathbb E s)^2]^{(g-j)m}.
$$
Strict Cauchy–Schwarz gives $2(\mathbb E s)^2<1$. Bounded degree proves (4). Also
$$
      \sum_C Y_C(h)^2=\|z(h)\|^2+o_P(1)
$$
uniformly in the probability sense of §1. Indeed disjoint cycles are independent, and each remaining covariance of squares in absolute value is at most a constant times $(\mathbb E s^4)^{gm}$ by Cauchy–Schwarz, where $\mathbb E s^4=5/16<1/2$.

For clarity, on a graph of degree at most $D$ let $Q(U)$ sum the products on independent subsets of an induced set $U$, with real weights $y_i$. For $\max|y_i|\le\epsilon_D$ sufficiently small all these polynomials are positive and
$$
       \left|\log Q(U)-\sum_{i\in U}\log(1+y_i)\right|
                  \le C_D\sum_{i\sim j,\ i,j\in U}|y_i y_j| .       \tag{5}
$$
In fact $Q(U)/Q(U\setminus i)$ equals one plus $y_i$ times the product of at most $D$ reciprocal ratios on smaller sets obtained by deleting the remaining neighbors one by one. Inductively each smaller ratio differs from one by at most $2|y_j|$. Choose $\epsilon_D\le1/4$ with $(1-2\epsilon_D)^{-D}\le2$. This proves positivity and the same estimate on the new ratio. The reciprocal product differs from one by at most $C_D\sum_{j\sim i,\ j\in U}|y_j|$ by telescoping. Taking logarithms and summing over deletions proves (5).

Apply this to $Y_C(h)$ using (4), which also implies the required small maximum with probability tending to one. The Taylor remainder is bounded by a constant times the first sum in (4). It follows that $\log Q_h=L_h-\|z(h)\|^2/2+o_P(1)$ off a vanishing exceptional set. The linear term has bounded variance and the shifts are bounded. Thus $Q_h$ stays above a sufficiently small fixed positive value with probability arbitrarily near one, uniformly for sufficiently large $m$. The $L^2$ approximation gives (2).

## 4. Normal fluctuations and affinity

Take any coefficients $a_C$ with uniformly bounded absolute values. The sum $\sum a_C Z_C$ has mean zero and variance $t\sum a_C^2$. For a fixed order $r\ge3$, its cumulant is the sum of joint cumulants over ordered $r$-tuples. Only tuples connected under overlap or repetition contribute, since independence between groups gives zero by the logarithm of the moment generating function. There are $O_{D,r}(|\mathcal C|)$ such tuples, by choosing a root and a spanning tree. The joint cumulant is a fixed linear combination of products of joint moments, one per partition, by expanding that logarithm to order $r$. Each product is bounded in absolute value by $C_r(\mathbb E s^r)^{gm}$ by Hölder with exponent $r$ for each variable in each block and the missing factors filled by ones. Since $\mathbb E s^r<1/2$, these cumulants vanish. This proves normal convergence by moments along each subsequence with a variance limit. The normal law is determined by its moments, and a zero variance gives convergence to zero. Applying the result to linear combinations proves the joint assertion.

Under $P$, $\sqrt{p_hp_k}$ is uniformly integrable by (1) and Cauchy–Schwarz. Along any subsequence where the three inner products converge, (2) and joint normal convergence therefore give
$$
    \int\sqrt{p_hp_k}\,dP
       =\exp\left(-\frac{\|z(h)\|^2+\|z(k)\|^2}{4}
                    +\frac{\|z(h)+z(k)\|^2}{8}\right)+o(1).
$$
This is (3). Since these finite covariance matrices range over a bounded set, subsequence extraction proves uniformity even for changing product pairs.

One more consequence will be useful. For a deterministic unit vector $v$ with $\max_C |v_C|\le K\sqrt t$ put $T=\sum_C v_C Z_C/\sqrt t$. Then for each fixed real $u$,
$$
      \int e^{iuT}p_h\,dP
                    =\exp\!\left(iu\langle v,z(h)\rangle-u^2/2\right)
                       +o(1) .                                    \tag{6}
$$
Take the joint normal limit of $T,L_h$ using the same argument. Weighting by $\exp(L_h-\|z(h)\|^2/2)$ shifts the limiting mean of $T$ by the covariance $\langle v,z(h)\rangle$, and leaves its variance one. Uniform integrability for this step follows from (1). The error is uniform over such vectors for fixed $K,u$.
