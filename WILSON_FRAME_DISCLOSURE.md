# How much a graph of sums can reveal after averaging the frames

29 December 2026 · Proof for review · [Path estimate](WILSON_SUM_CHAIN.md) · [Even exchange](WILSON_UNSIGNED_EXCHANGE.md) · [Threshold](WILSON_SUM_RECORD_THRESHOLD.md)

## 1. Graphs and gauges

Take any fixed pair of link configurations $X,Y$ on the same graph. Start by independently rotating their vertex frames by probability Haar. Orient each observed edge once, and retain the quaternion sum divided by two. Write $h$ for the original pair. The number and distribution of unobserved edges play no role. The following argument is conditional on $h$ and is uniform in its values.

Take an observed subgraph formed by replacing the edges $e$ of a finite multigraph $G$ by paths of lengths $m_e\ge44$. Interior vertices are private to their paths and distinct from all terminals. Extra trees can be attached at one vertex each and arbitrary forest components added. Each coarse vertex of $G$ denotes a distinct terminal. Self-loops and parallel paths are permitted. Let $P$ be the product of the unconstrained sum laws on all observed links. Write $p_h$ for the density after the rotations relative to $P$.

Let $K_m$ be (5) of [the path calculation](WILSON_SUM_CHAIN.md#4-inversion-including-exceptional-endpoints) and put $t_e=K_{m_e}^2\le144\cdot 2^{-m_e}$. For a set $F$ of coarse edges count degrees on its support, a loop contributing two. Then
$$
      \boxed{\displaystyle
      \int (p_h-1)^2\,dP
          \le \sum_{\varnothing\ne F,\ \min\deg F\ge2}
                       \prod_{e\in F} t_e
          \le \exp\left(\sum_{F\ {\rm connected},\ \min\deg F\ge2}
                        \prod_{e\in F} t_e\right)-1 .}               \tag{1}
$$
Only nonempty connected sets are included. The entire bound applies to irregular graphs with arbitrary path products.

To prove (1), expose the terminal rotations first. On an oriented path from $v$ to $w$, denote the product of the original links in the first field by $x_e$. The rotated product is $g_v x_e g_w^{-1}$ and there is an independent formula for the second. The first $m_e-1$ rotated links of each path are independent Haar because one can expose interior vertex rotations successively. This remains true for paths returning to $v$. The last link is forced. The additional forests supply independent Haar pairs by exposing the child rotations, so their records contribute density one.

Conditioned on the terminal rotations $g$ of both fields, the density factors over the paths. Write each path density as $1+u_e(g,S_e)$. It has $\mathbb E_{P_e}u_e=0$ for each $g$. For each fixed record, integrating over either end of a nonloop kills $u_e$, since both endpoint products are then independent Haar. The simultaneous version of this identity follows from the inverse series, or by Fubini on a common full-measure set. Expand the product and integrate over $g$. A term
$$
                 Z_F=\mathbb E_g\prod_{e\in F}u_e(g,S_e)
$$
vanishes if a vertex of degree one occurs. Distinct edge sets are orthogonal in $L^2(P)$ by integrating over a path in their symmetric difference. Jensen and the path bounds give $\|Z_F\|_2^2\le\prod_{e\in F}t_e$. Terms factor over vertex-disjoint components. This proves the first inequality. Allow all collections of connected components, including intersections and repetitions with the exponential series weights, for the second one.

## 2. A bound at growing volume

Suppose $G$ has $N$ vertices, maximum degree $\Delta$, no cycle shorter than $g$ edges, and $m_e\ge m$. A loop counts as a cycle of length one and two parallel edges as a cycle of length two. A connected set of $s$ edges admits a walk of length $2s$ on exactly its edges by doubling each. There are at most $N\Delta^{2s}$ such sets, counting oriented choices even for loops. A connected set in (1) has at least $g$ edges. Consequently for $r=144\Delta^2 2^{-m}<1$,
$$
                \int (p_h-1)^2\,dP
                    \le E_G:=\exp\left(\frac{N r^g}{1-r}\right)-1.   \tag{2}
$$
At fixed degree and fixed $g$, $N2^{-gm}\to0$ suffices for this bound to vanish. The [critical case](WILSON_CRITICAL_SUM_CYCLES.md) admits a much finer description when that expression is bounded. The exponential rate in (2) is sharp for general invariant laws as shown by [a family of binary examples](WILSON_SUM_RECORD_THRESHOLD.md).

## 3. From endpoint laws to arbitrary readings

Take any prior $\pi$ on the pairs $h$. Suppose rotations are independent of the prior and $B(h)$ is real and square integrable. Let $S$ be the resulting record and $\bar p=\int p_h\,d\pi$. Define the affinity $A(h,k)=\int\sqrt{p_hp_k}\,dP$. Then
$$
 \begin{aligned}
    \mathbb E\operatorname{Var}(B\mid S)
      &=\frac12\iint(B(h)-B(k))^2
                  \int_{\bar p>0}\frac{p_hp_k}{\bar p}\,dP\,d\pi(h)d\pi(k)\\
      &\ge\frac12\iint(B(h)-B(k))^2 A(h,k)^2\,d\pi(h)d\pi(k).        \tag{3}
 \end{aligned}
$$
Indeed two conditionally independent posterior draws give the equality. Cauchy–Schwarz against the probability density $\bar p$ proves the inequality, since $\pi$-almost every $p_h$ gives no mass to $\{\bar p=0\}$. In particular $\|\sqrt{p_h}-1\|_2^2\le E_G$ in (2), so $A(h,k)\ge (1-2E_G)_+$ by the triangle inequality and the squared distance formula. Thus
$$
    \mathbb E\operatorname{Var}(B\mid S)
          \ge (1-2E_G)_+^2\operatorname{Var} B .                    \tag{4}
$$
For an invariant law and invariant $B$, adding the independent vertex rotations leaves the joint law of $B$ and the observed sums unchanged. All statements apply conditionally on shared data $I$ preserving the two independent frame actions. For the physical bridge, a vertex action in a single copy rotates the two neighboring spatial fields together, which is why parallel paths must be counted.

For $B=|f(X)-f(Y)|/\sqrt2$ with independent copies given $I$, take $V=\operatorname{Var}(f\mid I)$. The [sharp elementary inequality](WILSON_UNSIGNED_EXCHANGE.md#1-an-even-reading-with-a-sharp-variance-lower-bound) yields
$$
           \mathbb E[\operatorname{Var}(B\mid S,I)\mid I]
                      \ \ge\ (1-2E_G)_+^2 V/3 .                     \tag{5}
$$
No bound on the size of the reading was used. At $N2^{-gm}\to0$, (4) also gives $\operatorname{Var}(\mathbb E[B\mid S,I]\mid I)=o(1)\operatorname{Var}(B\mid I)$. Thus these graphs give the disclosure side of [the even estimate](WILSON_UNSIGNED_EXCHANGE.md#2-a-sufficient-estimate-on-the-magnitude-alone) for any fixed $\eta<1/3$ eventually. The inequality for fluctuations **given** the record remains separate.

## 4. An example inside the spatial lattice

In a single one of the two neighboring spatial fields take a periodic cubic grid on a side $L=km$ with spacing $m$ and $k\ge5$. Observe every fine link on the grid lines. Then $N=k^3$, $\Delta=6$, $g=4$. The graph has $3k^3$ paths and cycle rank $2k^3+1$. One may complete the graph to all vertices by a forest rooted on it, adding no cycles. Condition (2) tends to zero whenever $4m-3\log_2 k\to+\infty$. For instance $m=\lceil(3/4)\log_2 L\rceil$ works along compatible sizes. The grid length may grow logarithmically in the spatial period even though the number of independent cycles grows almost proportionally to the volume. The [threshold argument](WILSON_SUM_RECORD_THRESHOLD.md) treats equality to bounded precision in $4m-3\log_2 k$.
