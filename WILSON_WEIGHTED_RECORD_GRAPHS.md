# Information in all the subdivided sums of a Wilson crossing

29 December 2026 · Proof for review · [Path estimate](WILSON_SUM_CHAIN.md) · [Parallel paths](WILSON_PARALLEL_SUM_RECORDS.md) · [Prediction bound](WILSON_RECORD_PREDICTION_BUDGET.md) · [Exchange application](WILSON_SUBDIVIDED_EXCHANGE.md)

## 1. An estimate for the ordinary measure

Use the original periodic four-dimensional $SU(2)$ Wilson probability with even periods and coefficient $b\to\infty$. Write $N$ for the number of spatial sites. Take two consecutive spatial slices in common frames, as in [the spatial bridge criterion](WILSON_BRIDGE_STIFFNESS.md#1-one-time-sampled-inside-a-strip). The shared data $I$ can include the crossing time chosen independently and the fields on the two distant cut slices. Equivalently the conclusion applies to any exterior data away from the boxes below which leave the common frame invariance intact. The estimates are averaged in the actual law of $I$. Draw two conditionally independent copies given $I$.

Replace every spatial link on both of the two slices in each copy by $m$ factors drawn independently across links as Haar bridges with the link as product. At every factor record the half-sum of the copies. Call the entire collection $S$. This is an auxiliary representation of the same adjacent fields. In particular two parallel paths connect the same spatial endpoints, and a lower path followed by the reversed upper one gives the product around the temporal face.

Take a dyadic $1\le R\le b^{1/4}$, with all periods at least $C_* R\log(2b)$ and pin distances at least $C_* R$, for a sufficiently large absolute constant. Write $t=2^{-2m}$. For any real reading $|F|\le1$ of the original pair of crossings and $I$ invariant under separate common frame gauges, let $d(F)=\mathbb E\operatorname{Var}(\mathbb E[F\mid S,I]\mid I)$. As $m$ grows, with $Nt^2\le1$, we obtain
$$
 \boxed{\displaystyle
       d(F)\le C\left(R^3 t+
              \frac{Nt}{b^2 R^8}
              + N R^3 t^2+\sqrt{Nt^2}
              +\sqrt{Nt(17/18)^m}+N\,2^{-4m}\right).}              \tag{1}
$$
Constants are independent of periods, readings and choices of the crossing. For example, suppose $b\asymp\log N$ and the periods and pin distances allow $R$ the largest dyadic below $b^{1/4}$. Then
$$
                    N\,2^{-2m}=o(b^4)\quad\Longrightarrow\quad
                       \sup_{|F|\le1}d(F)=o(1) .                   \tag{2}
$$
The supremum uses the invariances above. For this example it suffices to take
$m=\lceil\frac12\log_2 N-2\log_2 b+\omega(b)\rceil$ for any $\omega(b)\to+\infty$. The assumptions imply $m\gtrsim\log N$. The gain over [arbitrary invariant input laws](WILSON_SUM_RECORD_THRESHOLD.md) uses genuine information about the interacting Wilson measure. It does not supply a spectral inequality.

## 2. The local observations

Independent vertex gauges of the two copies leave the joint law with $F,I$ unchanged. The inserted factors already have the conditional law obtained by random interior gauges on the paths with terminals fixed. Thus [the parallel-path estimate](WILSON_PARALLEL_SUM_RECORDS.md#1-uniform-approximation-beyond-the-critical-size) applies with the spatial nearest-neighbor graph, of degree six and no triangles. By the [bounded-risk comparison](WILSON_RECORD_PREDICTION_BUDGET.md#3-stability), up to the last three terms of (1) we can use independent observation channels given the original fields, with parameters
$$
                \theta_e=\chi(U_{p_e}^{(1)})+\chi(U_{p_e}^{(2)}).
$$
Choose $\lambda=1/16$ in the comparison. Each $p_e$ is a temporal plaquette in the strip of one time step. We can evaluate these characters in the original variables before making any temporal gauge choice. This is important since the following conditional independence is in the **original** four-dimensional coordinates.

## 3. The cost of the exterior and the observations

Conditionally complete both copies to their full Wilson fields with shared data $I$, or equivalently start with those full fields. Color the $3N$ spatial links so that centers of the corresponding temporal plaquettes within each color have periodic spatial sup distances exceeding $C_2 R$. Greedy coloring costs at most $C R^3$ colors. Around each plaquette of a given color put a four-dimensional cube with a collar large enough for [the prediction theorem (1)](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#1-a-fourth-power-error-with-distance) but small enough that different such cubes are separated by several links and the pins lie outside. These choices are possible by choosing $C_2$ and the period and pin constants in order.

Take $\mathcal O_a$ to be $I$ and the two full fields outside the interiors of these cubes, retaining the boundary links there. Each piece is the pair of interiors at one cube. The plaquette factorization gives independent pieces given $\mathcal O_a$. For fixed $I$ the two copies were independent and the conditional law inside any cube is the ordinary Wilson conditional given its boundary. Each temporal parameter touches at most one piece, and a given piece is used by at most $C R^3$ parameters since all the observations are on the same crossing.

For each active $e$ in this color, use $c_e=4-3/b$. Given $\mathcal O_a$ the expected character in each copy is within $C/(b R^4)$ of $2-3/(2b)$ in $L^2$ by (1) of the prediction theorem and $\chi=2\operatorname{Re}$. Indeed for one copy the other copy gives no additional information once $I$ is included. Each single copy has its original marginal law after averaging $I$, including the exterior data. The prediction theorem is used for that marginal, not uniformly in both boundary values. Hence
$$
             \mathbb E|\mathbb E[\theta_e\mid\mathcal O_a]-c_e|^2
                                       \le C/(b^2 R^8).
$$
Substitute in [the finite prediction inequality (1)](WILSON_RECORD_PREDICTION_BUDGET.md#1-conditional-independent-observations) with $K,J\le C R^3$ and $M=3N$. This proves the first three terms of (1). At the largest dyadic, $R^8\ge c b^2$ and $R^3\le b^{3/4}$. All errors vanish under (2).

The observation density is an approximation only in this proof of the information estimate. In [the angular test](WILSON_SUBDIVIDED_EXCHANGE.md) the conditional dynamics uses the **exact** sums with the original Wilson law. No total variation approximation of derivatives or Dirichlet forms is needed.
