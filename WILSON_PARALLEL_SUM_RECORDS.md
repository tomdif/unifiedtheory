# Independent local observations for a dense graph of parallel paths

29 December 2026 · Proof for review · [Path transmission](WILSON_SUM_CHAIN.md) · [Prediction bound](WILSON_RECORD_PREDICTION_BUDGET.md) · [Wilson application](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. Uniform approximation beyond the critical size

Take a simple graph of bounded degree with $N$ vertices and no triangles. Replace each edge by two parallel paths, both of length $m$, with all interior vertices private. Take a pair $h=(X,Y)$ of arbitrary configurations, rotate their vertex gauges independently, and record all half-sums. Equivalently, the endpoint products in each of the four paths over an original edge are transformed by the appropriate terminal gauges and each path is then filled by an independent Haar bridge. Use the notation of [the graph estimate](WILSON_FRAME_DISCLOSURE.md).

Let $C_e$ be the cycle formed by the two paths over edge $e$. Set
$$
 \theta_e=\chi(X_{C_e})+\chi(Y_{C_e}),\quad
 Z_e=\chi(B_{C_e}),\qquad z_e=Z_e{\bf1}_{|Z_e|\le1/8},\qquad
                           t=2^{-2m},
$$
where $B$ denotes the recorded half-sums multiplied around the indicated cycle. Use the product of unconstrained record laws $P=\bigotimes_e P_e$ with one pair of paths per factor. Then $\mathbb E_{P_e}z_e=0$ by sign symmetry and $\mathbb E_{P_e} z_e^2\le t$. The product
$$
                  \bigotimes_e (1+\theta_e z_e)\,dP_e               \tag{1}
$$
is a probability law. Its one-edge densities are in $[1/2,3/2]$.

As $m\to\infty$, if $Nt(17/18)^m\to0$, the actual joint law of the records differs from (1) by $o(1)$ in total variation, **uniformly** in the input configurations. More precisely, for any fixed $0<\lambda<1$, once $m$ is large and $Nt^2\le1$, an upper bound up to constant factors is
$$
          C_\lambda N\lambda^m
            + C\sqrt{N t^2}
            + C\sqrt{N t(17/18)^m}.                                 \tag{2}
$$
One may choose $\lambda$ sufficiently small. This allows $Nt$ to grow like any polynomial in $m$. The two paths over a spatial edge in an adjacent-slice Wilson crossing have product around $C_e$ equal up to conjugation or inversion to the temporal plaquette there.

## 2. Bounded versions of the one-path densities

Write $u_{x,y}=p_{x,y}-1$ for the single-path density deviation and $M=\sup_{x,y}|u_{x,y}|$. For every $0<\lambda<1$ there exists $p\ge2$, fixed independently of $m$, such that
$$
                        \mathbb E M^p\le C_\lambda\lambda^m .        \tag{3}
$$
In fact the supremum over all nontrivial Fourier summands of $\mathbb E|c_{jkl}|^p$ tends to zero as $p\to\infty$. The tail is uniform by (4) of the path proof and $|c|\le1$. Each remaining trigonometric polynomial has modulus strictly less than one almost everywhere since its mean square is at most $1/2$ and it is analytic. Choose $p$ so that the supremum is at most $\lambda$. Apply the absolute inversion estimate in $L^p$ instead of $L^2$. For $m\ge22p$ it gives
$$
     \|M\|_p\le
       \lambda^{m/p-22}\sum_{j,k,l}'d_jd_kd_l\,\alpha_{jkl}^{22}
       =\lambda^{m/p-22} K_{44},
$$
where the prime omits the constant. This proves (3).

Under the single-path reference probability replace $u$ by
$$
               u^*=u{\bf1}_{M\le1/16}
                         -\mathbb E[u{\bf1}_{M\le1/16}].
$$
Then $|u^*|\le1/8$, its integral over the record is zero, and its integral over either terminal gauge pair with the other fixed is zero too. For the latter use that the truncation event is independent of the prescribed products as a function of the record. Its $L^2$ norm is $O(2^{-m/2})$ by [the path estimate](WILSON_SUM_CHAIN.md#1-a-bound-uniform-in-both-products). The $L^1$ error and the squared $L^2$ error are both $O_\lambda(\lambda^m)$ by (3). The total variation cost for the product, then averaged over rotations, is $O_\lambda(N\lambda^m)$. We may take $\lambda$ smaller than requested throughout.

## 3. Factoring the different edges

For edge $e$ let $R_e(g)$ be the product of the two modified path densities with the terminal rotations $g$ fixed. Write $r_e=\mathbb E_g R_e(g)$, $Q_e=r_e P_e$, $v_e=R_e/r_e-1$. Both $R_e,r_e$ lie between $(7/8)^2$ and $(9/8)^2$. For every fixed $g$,
$$
 \int v_e\,dQ_e=0,\qquad
 \|v_e\|_{L^2(Q_e)}\le C 2^{-m/2},\qquad
 \|\mathbb E_{g_v} v_e\|_{L^2(Q_e)}\le C 2^{-m}
                    \quad(v\text{ either endpoint}).                \tag{4}
$$
For the last inequality keep the other terminal fixed. Integrating one terminal kills the two separate linear terms in $R_e-1$ and leaves only a product, bounded in $L^2$ by path independence. The same product bound holds for $r_e-1$.

Relative to $\bigotimes Q_e$ the modified density is $\mathbb E_g\prod_e(1+v_e)$. Expand in subsets of edges. Distinct subsets are orthogonal under this product measure, and components multiply as in [the graph calculation](WILSON_FRAME_DISCLOSURE.md#1-graphs-and-gauges). A single isolated edge vanishes exactly. For a connected set of $s\ge2$ edges with $l$ edges incident to a leaf, first integrate all leaf rotations. They occur on distinct edges. By (4) and Jensen the squared norm of this term is bounded by $C^s 2^{-m(s+l)}$. When $s=2$ there are two leaves, and for $s=3$ there are at least two since there is no triangle. For $s\ge4$ use just $s+l\ge s$. The bound $N\Delta^{2s}$ on connected sets of size $s$ gives total squared bound $O(N2^{-4m})$ for connected terms. The full squared distance from density one is at most $\exp(CNt^2)-1$ by summing over components. This proves the middle error of (2) by Cauchy–Schwarz.

## 4. The leading pair term on one edge

Remove the clipping of §2 first on the single-edge marginals, at total variation cost $O_\lambda(N\lambda^m)$. Their densities are the two-path cycle densities of [the critical calculation, §2](WILSON_CRITICAL_SUM_CYCLES.md#2-the-expansion-in-squared-norm). For this use there is no restriction on $Nt$, since this is a calculation on just two paths. The squared $L^2(P_e)$ distance of such a density from $1+\theta_e Z_e$ is at most $C t(17/18)^m$. Moreover
$$
            \mathbb E_{P_e}|Z_e-z_e|^2
                    \le 64\mathbb E_{P_e} Z_e^4
                    \le 1024\,(5/16)^{2m}
                    \le C t(17/18)^m.
$$
Here the fourth moment of a single record radius is $5/16$. The reference density in (1) is at least $1/2$. Consequently $\int(\sqrt p-\sqrt q)^2$ for each two marginal densities $p,q$ is at most $C t(17/18)^m$ by rationalizing the difference. These squared distances are subadditive on products by multiplication of affinities. Cauchy–Schwarz after factoring $p-q$ now gives the last error of (2).

The graph need not be sampled from a Gibbs law for this argument. The independence of the channels in (1) is conditional on all the original fields. Their parameters $\theta_e$ may be arbitrarily dependent.
