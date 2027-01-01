# Why the score of a very noisy gauge link starts at four factors

29 December 2026 · Finite $SU(2)$ estimate for review · [Information identity](WILSON_TWO_HEAT_TIMES.md) · [Use in the mass test](WILSON_RANDOM_LINK_INFORMATION.md)

## 1. Latent likelihoods

Use two finite link sets $A,C$ on a nearest-neighbor four-dimensional periodic lattice of periods at least six. Their vertex sets are disjoint. Assume the joint law is gauge invariant and admits a representation where, given latent data $L$, the individual links of the two records are independent with positive differentiable densities $f_e$. Assume
$$
               |\nabla\log f_e|\le M
$$
uniformly. The $f_e$ can depend on all the latent data. Examples are links emitted by independent last noises when the parent field and tags are given, and a different representation for raw spatial cuts described in §4.

For a pair $i\in A,j\in C$ chosen in [the two-time identity](WILSON_TWO_HEAT_TIMES.md#1-an-exact-mean-square-with-no-optimal-predictor-to-choose), we may adjust the likelihood for each side. Before adding heat, apply independent Haar gauge transformations at the two endpoints of $i$ and all their neighboring vertices in the record graph, and the same on the other side at $j$ with fresh gauges. These changes preserve the joint marginal, and the two records are still conditionally independent given $L$ when the fresh gauges are averaged into the likelihoods.

Write $F_s$ for the resulting smoothed likelihood on $A$ at fixed $L$, including the average of the fresh gauges. Then with an absolute $C$,
$$
 \boxed{\displaystyle
        |e^{12s}\nabla_i\log F_s|\le C(1+M),\qquad 0\le s<\infty.} \tag{1}
$$
The same holds on the second side. Only a bounded number of conditional link densities enter each score. For $0\le s\le1$, each link density is averaged over isometries by heat and the gauges. A positive mixture of densities with the log derivative bound has the same bound by integration. The factor $e^{12}$ is harmless here.

## 2. Four factors at large heat time

Write $z=e^{-3s}$. For $s\ge1$ the heat kernel relative to Haar satisfies uniformly
$$
       k_s(yx^{-1})=1+4z\,\operatorname{Re}(yx^{-1})+O_{C^1}(e^{-8s}).
$$
Indeed degree $l$ spherical harmonics on $S^3$ have eigenvalue $-l(l+2)$ and dimension $(l+1)^2$ by homogeneous harmonic polynomials in four variables. Their projection kernel is bounded by the dimension by Cauchy–Schwarz and rotational invariance of the diagonal. Its first derivative is bounded by the dimension times $\sqrt{l(l+2)}$ by the same argument and integration of the gradient squares. Degree one uses the four coordinates times two. In particular for $s\ge1$, $|k_s-1|\le5z$ and $|\nabla k_s|\le9z$, by summing the tails with successive ratios bounded by $(3/2)^3 e^{-5}$. The same bounds apply after integration against an input link probability.

Discard from the log derivative the factors on edges missing the randomized vertices. What remains is the group average of a product on at most $16\cdot8$ edges. Each factor is at least $1-5e^{-3}>3/4$. Expand the product using one plus the centered part of each factor. A term in the differentiated product must select $i$. If a randomized vertex has degree one in the selected subgraph then averaging that vertex kills the term. In fact the incident input link is made Haar by its free endpoint and the centered part integrates to zero, also after output differentiation.

In a surviving term each endpoint must therefore have a second selected link. Their other endpoints are distinct by absence of triangles, and both are randomized. At least a fourth selected link is necessary to give those endpoints degree two. In the case of exactly four selected links these four must form one elementary square, since a single additional edge must join the two exposed vertices. This local argument does not require summing a cluster expansion over the volume. Every surviving differentiated product is $O(z^4)$, with a bounded number of products, and the average in the denominator has a fixed positive lower bound. This proves (1).

## 3. The leading term and the limit at high noise

Write $\tau_p(X)=\operatorname{Re} X_{\partial p}$, with each unoriented elementary face counted once. With $X$ the input record before the extra gauges, uniformly in the total number of links we have
$$
     e^{12s}\nabla_i\log F_s(Y\mid L)=
      4\sum_{p\subset A:\ i\in p}
          \mathbb E[\tau_p(X)\mid L]\,\nabla_i\tau_p(Y)+O(e^{-3s}).  \tag{2}
$$
Indeed the product with five or more selected factors costs $O(z^5)$. The four-factor terms may use the degree-one kernels alone at that precision. Integrating the four independent vertex gauges around a square gives $4\tau_p(X)\tau_p(Y)$ as the coefficient of $z^4$. For verification write $\chi=2\operatorname{Re}$ on $SU(2)$ so each kernel contributes $2\chi$. In the traversal orientation use $\chi(Y_e g_{\rm head} X_e^{-1}g_{\rm tail}^{-1})$, valid also after reversing an edge by cyclicity and invariance under inversion. Integrating three vertices joins the four traces with factors $1/2$ and the last vertex conjugates one holonomy and gives another $1/2$, by the fundamental representation orthogonality relation. The remaining product is $\chi(X_{\partial p})\chi(Y_{\partial p})$. The local denominator is $1+O(z)$, which is sufficient.

For fixed finite records, letting **both** heat times tend to infinity gives
$$
 \lim_{s,t\to\infty}
 \mathbb E\!\left[\|Z\|^2\mid i,j,s,t\right]=
       144\sum_{\substack{p\subset A:\ i\in p\\q\subset C:\ j\in q}}
                    \operatorname{Cov}(\tau_p(X),\tau_q(X))^2 .     \tag{3}
$$
Indeed the full output likelihood tends to one uniformly at fixed record size, so the latent posterior tends to its prior. Conditional independence between records means that the covariance of the two conditional means in (2) gives the original covariance. The mixed derivative after normalization is the conditional covariance of the scores. In the limit it is the tensor sum with coefficient $16\operatorname{Cov}(\tau_p,\tau_q)$ multiplying the corresponding pair of output gradients. For independent Haar outputs the gradients at $i$ of different plaquettes are orthogonal in mean by an unshared link. The mean square of one is $1-\mathbb E\tau_p^2=3/4$, giving $16^2(3/4)^2=144$. This passage from (2) to (3) uses a **fixed size**, since a growing set of very noisy observations could still influence the posterior.

## 4. The original fine cuts

It is sufficient for the particular chosen pair that the other emissions be arbitrary product probabilities given $L$, even point masses. The smooth derivative bound is needed only at the two differentiated coordinates. At strictly positive heat times all conditional likelihoods are smooth. The large-time argument and expansion did not use a bound on any input density.

For two separate spatial cuts in the ordinary Wilson four-torus, separated by at least two ticks in both directions, condition on every original link except $i$ and $j$. The two chosen links are independent given this record by plaquette locality, and their log gradients are bounded by $6\beta$ for the half-trace convention. The other input links are deterministic given that record. The extra gauge averages at the chosen vertices occur **after** this conditioning. With this order the representation has the correct original marginal and (1)–(3) apply with $M=6\beta$. The constants in (1) at short heat times can thus grow with the bare coupling in this version. At fixed intermediate level with bounded final noise scores that growth is absent.

[Calibration](WILSON_SCORE_CALIBRATION.md) · [Checks](scripts/wilson_two_heat_checks.py) · [Record](data/wilson_two_heat_checks.json)

