# Gaussian projections of the conditional Wilson field on a growing cube

28 December 2026 (New York) · Proof for review · [Smoothed coordinates](WILSON_POSTERIOR_MEAN_RESPONSE.md) · [Mode interpretation](WILSON_CONDITIONAL_MAXWELL_MODES.md)

## 1. Result for the true conditional law

Use the homogeneous $SU(2)$ Wilson law with coefficient $b$, $B=\sqrt b\to\infty$, $B\le m\le B^{1+1/2000}$, all periods greater than $400m$. Hold fixed all links with neither endpoint in the interior cube $I$ of $m^4$ vertices. Use the measurable boundary choices of [the frame construction](WILSON_COMPATIBLE_WILSON_FRAMES.md) and set $X$ to the unique scaled relative Coulomb log list of the free links, extended by zero on failure of the section. Thus $X\in\mathcal H=\ker d_0^*$ and the free links in this representative are $\exp(X_e/B)$ on success. Denote conditional expectation given the exterior by $\mathbb E_F$ and set
$$
             \mathcal U=\Delta^{1/2}(X-\mathbb E_F X),\qquad
                                  \delta=B^{-1/1000} .
$$
Use the [relative link Laplacian](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions) on this space. There is a set of exteriors with failure probability $O(B^{-\infty})$ such that at every exterior in the set,
$$
 \boxed{\begin{aligned}
       \|\operatorname{Cov}_F(\mathcal U)-1_{\mathcal H}\|_{\rm op}
                                                      &\le C\delta,\\
       \|\mathcal L_F(P\mathcal U)-\gamma_k\|_{\rm TV}
                                                      &\le C\sqrt{k}\,\delta
 \end{aligned}}                                                       \tag{1}
$$
for every $k\ge1$ and every $P:\mathcal H\to\mathbb R^k$ with $PP^*=1_k$. The constants do not depend on the projection. The projection can be chosen after seeing the exterior. Here $\mathcal L_F$ denotes conditional law, $\gamma_k$ the standard normal, and TV uses the supremum over real tests bounded by one. In particular $k=o(B^{1/500})$ permits a vanishing error. This is a limit for **centered linear probes** in that section. It leaves the conditional mean and its dependence on the exterior to be determined.

## 2. Proof on the restricted joint law

Use the exteriors and variables in [the response estimate (1)–(3)](WILSON_POSTERIOR_MEAN_RESPONSE.md), including the auxiliary conditioning $z\in\mathcal Z_Y$. We already have the covariance conclusion there for $U$. To prove the TV assertion, write
$$
                       P U=P S T+P A_0 Z+P R_0(Z).
$$
At each fixed $z$, replace $P S T$ by $P S G$ with $G$ an independent standard normal on $\mathcal H$. This costs at most $C B^{-9/10}\sqrt{k}+O(B^{-\infty})$ in TV by [the directional replacement bound (1)](WILSON_PROJECTED_NORMAL_REPLACEMENT.md#1-a-directional-test-for-total-variation) for the row space of $P S$. In fact (3) of the response estimate bounds the squared defect projected to this space by $C k B^{-18/10}$ in expectation, and the cutoff gradient has negligible mean square since it is polynomially bounded and supported on the exceptional set. Use the inequality at each $z$ and then integrate the conditional laws.

In the product $(G,Z)$ take as the selected coordinates
$$
                          u=P(S G+A_0 Z).
$$
The rows are orthonormal since $S^2+A_0^2=1$. Complete with any orthogonal complement $w$. Apply the same replacement lemma to this product with the cutoff in $Z$ alone. The defect before this orthogonal splitting is zero in $G$ and obeys (3) in $Z$. Thus the joint law of $(u,w)$ is within $C\delta\sqrt{k}+O(B^{-\infty})$ of $\gamma_k\otimes\mathcal L(w)$ in TV.

The final shift $F(u,w)=P R_0(Z)$ has Lipschitz constant $C_1\delta$ on the product of the full Gaussian space and the convex support of $Z$. Extend it to the whole space by projection onto this product. Its squared norm has expectation at most $C_2 k\delta^2$ on the original product law by (2) of the response estimate. Also $\mathbb E|u|^2\le C_3 k$ there. Hence [the small shift bound (2)](WILSON_PROJECTED_NORMAL_REPLACEMENT.md#2-a-small-change-in-the-selected-coordinates) proves the TV estimate for $P U$. This argument avoids dividing by the smallest eigenvalue of $S$, which may tend to zero very rapidly on the lowest modes.

## 3. Removing the auxiliary restrictions

At the exteriors of [the response estimate (1)](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law), the restricted law of $X$ differs from the true law including the zero extension by $O(B^{-\infty})$ in TV. The two means and covariance operators, also after scaling by $\Delta^{1/2}$, therefore differ by $O(B^{-\infty})$ since the diameter and dimension are polynomially bounded. Recenter under the true law by first using this TV estimate with the same centering, then comparing the two translates of $\gamma_k$. Their TV distance is bounded by the Euclidean shift length by integration of the directional derivative of the Gaussian density. This proves (1) including the operator bound. The same estimates hold in average over all exteriors, using trivial TV and polynomial covariance bounds on the exceptional ones.

The statement does not assert independence of these projections from all other Wilson modes. The selected-coordinate replacement within the proof was used for the two specified auxiliary laws. The final conclusion in (1) concerns the projected marginal at a fixed exterior.

