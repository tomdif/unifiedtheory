# A nonvanishing transport beyond the length of adjoint dephasing

28 December 2026 · Analytic argument for review · [Application to the force response](WILSON_RESPONSE_PROPAGATION.md) · [Single-link contraction](WILSON_PATH_DISAGREEMENT.md#2-conditional-adjoint-contraction-uniformly-in-the-staples) · [Checks](scripts/wilson_endpoint_response_checks.py)

## 1. A smooth transport and three costs

Use the periodic Wilson law, selecting assumptions on $c_i,f_i$ and notation of [the single-path test](WILSON_SINGLE_PATH_OBSTRUCTION.md#1-result). Root coordinates are relative to the start of link $i$. Use integers
$$
 t=\lfloor\beta^{1/5}\rfloor,\quad J=\lfloor\beta^{9/10}\rfloor,\quad
       m=tJ,\quad j_0=\lfloor\beta^{2/5}\rfloor,\quad h=t j_0 .
$$
Thus $m\asymp\beta^{11/10}$ and $h\asymp\beta^{3/5}$. Suppose $m=o(R)$ and all periods exceed $4R+8$. Sample a site $y$ uniformly in the integer box $[m,2m]^4$ independently after choosing the root and configuration with weights $|f_i|^2/F$. Denote this expectation by $\mathbb E_*$. Write $g_{kl}=(1+|x_k-x_l|)^{-2}$, using midpoints. In the box the weight $w_k$ is comparable with $(1+|x_k|)^2$.

There is a smooth contraction $Q_y$ mapping adjoint colors at $y$ to the root, transforming by the two endpoint gauges, that is a **rotation with probability tending to one**. It has deterministic nonnegative bounds $|D_k Q_y|\le C p_{yk}$, for link derivatives on the product of unit spheres. Uniformly in the sample, with $\bar p_k$ denoting the average over sites at a fixed root,
$$
 \begin{aligned}
  \sup_l\sum_k g_{lk}p_{yk}&\le C,\\
  \sum_{kl}p_{yk}g_{kl}p_{yl}&\le C\big(h+J\log(2+t)\big)=o(\beta),\\
  \sum_k w_k\bar p_k^2 &\le C\log(2+m).                            \tag{1}
 \end{aligned}
$$
Yet for **any** prescribed shortest path $P_y$ from the root to $y$, writing $R_y=\operatorname{Ad}_{P_y}$,
$$
                   \boxed{\|\mathbb E_* Q_y R_y^\top\|_{\rm op}\to0.} \tag{2}
$$
This includes arbitrary lists depending on the marked link and averaging with deterministic site-dependent probabilities. No assertion of path independence or small holonomy is made for two transports of the new type.

## 2. Construction from short blocks

Let $z_j=\lfloor j y/J\rfloor$, componentwise. Use the raw ordered link product from zero to $z_{j_0}$ following the digital line $\lfloor n y/m\rfloor$, $0\le n\le h$, with increases within each step taken in coordinate order. Each increment has all coordinates between one and two.

For each $j_0\le j<J$, set $a=z_j$, $b=z_{j+1}$. Their coordinate gaps are between $t$ and $2t$. Choose $v$ uniformly in the integer cube of sup radius $\lfloor t/8\rfloor$ about $\lfloor(a+b)/2\rfloor$. Use the digital line from $a$ to $v$ with $t$ steps and from $v$ to $b$ with $t$ steps, interpolating linearly then taking floors, with the same coordinate order. Zero increments are allowed. These are shortest paths of length at most $8t$. Let $H_j$ be their arithmetic mean of **quaternion** products. Use in that block the smooth map
$$
                  H_j\mapsto \theta(|H_j|) H_j/|H_j|,
$$
extended by zero near zero, with $0\le\theta\le1$, zero through $1/2$, one above $3/4$. This map has bounded derivative and is equivariant under unit quaternion multiplication from both sides. Multiply these blocks in order after the raw initial part, obtaining a quaternion $q$. Use $Q_y X=q X\bar q$ for imaginary $X$. It has norm at most one, and is a rotation when every block has $|H_j|\ge3/4$.

Take $p_{yk}$ to be the indicator of the raw initial path plus the summed probabilities of traversal in the blocks. The derivative bound follows from the product rule and contraction of every factor. Also $p_{yk}\le1$ since any concatenation is monotone. Every ball of radius $d$ contains at most $C(1+d)$ traversals of any of these paths, proving the first line of (1) by dyadic summation.

## 3. Cost of spreading the paths

For the first half of one block the traversal probabilities at $k$ obey
$$
               p^{\,\rm first}_{jk}\le C(1+|x_k-a|)^{-3}
                                    \mathbf 1_{|x_k-a|\le Ct} .     \tag{3}
$$
In fact at substep $n$ the interpolated site is within bounded distance of $a+n(v-a)/t$. The probability it is near $k$ is at most $C/(1+n)^4$ by counting choices in each coordinate of $v$. Also $1+n$ is comparable with $1+|x_k-a|$ for any possible traversal, since every coordinate gap to the midpoint is between $ct$ and $Ct$. Summing over substeps proves (3). The reversed second half obeys the same bound based at $b$.

For an envelope in (3) its convolution with $g$ is bounded by $C/(1+|x_l-a|)$ by the [four-dimensional Schur sum](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks). Its quadratic form against its own envelope is thus $O(\log(2+t))$. Pairing either envelope with one in the same or an adjacent block also costs $O(\log(2+t))$. For example, sum the product of the inverse cube and the translated inverse first power on the union of the bounded-radius $Ct$ balls using Hölder with powers $4/3$ and $4$. Blocks of index separation $s\ge2$ have mutual cost at most $C/(s-1)^2$ by the coordinate separation and total length bound. The cost involving the raw part is $O(h)$ by the first line of (1). This proves the second line.

To prove the third, each raw substep $n$ hits any fixed slot with probability at most $C/(1+n)^4$ over $y$, by the same counting as for (3). For the blocks, each possible value of $z_j$ has probability at most $C/(jt)^4$. Summing (3) over its possible centers near $k$ gives the bound $Ct/(jt)^4$ for that half-block, and the same for the reverse half. Only indices with $jt$ comparable to $1+|x_k|$ can contribute. Summing gives
$$
                   \bar p_k\le C(1+|x_k|)^{-3}
                                      \mathbf1_{|x_k|\le C m}.
$$
Squaring against the weights proves the last line of (1).

## 4. Normalization succeeds in the selecting law

For a small fixed $\epsilon>0$ call a face bad if $S_p>\epsilon/t^4$. Count such faces in the lifted box of sup radius $20m$ about the root. Its expected bad count in the selecting law is $O_\epsilon(t^4)$. Indeed for a prescribed set of $l$ distinct faces the [joint Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at weight $1/4$ gives probability at most
$$
                  \exp\{C l-\beta\epsilon l/(4t^4)\}.
$$
Union over at most $(C m^4)^l$ sets and allow the factor $4n/F$ for selection. Since $\beta/t^4\gg\log m$ and $\log(4n/F)=O(\beta)$, for $l\ge C_\epsilon t^4$ this bound is at most $\exp(-c_\epsilon\beta l/t^4)$. Sum the tail.

A given face lies within sup distance $4t$ of any tested block start with probability at most $C\sum_{j\ge j_0}j^{-4}=O(j_0^{-3})$ over $y$. Hence the chance of encountering any bad face there is $O_\epsilon(t^4/j_0^3)=o(1)$. All paths in each block can be changed to a single coordinate path by $O(t^2)$ adjacent swaps inside the block rectangle. Each swap costs a quaternion chord at most $\sqrt{2\epsilon}/t^2$ when there are no bad faces. Choose $\epsilon$ small enough that the total cost is less than $1/4$. The mean $H_j$ then has norm above $3/4$ simultaneously in all the blocks. We required no small-face hypothesis at the root, where the path has no normalization.

## 5. Orthogonality to every single shortest transport

For fixed root and $y$ choose a set $\mathcal K$ of at least $c m$ links of the prescribed shortest path with no two sharing a face. As in [the density transfer argument](WILSON_PATH_DISAGREEMENT.md#3-transfer-to-the-squared-color-weight), replace the squared weights $|f_i|^2$ by $|P_{\mathcal K} c_i|^2$, using the conditional projection integrating these slots. The change of the joint law after normalization is $o(1)$ in total variation, uniformly in the prescription. In this law the slots are conditionally independent given their exterior.

Call a slot weak if its conditional staple length is below $3$. This is exterior measurable for the chosen set. It implies one of its six incident faces has price at least $1/2$ since the sum of their real parts is at most the staple length. The expected count of such faces before the density change is $O(1)$ by the same tail proof as in §4 with constant threshold. The incidence sets of the separated slots are disjoint. Thus with probability tending to one at least half the chosen slots are not weak, also after the density change.

Condition on the exterior and additionally on all weak slots. On the remaining product law,
$$
 \big\|\mathbb E_{\rm cond} R_y\big\|_{\rm op}
                         \le \exp(-c\,\#\{\text{remaining slots}\}/\beta).
$$
This uses the [single-link bound](WILSON_PATH_DISAGREEMENT.md#2-conditional-adjoint-contraction-uniformly-in-the-staples) and one occurrence of every selected slot. Meanwhile
$$
 \mathbb E_{\rm cond}\|Q_y-\mathbb E_{\rm cond} Q_y\|_{\rm HS}^2
       \le \frac C\beta\sum_{k\in\mathcal K} p_{yk}^2=o(1).
$$
Indeed the mean squared chord to the conditional pole is at most $3/a$ at tilt $a\ge3\beta$, by monotonicity of $a^{3/2} w(a)$ in [the convolution proof](WILSON_FACE_LAPLACE_ORDER.md#2-order-of-a-convolution-and-its-use-in-a-trace). Spherical distance is bounded by a constant times chord. Tensorize the independent resampling variance inequality using the deterministic derivative bound. The squared sum is bounded by (1), since $g_{kk}=1$ and all entries are nonnegative.

Cauchy–Schwarz now allows replacement of $Q_y$ by its conditional mean in the product with $R_y^\top$. The exponential tends to zero on the high probability event because $m/\beta\to\infty$. Boundedness and the density comparison give (2). In particular the near-unit norm of the new transport cannot be attributed to agreement with any one shortest path.

## 6. In fact the relative rotation becomes Haar

One may replace $Q_y$ by a rotation $\widetilde Q_y$ on the exceptional set, for instance by identity there, without affecting any bounded limit. For the same deterministic prescription,
$$
                         \widetilde Q_y R_y^\top
                             \ \Longrightarrow\ {\rm Haar}_{SO(3)} . \tag{4}
$$
Here is a moment proof to keep track of the uniformity. In any fixed tensor power of the three-dimensional representation split off the invariant tensors orthogonally. Write $\rho$ for the action on the complement, omitting the trivial case that it is empty. For a conditional draw $U=q m_0$ at a remaining slot in §5, $3\beta\le a\le6\beta$ about pole $m_0$. On the Lie algebra ball $|u|\le\beta^{-1/2}$ in exponential coordinates the law of $q$ dominates a fixed positive multiple of normalized uniform Lebesgue measure on the ball. Indeed the Haar Jacobian is bounded below there, the tilt relative to its maximum is at least $e^{-3}$, and its Haar integral relative to its maximum is $O(\beta^{-3/2})$ by the one-link calculation.

Write $\rho_*$ for the differential of the action composed with the adjoint map from unit quaternions. For unit vectors $v$ in the complement, $\sum_{a=1}^3|\rho_*(e_a)v|^2$ has a strictly positive minimum by compactness. A zero would give a vector fixed by all rotations, since rotations are exponentials. The variance of $\rho(\operatorname{Ad}_{\exp u})v$ under the uniform ball is at least $c_\rho/\beta$ for large $\beta$. The linear term has this lower order by isotropy, and the remainder has $L^2$ norm $O_\rho(\beta^{-1})$ by Taylor's theorem. The same lower bound up to constants holds under the dominating mixture, by minimizing squared distance over constants. Since the action is isometric, the operator norm of its conditional average on this complement is at most $1-c'_\rho/\beta$, including the pole multiplication and inversion.

The earlier product argument now kills the complement in the tensor power of $R_y^\top$. The tensor power of $Q_y$ can again be taken outside this conditional average up to $o(1)$ by §5 and the bounded-degree product rule. The invariant subspace is fixed by both rotations, with an $o(1)$ error for the exceptional set. These limits are exactly the Haar tensor moments, since Haar averaging projects onto the invariants. Polynomials are dense on the compact matrix group, proving (4).

The conclusion still holds for a shortest path to a fixed offset from $y$ followed by any prescribed bounded-length connector back to $y$. Simply omit the bounded number of slots touched by the connector when choosing the separated set. All estimates are uniform over the deterministic choices, so one can take additional mixtures with any field-independent probabilities. In particular, for any fixed unit vector $e$,
$$
     \mathbb E_*|e^\top\widetilde Q_y R_y^\top e|\to\tfrac12,
       \qquad \mathbb E_*(e^\top\widetilde Q_y R_y^\top e)^2\to\tfrac13 .
$$
The projection of a uniform point of the two-sphere on a fixed axis is uniform on $[-1,1]$.

