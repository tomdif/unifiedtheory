# Paying for the initial cut after its first refresh

28 December 2026 · Conditional estimate for review · [Information lemma](WILSON_INFORMATION_BY_VARIANCE.md) · [Posterior circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md)

## 1. Initial law with polynomial information

Use the four cuts $W=(A,B,C,D)$ of [the small-arc estimate](WILSON_SMALL_ARC_INFORMATION.md). Use $u/D_N$ tending to a fixed $a$ in $(0,a_*)$ at the chosen physical $P$. In particular all four cuts have a fixed positive minimum separation for sufficiently fine meshes. Assume the local forward noise and posterior circuit estimates of [the sampled construction](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) at the actual coefficient uniformly for these cubes, with its fixed calendar bounds. Fix any $b>0$.

Start at stationarity, retain $Z=C$, and immediately redraw $C$ given $R=(A,B,D)$. Denote the resulting state by $W_0$. Then the joint law of $(Z,W_0)$ is within $2P^{-b}$ in TV of a law $(Z',W'_0)$ satisfying
$$
       \mathcal L(W'_0)=\mathcal L(W),\qquad I(Z';W'_0)\le P^{10}    \tag{1}
$$
for all sufficiently large $P$ and sufficiently fine meshes. No trace bound at a clock as short as $a$ is imposed.

## 2. Proof

Take the first level $l$ with $D_l\ge P$. Then $D_l\le P^{5/4}$ at large $P$ by the polylogarithmic ratio control. Use sufficiently fine $N>l$. Apply the circuit at level $l$ with read radius $a/20$ on the entire torus. Its error is at most $P^{-b}$ since $D_l/b_l^{80}$ grows faster than $\log P$. The four simulated cuts are obtained by four separate channels on disjoint lists of the actual $U_l$ entries, with disjoint independent uniforms. Use starting times to place the links, absorbing any endpoint rounding in the unused margins.

Write $(Z',R')$ for the resulting simulation of $(Z,R)$. By data processing $I(Z';R')$ is at most the mutual information between the corresponding two disjoint sublists of $U_l$. The density of $U_l$ relative to probability Haar lies between $\exp(\pm C b_{l+1}(P D_l)^4)$ by the product output noise bound at the last step producing $U_l$, with the input and tags then averaged. This is the [comparison used for a list of links](WILSON_WINDOW_GRADIENT.md#2-the-cost-of-a-single-change). Consequently even its entropy relative to product Haar is at most $C b_{l+1}(P D_l)^4\le P^{10}$. It dominates the indicated mutual information by marginalization and the entropy chain rule.

The marginal $R'$ need not have the true law. Append a maximal coupling to the true marginal of $R$ by a kernel depending on $R'$ alone, and denote its output by $\widehat R$. The mismatch probability is at most $P^{-b}$. Thus $(Z',\widehat R)$ is within $2P^{-b}$ of $(Z,R)$ and $I(Z';\widehat R)\le I(Z';R')$. Now in both laws draw a new $C$ from the true conditional law given the three other cuts, independently of the old one. This gives the required comparison with exactly stationary state marginal by TV contraction and proves (1).

It is legitimate here to correct the simulated marginal by a nonlocal kernel. Only its joint starting law is used in the information estimate. All subsequent update comparisons concern the true conditional kernels and stationary state.
