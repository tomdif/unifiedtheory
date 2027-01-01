# Averaging an open Wilson specification under a change of law

29 December 2026 · Proof for review · [Finite chart comparison](WILSON_FINITE_CHART_PRESSURE.md) · [Application](WILSON_FINITE_WILSON_CHARTS.md)

Use the quotient geometry, $M,V$ and entropy per site $d_\Lambda(\nu)$ in [the mirror comparison](WILSON_MIRROR_ENTROPY_COMPARISON.md#1-geometry-and-variational-inequality). At each site $z$ consider the translated open cube $P_z$ of side $2\le L\le M/20$ and all its internal links. A fixed displacement of the center relative to $z$ is allowed. Let $\nu_z^0$ be obtained by keeping the exterior drawn from $\nu$ and sampling these internal links by the ordinary conditional Wilson law with that exterior.

For events $E_z$ depending only on the links of the cube and its one-face collar, define
$$
             p=V^{-1}\sum_z\nu(E_z),\qquad
             p_0=V^{-1}\sum_z\nu_z^0(E_z).
$$
The events may use different rules at different sites. Then
$$
       \boxed{\displaystyle
                 p\le 2p_0+C L^4 d_\Lambda(\nu),\qquad
                 p_0\le 2p+C L^4 d_\Lambda(\nu).}                  \tag{1}
$$
This is a volume cost for the entropy error. In particular it is linear in the entropy per site even for events of very small probability. The estimates also hold for sums normalized by $V$ over any subset of sites by putting other events empty.

## Proof

Color the centers so that the enlarged cubes in each class have disjoint collars and their internal links share no faces. The graph joining centers of quotient distance at most $6L+12$ has degree at most $C L^4$ by lattice point counting on the cover. Greedy coloring gives the required classes. Within a class condition on the complement of the union of all its internal link sets. Under $\mu_\Lambda$ the class has independent blocks with their Wilson kernels. Under $\nu$ use the conditional marginals of each block given this **common complement**. By the chain rule and nonnegativity of relative entropy, the sum of their conditional relative entropies against these kernels, integrated over the complement drawn from $\nu$, is at most $D(\nu\Vert\mu_\Lambda)$. Indeed subtracting the sum from the entropy of the full conditional law against the product leaves its entropy relative to the product of its own conditional marginals. All statements are trivial at infinite input entropy.

Write $a,b_0$ for the two conditional probabilities under one such marginal and its Wilson kernel. The event uses only that block and the common complement. The variational inequality against the positive and negative of the event indicator gives, for their conditional entropy $d$,
$$
         d\ge a-\log(1+(e-1)b_0)\ge a-2b_0,\qquad
         d\ge -a-\log(1-(1-e^{-1})b_0)\ge -a+b_0/2.
$$
These also follow from the two-point relative entropy bound. Integrating $b_0$ gives $\nu_z^0(E_z)$ because no link in another block affects this kernel or the event, and integrating $a$ gives $\nu(E_z)$. Sum in the class and then in the coloring to prove (1).

In particular if, for each $z$, the ordinary conditional Wilson law on $P_z$ with **any** pinned exterior obeys
$$
                  \Pr(E_z)\le h + K\Pr(B_z)
$$
with $B_z$ another event of the same locality, then
$$
             V^{-1}\sum_z\nu(E_z)
        \le 2h + 4K V^{-1}\sum_z\nu(B_z)
                              + C(1+K)L^4 d_\Lambda(\nu).           \tag{2}
$$
The pinned-law statement can be used for a subset of centers as well. This argument avoids differentiating any auxiliary mark potential used in a change of measure. Conditioning separately on the full exterior of each cube in the entropy chain rule would not give the required sum bound.

