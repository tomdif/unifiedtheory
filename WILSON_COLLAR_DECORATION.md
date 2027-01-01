# Keeping a collar when taking a joint repair back to the rectangle

28 December 2026 · Measure lemma for periodic Wilson laws · [Independent cubes](WILSON_INDEPENDENT_CUBE_COMPARISON.md) · [Local operation](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) · [Assembly](WILSON_REFLECTION_STRIP_REPAIR.md)

## 1. The likelihood ratio uses just boundary links

Use the disjoint blocks and laws of [the comparison](WILSON_INDEPENDENT_CUBE_COMPARISON.md). Write the complete rectangle law as $\mu$, the product of complete cube laws as $\nu$, and their block restrictions as $\rho,\sigma$ respectively. Denote the union of the block links by $D$. Split $D=I\sqcup C$, with a collar $C$ of links containing every member of $D$ sharing a plaquette with a link outside $D$ in either embedding. For example use all internal links with an endpoint within two ticks of any $x$ or $y$ face. At sufficiently fine meshes every plaquette meeting $I$ has precisely the same list of links in the two embeddings. This includes the short periodic directions.

The conditional law of $I$ given $C$ is the same under both $\rho$ and $\sigma$. The common density is obtained by normalizing the product of Wilson factors meeting $I$. All remaining factors are independent of $I$ at fixed $C$. Moreover the rectangle exterior $E$ given the block data has a kernel depending just on $C$. In particular for a positive Borel function $L$ of **only** the collar, and a Borel map $G$,
$$
      \rho(dI,dC)=L(C)\,\sigma(dI,dC),\qquad
      \mu(dI,dC,dE)=\rho(dI,dC)\int_0^1\delta_{G(C,z)}(dE)\,dz .     \tag{1}
$$
One may use the normalized exterior density and a uniform sampler on standard Borel spaces. The collar can contain extra links. This does not introduce an additional dependence on the interior.

## 2. Lifting and returning

Suppose a pair of rectangles has each marginal at most $e^m\mu$, $m\ge1$. Truncate to $|\log L(C)|\le h=32(m+B)$ in both branches. The combined loss on a subprobability pair is at most
$$
               2e^m(e^{-h}+e^{A-h/8})\le 4 e^{-2(m+B)}
$$
when $A\le B$, by the two likelihood bounds. On either branch extend the block to complete independent reference cubes by the conditional kernel of $\nu$ given $D$. Also recover $z$ by disintegrating (1) given the actual $C,E$. These lifts are performed with the reference kernels, conditionally independently on each branch. They preserve the original exterior as $G(C,z)$ almost surely. The marginal of the resulting complete cubes and the one extra variable on each branch is bounded by
$$
                       e^{m+h}\,\nu(dU)\,dz .                       \tag{2}
$$
This follows first under $\mu$ before truncation with the exact multiplier $L(C)$, then by domination. It need not hold conditionally on the other branch.

Suppose an operation retains a sublaw, leaves the two collars and the two respective $z$ variables unchanged, and has each new marginal on complete cubes **including its own** $z$ bounded by $e^{M}\nu(dU)\,dz$. Return the new $D$ and use $G(C,z)$ for the rectangle exterior. By preservation of the lower cutoff, the resulting marginal is at most
$$
                         \boxed{e^{M+h}\,\mu .}                      \tag{3}
$$
Indeed the block-uniform marginal is bounded by $e^{M}\mathbf1_{\{L\ge e^{-h}\}}\sigma\,dz\le e^{M+h}\rho\,dz$. Push forward by (1). This proves both exact preservation of the two original exteriors and the correct domination after repair. Resampling a fresh exterior at the end would generally break earlier agreements.

## 3. Restricting two marginals simultaneously

For use with approximate laws, if a marginal $\xi$ of a subprobability is bounded by $e^m\pi'$ with $\|\pi'-\pi\|_{\rm TV}\le\eta$, one may retain $\xi\wedge e^m\pi$ at a loss at most $e^m\eta$. Multiply the joint input by the density of this minimum with respect to $\xi$. Each other marginal only decreases. This also works on a larger record including a deterministic output of the desired reference law. After restriction the deterministic relation holds exactly. A second restriction for the companion costs at most the corresponding second error. All previous pointwise equalities hold on this sublaw. We normalize only after accounting for all discards in a stage.

