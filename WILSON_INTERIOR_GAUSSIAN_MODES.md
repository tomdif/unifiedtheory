# The conditional interior modes of an ordinary Wilson box

27 December 2026 · Proof for review · [Cycle calculation](WILSON_CYCLE_COVARIANCE_TRACE.md) · [Conditional fluctuation argument](WILSON_PARALLEL_SUBSPACE.md) · [Earlier global Gaussian comparison](WILSON_COULOMB_BOX_LAW.md)

## 1. An internal test, in three or four dimensions

Use the ordinary four-dimensional $SU(2)$ Wilson density with price $b(1-\operatorname{Re}U_p)$ per face. Fix $d=3$ or $4$. Let $Q$ consist of $l^d$ vertices with coordinates $0,\ldots,l-1$ in the first $d$ axes and zero in the others. We will also take translates and permute the axes. Use the free-end adjoint Laplacian on the internal bonds of $Q$, with least eigenvalue $\lambda_Q$. Let $\Omega$ be the larger four-dimensional vertex cube $[-l,2l]^4$ in an embedded lift, and fix all links except the list $F$ with at least one endpoint in the strict interior of $\Omega$. The external data for this conditional distribution are required only to satisfy
$$
         \max_{p\ {\rm on}\ \partial\Omega}|1-U_p|\le\delta ,         \tag{1}
$$
on boundary squares. With normalized torus integral put
$$
        G_4=\int_{[-\pi,\pi]^4}
            \frac{d^4p}{(2\pi)^4\,\omega(p)},\qquad
                            \omega(p)=4\sum_i\sin^2(p_i/2).
$$

**Claim.** For every $\epsilon,\eta>0$ and all sufficiently large fixed integers $l$, there are $\delta>0$ and $b_0$ depending on these choices such that uniformly on (1) for $b\ge b_0$,
$$
       \boxed{\displaystyle
       \Pr\{b\lambda_Q\le 8(d-1)G_4-\epsilon\mid U_{F^c}\}
                                                      \le\eta .}     \tag{2}
$$
Here the conditional probabilities use the explicit Gibbs integral. At $d=3$ the limiting coefficient is $16G_4$, consistent with the [perturbative coefficient in Route C, Wave 23 §1.3](mass_gap_swarm_20261221/route_c_crossover/WAVE23_COVARIANT_NEUMANN_GAP_AND_ZEEMAN_TEST.md). At $d=4$ it is $24G_4$. This theorem concerns a positive **adjoint Laplacian**, without the spin term in the gauge action Hessian. The conclusion on the full sampled law in [the energy estimate](WILSON_COVARIANT_ENERGY_DENSITY.md) uses many such conditional tests.

## 2. Fixing a local frame

Every plaquette that depends on $F$ has all its vertices in $\Omega$, since it contains a strictly interior vertex. A square on the boundary contains no free edge. All pins in this proof are ordinary fixed exterior links of the Wilson measure. First use boundary vertex rotations to set a fixed spanning tree on the boundary to identity. With fixed $l$, as $\delta\downarrow0$ all remaining boundary links in this frame tend uniformly to identity. Indeed the boundary cubical complex is a subdivision of a three-sphere, so its edge loops are generated up to conjugation by boundaries of squares. Flatness gives trivial holonomy on every such loop. Compactness and the fixed tree give the uniform assertion. Equivalently each of the finitely many loops uses a finite filling in boundary squares. The exterior further out does not affect the law being computed.

Next choose an interior forest rooted on the boundary, with one edge towards a root from each strictly interior vertex and no cycle. Set its links to identity by interior vertex rotations acting trivially on the boundary. The reference volume on the remaining links in the section is product probability Haar. This follows by solving for the rotations along the forest starting at its roots, then using left and right invariance on every remaining free link for fixed forest values. Gauge-invariant readings of the interior, in particular $\lambda_Q$, can be computed on this section.

At identity boundary the internal Wilson price without $b$ has a unique global minimum at identity on this section. A zero-cost configuration is flat on every square, hence pure gauge on the contractible cube. Its boundary potential is constant by connectedness and propagates throughout the forest. There are no other zeros. The Hessian for one color at identity before removing the forest is
$$
       T=(d_1|_F)^*(d_1|_F),
$$
where $d_1$ is the ordinary link curl, extending the variation by zero on all other links. Indeed a first variation of each unit face has imaginary part the signed curl and $1-\operatorname{Re}U_p=|1-U_p|^2/2$. The kernel consists of gradients of functions zero on the boundary, by the same path argument and subtraction of a boundary constant. The forest section $\mathcal S$ of real edge arrays zero on the forest is a linear complement to this kernel, so the restricted Hessian is strictly positive.

## 3. Allowing boundary values that move with $b$

At fixed $l$, for boundary fields sufficiently near identity there is a unique global minimizing field $W_b$ on the forest section, tending to identity as the boundary tends to identity. In fact the critical point continues by invertibility of the restricted Hessian, with a uniform positive Hessian on a small chart. The uniform cost separation off this neighborhood follows by compactness at the identity boundary and continuity. We use the subscript $b$ for any sequence of boundary values tending to identity as $b\to\infty$.

In coordinates $U_e=\exp(\xi_{b,e}/\sqrt b)\,W_{b,e}$ on the section, with zero variables on forest links, the $\xi_b$ converge in law to the centered Gaussian on three copies of $\mathcal S$ with one-color quadratic form $T$ there. For a direct verification subtract the minimum price. In a fixed chart the rescaled price dominates $c_l\sum_e|\xi_{b,e}|^2$ and converges at fixed coordinates to the asserted half quadratic by the convergence of the Hessians. The Haar factor after its constant rescaling is bounded and tends to one. Outside the chart the unscaled integral relative to the minimum costs $O_l(e^{-c_l b})$. Dominated convergence and positivity of the limiting Gaussian integral give the assertion. Constants here can depend arbitrarily on $l$.

Let $R$ restrict $F$ to the edges of $Q$ and $\Pi$ project on the ordinary cycle space of $Q$ with one color. The covariance after cycle projection is exactly
$$
                     C_l=\Pi R T^\dagger R^*\Pi ,                    \tag{3}
$$
where the dagger denotes inverse on the orthogonal complement of the kernel and zero on the kernel. Indeed the projection of $\mathcal S$ onto $(\ker T)^\perp$ is a linear isomorphism preserving the quadratic price. Its constant Jacobian cancels on normalization. The map $\Pi R$ is unchanged under this projection, since a restricted gradient is still a gradient. All three colors have identical covariance and are independent.

## 4. Conclusion

By [the cycle trace calculation](WILSON_CYCLE_COVARIANCE_TRACE.md#1-the-compressed-covariance) we can choose a fixed $K$ depending on $\epsilon$ such that for all sufficiently large $l$ there is $0\preceq C\preceq C_l$ supported on cycles with $\|C\|\le K$ and
$$
                    8\operatorname{Tr} C/l^d
                            \ge 8(d-1)G_4-\epsilon/3 .
$$
Use [the moving-background lower bound and Gaussian estimate (3)](WILSON_PARALLEL_SUBSPACE.md#2-a-flat-background-and-a-gaussian-comparison) with $n=l^d$, limiting background identity and $C_*=dK$. The limsup in (2) along **any** sequence of boundaries tending to flatness and $b$ tending to infinity is at most $C_{\epsilon,K,d}/l^d$. Take $l$ large enough for this to be strictly smaller than $\eta$. Failure of a choice $\delta,b_0$ for that $l$ would give a contradicting sequence by trying $\delta=1/j$, $b_0=j$. This proves (2). No rates in the Gaussian approximation as $l$ varies are used.
