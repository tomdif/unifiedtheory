# One spatial doubling controls all remaining Wilson pressure

24 December 2026 AST · Proof for review · [Gemini Route D Wave 38, §2](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md) · [Exterior comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) · [Momentum application](WILSON_DYADIC_MOMENTUM.md)

## 1. Correction to W38-2B

Let $p$ be the ordinary log partition per four-site on a periodic isotropic Wilson lattice. Use the same real coupling $b\ge0$ everywhere. An infinite side denotes a limit. Write $p_3(X)=p(\infty,X)$, $f=p(\infty,\infty,\infty,\infty)$ and
$$
                     \Delta(X)=p_3(X)-p_3(2X).
$$
At every finite mesh and any integer triple $X$ with sides at least four,
$$
 \boxed{\quad \Delta(X)\le p_3(X)-f\le8\Delta(X),\qquad
                p_3(2X)-f\le7\Delta(X).\quad}                     \tag{1}
$$
On a common rectangular extraction satisfying [A6–76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) above the reference threshold, for the corresponding physical densities,
$$
              p_3(X)-f\le (64/27)\Delta(X).                        \tag{2}
$$
All bounds survive multiplying the densities by a common volume. They apply in particular to $X=(r/2,r,r)$, $r$ even. In the notation of W38-2A only $\Delta_0$ needs estimating. A first difference will generally miss a nonzero fraction of the total. The massless example of W38-2B has $p_3(X)-f=(16/15)\Delta(X)$ and satisfies both inequalities. The possibility of a pressure tail of order $r^{-4}$ with arbitrarily small first difference in those units is excluded by (1).

The four-finite-side doubling case appeared earlier in [the two-cut calculation, §4](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures). For the squared comparison in the extracted geometry see also [the triangular pressure calculation](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison).

**Proof at integer mesh.** With the other periods fixed finite, use the positive transfer along the coordinate $x$. Let $\Lambda$ be its Perron value, $V$ the product of the other lengths, and $z(x)=Z(x)/\Lambda^x$. Then $z(x)\ge1$ decreases in $x$ and
$$
              p(y)-p(\infty)=\frac{\log z(y)}{yV}
                 \le\frac xy [p(x)-p(\infty)]\qquad(y\ge x).        \tag{3}
$$
These differences apply also when any subset of the other lengths is sent to infinity. All these limits are commuting infima by coordinate monotonicity and the common lower bound from the plaquette weight. They do not depend on uniqueness of an infinite-volume state.

Let $X$ now denote all the still finite sides, $Y_i\ge X_i$, and choose $\theta_i=X_i/Y_i$. Iterate (3) in those coordinates. Each step bounds the density at $Y_i$ by a weighted average using the shorter side $X_i$ with weight $\theta_i$ and infinity with weight $1-\theta_i$. At the end the fully infinite term has weight $w=\prod_i(1-\theta_i)$. Every other term is at most $p(X)$. Consequently
$$
       p(Y)\le (1-w)p(X)+wf,\qquad
       w[p(X)-f]\le p(X)-p(Y)\le p(X)-f.                          \tag{4}
$$
For three finite sides and a simultaneous doubling $w=1/8$. For four finite sides it is $1/16$. Both are uniform in the bare coefficient.

**Proof on extracted rectangles.** With at least one infinite side already present, fix two spectators and remove their planar pressure. The top exponent in [A69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#1-rectangles-in-the-mesh-limit) is $h(x)=xV[p(x)-p(\infty)]$. By A76, $h(y)\le(x/y)h(x)$. Thus (3) holds with $(x/y)^2$. Sending any remaining spectators to infinity preserves the estimate. Now use (4) with $\theta_i=(X_i/Y_i)^2$, giving $w=(3/4)^3=27/64$. This improvement uses the extra hypotheses of A76.

## 2. Strong-coupling order for one finite difference

For Wilson $SU(2)$ and fixed integer $X$ of shortest side $a\ge5$, the germ of $\Delta(X;z)$ at coupling zero has
$$
                         \Delta(X;z)=O_X(z^{4a}).                 \tag{5}
$$
This can be proved without inspecting how a wrapping plaquette set intersects a slab.

Use probability Haar and the analytic unnormalized transfer. On any fixed spatial triple of sides at least five, its kinetic part restricted to gauge invariants equals a rank-one term plus $O_{\rm tr}(z^4)$ after a harmless analytic scalar division by a unit at zero. Indeed a nontrivial gauge invariant spin network contains a cycle and the sum of its link degrees is at least four. Trace-norm convergence follows from the factorial one-link coefficient bounds in [the spectral calculation, §2](WILSON_FISHER_SPECTRUM.md#2-analytic-ingredients-for-the-wilson-operator). The bounded analytic static multipliers preserve the decomposition. Denote the analytic continuation of the simple eigenvalue at zero by $\Lambda(z)$. The excited Riesz compression is $O_{\rm tr}(z^4)$. To see this, compare the Riesz projections with those for the analytic rank-one term on a fixed circle about one by the resolvent identity. Their difference is $O_{\rm tr}(z^4)$, and the rank-one part has zero compression on its own complement. In particular for each integer $s\ge1$ the germ at zero satisfies
$$
              \log Z(s;z)=s\log\Lambda(z)+O(z^{4s}).             \tag{6}
$$
Only a statement about Taylor coefficients at fixed geometry is used.

First give the infinite direction a finite length $T\ge a$. Double the three sides one at a time. Along the active side $s$, the log per site difference is $(2\log Z(s)-\log Z(2s))/(2sV)$ where $V$ is the other three-volume. By (6) the difference vanishes through order $4a-1$. Add the three differences. Apply (6) again to the two original endpoints, now reading along $T$. Their density difference agrees with $\Delta$ through that same order since $T\ge a$. This proves (5) exactly for the vacuum germs. Analytic continuation to a larger domain remains an assumption. The argument also applies to replacing lengths by arbitrary larger integers, using the appropriate volume weights. It requires neither uniform radii of Taylor series nor any exchange of complex-coupling and infinite-time limits.

## 3. The reduced complex input

Take a proper simply connected domain $\mathcal D$ containing $0$ and a path along the real segment to $B>0$. Write $G=G_{\mathcal D}(B,0)>0$ for its positive Green function normalized by a singularity $-\log|z|$. Assume that the germ of $r^4\Delta((r/2,r,r);z)$ extends holomorphically with absolute value at most $M$ on $\mathcal D$, with the correct real reading at $B$. A sufficient boundary version requires the maximum principle, including control of escape to infinity on an unbounded domain. For example on a bounded domain a bound on the boundary limsup suffices. An unrestricted finite-boundary statement on an unbounded domain would not suffice.

The disk Schwarz lemma at order $2r$ in (5) gives, for even $r\ge10$,
$$
  \boxed{\quad r^4[p_3(r/2,r,r;B)-f(B)]
                           \le 8 M e^{-2rG}.\quad}                 \tag{7}
$$
On an extraction the improved real comparison gives $64/27$ in place of $8$ when the estimate passes to those limits. For example, $rG\ge c_{\rm dom} Q$ suffices with $2c_{\rm dom}Q\ge H+\log(8M)$ to obtain the desired $e^{-H}$. This comparison changes the sufficient prefactor of W38-2A and removes every $k\ge1$ continuation hypothesis on the pressure. For the real heat-kernel model the pressure comparisons are the same. Its complex cusp estimate requires separate inputs and does not follow from (5).

For the application of [the momentum theorem, §8](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion), keep the zero-momentum neutral gap, $\log W=o(H)$ and the common extraction and marking hypotheses. In the fixed physical scaling setting with [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) and a reference below the shortest side, the log at any fixed aspect with sides of order $Q$ is $O(Q^4)$ by pressure monotonicity. Thus one can take $W$ polynomial in $Q$ for $H$ proportional to $Q$. In a different limiting regime this entropy condition needs its own check. The proof of (7) never continues an ordinary excited eigenvalue or the infinite-volume pressure. It leaves the actual continuation and bound on one difference open.

[Lean checks](UnifiedTheory/Audit/WilsonSingleDoubling.lean) · [Axiom audit](scripts/CheckWilsonSingleDoubling.lean)

