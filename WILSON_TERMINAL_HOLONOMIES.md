# Keeping the four global holonomies in the local comparison

25 December 2026 AST · Conditional proof for review · [Open boxes](WILSON_TERMINAL_LOCAL_LAW.md) · [Arc comparison](WILSON_TERMINAL_ARCS.md) · [Last steps](WILSON_SYM27_LAST_STEPS.md)

## 1. Independent growth of the terminal side and the terminal coefficient

We strengthen [the local law](WILSON_TERMINAL_LOCAL_LAW.md) for bounded aspect ratios. Use its notation, $d=2^k$ for the number of fine ticks per stopped length, $b=b_k$ for the terminal coefficient, $m=\min_i\lfloor L_i/d\rfloor$ for the smallest quotient and $M=\prod_i\lfloor L_i/d\rfloor$. Assume **both** $m\to\infty$ and $b\to\infty$, in any relation, with $\max_i L_i\le C\min_i L_i$. The depth $k$ may be arbitrary. Under the hypotheses below, for every fixed pattern and bounded Lipschitz test of the local law,
$$
           |\mathbb E H-\mathbb E_{\mathcal G_k}H|=o(1).              \tag{1}
$$
Use [the embedded local experiment](WILSON_TERMINAL_ARCS.md#3-matching-a-rectangular-array-of-readings) if some periods are incompatible. We also get the spatial proxy (6) there with $o(V)$ for the total squared error. All estimates are uniform in the earlier depth.

We assume in addition to the local proof **the density comparison (5)** of [the last steps](WILSON_SYM27_LAST_STEPS.md#3-choice-of-the-switch), on compatible tori. This replaces the term $CM/b$ in (2) of the local proof by $CM(1/b+e^{-cm})$. It is a comparison of pushed densities for each specified set of marks. We do not replace the sum of those densities by a globally regular integral using a potentially large error. As there, the scalar removed from the density has logarithm proportional to site count with coefficient common to the shapes. The upstream analytical comparison remains an assumption requiring independent verification. At $k=0$ the ordinary Wilson calculation below does not need that assumption.

If $m\ge C_0\lceil(\log b)^4\rceil$ for sufficiently large $C_0$, the open-box proof applies on compatible tori unchanged with this new per-site error. Only the availability of the density estimates and the packing of the open boxes used a larger side. The extension to arbitrary periods there applies too by (2) of the arc comparison, using repeated partitions and rounding down. Thus restrict attention to
$$
                m\le C_0\lceil(\log b)^4\rceil .                    \tag{2}
$$
In the arguments below a fixed larger constant in (2) is harmless. In particular every fixed power of $m$ is $o(b^\epsilon)$ for every fixed $\epsilon>0$. No upper bound on $\log b$ in terms of $m$ is available. Dropping even one normalized link factor with a cost of order $\log b$ could therefore spoil the result.

## 2. Four independent Haar matrices

For $H=(H_1,\ldots,H_4)\in SU(2)^4$ set
$$
        J(H)=\max_{\mu<\nu}|H_\mu H_\nu-H_\nu H_\mu|.
$$
Under product probability Haar, for $0<t<1/8$,
$$
        c\,t^6(1+\log(1/t))\le\Pr[J\le t]\le
                                C\,t^6(1+\log(1/t)).                 \tag{3}
$$
Indeed write $x_\mu=\operatorname{Im}H_\mu$. Their densities on the three-ball are $1/(\pi^2\sqrt{1-|x|^2})$ and the commutator chord is $2|x_\mu\times x_\nu|$. Take the longest vector, of length $r$. The region $r\le\sqrt t$ costs $O(t^6)$. Otherwise each other vector has transverse radius at most $t/(2r)$ and length at most $r$. Its probability is at most $Cr(t/r)^2$. For $r\le 1/2$ this follows by bounded density. For larger $r$ the integral along a whole chord in the longitudinal variable is constant. Integrating the cube of this bound against $C r^2 dr/\sqrt{1-r^2}$ proves the upper bound. For the lower bound use $\sqrt t\le r\le1/2$, longitudinal components bounded by $r/4$ and transverse radii at most $t/(8r)$ for the other three vectors. All pairs pass the test by the triangle inequality. This gives the logarithmic term. Adjust constants away from zero.

In what follows write
$$
          A_b=(2\pi^2 b^{3/2})^{-1},\qquad
          T_b=b^{-3}(1+\log b).
$$
The factor $T_b$ represents all four Haar variables together. It is important that (3) has the **same** log power above and below.

## 3. A single tree and a global curvature cutoff

First take compatible periods. Work in a fundamental rectangle with the periodic seams at its ends. Partition into open boxes with side lengths between $s=\lfloor\sqrt m\rfloor$ and $2s$, and use the coordinate trees of the open-box proof. Complete their union to one tree by crossing links **away from the four periodic seams**. This is possible since the box adjacency graph before boundary identification is connected. Choose one link across each periodic seam, in the corresponding coordinate direction. Call these four links the representatives. All tree links can be fixed to identity in the Haar integral. This leaves
$$
                     4M-(M-1)-4=3(M-1)                            \tag{4}
$$
free links in addition to the four representatives. Haar on these variables is product.

Let $u=\max_p |1-U_p|$. In this gauge every nonseam link is within $P(m)u$ of identity and every link across seam $\mu$ is within $P(m)u$ of its representative $H_\mu$. Also $J(H)\le P(m)u$. Here and below $P$ can be enlarged by any fixed polynomial. For a nonseam link close the path along the tree. Its length is at most $2M+1$. In the open rectangle reduce any path from a corner by maintaining the coordinate-ordered path to its successive endpoints. Appending a step needs at most $C m$ internal plaquette exchanges and a possible cancellation. Paths from another base can be prefixed by a common path from a corner. This proves the first assertion. Slide a seam link to the representative by a transverse path across the open seam face, using at most $Cm$ more plaquettes and the already bounded nonseam links. A plaquette crossing two seams gives the commutator bound directly. These arguments use chord distance invariant under both left and right multiplication.

It follows from (3) and Haar cap volume that for $v\ge1$
$$
      \Pr_{\rm Haar}\{u\le v/\sqrt b\}
         \le A_b^{3(M-1)} T_b
                     \exp[C M(1+\log m+\log v)].                    \tag{5}
$$
Indeed use caps of radius $P(m)v/\sqrt b$ for all the links in (4) conditional on the representatives. If this radius exceeds a fixed small constant, the trivial bound on the four representatives is still bounded by $C T_b(P(m)v)^6$. The cap bound by a constant times radius cubed also remains true for large radii.

We can now discard the region $u>m^4/\sqrt b$ in the upper estimate with any insertion of modulus at most $e^{C M}$. On shells $v/\sqrt b<u\le2v/\sqrt b$, $v=2^l m^4$, $l\ge0$, the density bound and coercivity give $e^{-c v^2+CM}$ after summing all masks, absorbing $C S$. Compare with (5). The entire tail is at most
$$
                   A_b^{3(M-1)} T_b\, e^{-c' m^8} .                 \tag{6}
$$
Here $M=O(m^4)$ by the aspect bound. On the remaining core every unmarked test passes for large parameters. Nonempty masks, if possible there, have total cost bounded by the same right side by the separate mark penalty $e^{-c b}$ and (5). Thus on this core we may work with the empty-mask action in both bounds.

## 4. The normalized integral on the core

Denote by $I_Q=Z_Q A_b^{-d_Q}$ the Gaussian integral in **unscaled Lebesgue normalization** in (8) of [the open-box proof](WILSON_TERMINAL_LOCAL_LAW.md#3-independent-boxes-for-the-linear-comparison). Its free coordinates are the scaled logarithms $\sqrt b\log U_e$ in that box's tree frame. For the full Wilson partition after removal of the common scalar we claim
$$
         \log(Z_B/K_k)=3(M-1)\log A_b+\log T_b+
                                 \sum_Q\log I_Q+o(M).               \tag{7}
$$
In particular all occurrences of $b$ from Haar normalization in this formula have exact exponents.

For the upper bound in tree gauge on the core, every internal logarithm is at most $P(m)/\sqrt b$. At bases more than $2h$ from a box boundary, use the local linearization (6)–(7) of the open-box proof with $h=\lceil C_1\log m\rceil$. There is a refinement of its tail estimate needed here. The part of $a_k(y)$ discarded by truncating paths and whole words at range $h$ costs at most $C e^{-c h}u^2$. Indeed each term has two face differences, including in the quadratic counters. Bound two by $C u$ and all additional insertions by the clip bound, sum in the exponential norm, and use unitarity on all intervening paths. For the positive reference squared rows at least one of the two paths in a discarded pair is long. Thus the scaled tail on the core is at most $C m^8 e^{-c h}$, regardless of the size of $b$. The retained Taylor errors cost at most $P(m)/\sqrt b$ per site. Increase $C_1$ to make the tail $o(1)$.

Keep the positive floor on internal boundary faces from [the allocation (4)](WILSON_SYM27_BLENDED.md). This gives the same Gaussian precision as (11) of the open-box proof, with interior prefactor one. Its log determinant and inverse covariance comparisons in (12) cost $O(|Q|(e^{-ch}+h/s))$ by the boundary rank argument. The resulting integrals on internal free links are bounded by
$$
                         \prod_Q A_b^{d_Q} I_Q\, e^{o(M)} .
$$
There are $3(M-1)-\sum_Q d_Q=O(M/s)$ remaining free crossings. On the core each costs at most $A_b P(m)$ by the caps of §3, and the representatives together cost at most $T_b P(m)$ by (3). The polynomial loss costs $O((1+M/s)\log m)=o(M)$ in log. These restrictions on the crossings depend only on the representatives, so we can now extend all internal Gaussian integrals. The $C S$ error costs only $CM m^8/b$ on the core.

For a lower bound first gauge-fix just the trees **within** the open boxes. Independently in each use the Gaussian comparison in §4 of the open-box proof, with the divergence-free representative $A$ satisfying $\max |A_e|\le\log m$. The Gaussian loss per box is at most $C s^4 e^{-c(\log m)^2}$. The sine factors cost $o(M)$ in log. Rotate as there so the internal logarithms are bounded by $C(\log m)/\sqrt b$. Conditioned on the internal links the crossing Haar measures are still independent. Use independent constant rotations of whole boxes recursively along the tree of boxes to set its crossing tree links to identity. Their integrals have mass one. The remaining crossing Haar measures are unchanged conditional on these rotations. Within each box the rotations preserve all internal prices, curl norms and Gaussian quadratic forms by simultaneous conjugation.

Let the four representatives satisfy $J(H)\le1/\sqrt b$. This costs at most a fixed constant factor relative to $T_b$ by (3). Take every remaining free crossing within $1/\sqrt b$ of identity or its seam representative as appropriate, at cost at most a constant factor per crossing relative to $A_b$. An ideal array with only these seam matrices and all other links identity has plaquette chords bounded by $J(H)$. Comparing each true plaquette to this array gives $u\le C(\log m)/\sqrt b$. Thus all needed small-curvature tests hold and the field is in the core. At boundary sites use $a_k(y)\le C\sum_z e^{-c d(y,z)} E_z$ from the same allocation. The scaled boundary costs in the action and the zero-extended box quadratic now total at most $C M h(\log m)^2/s=o(M)$. In the interior use the Taylor and tail comparisons just proved, observing that the rotated linear field differs from the divergence-free one by $P(m)/\sqrt b$ in scaled units. This proves the other side in (7). The tail (6) is negligible relative to the lower bound since $\log I_Q\ge-C|Q|$ by integration in a unit cube.


## 5. Comparing different shapes

The open box integrals satisfy $|\log I_Q|\le C |Q|(1+\log s)$. For the missing upper bound note that recovering the free links in tree gauge from the additive curls costs at most $P(s)$ in Euclidean operator norm by the same plaquette exchanges as in §3. Thus the smallest precision eigenvalue is at least $1/P(s)$ and the largest is bounded. For a short family of shapes with all side quotients comparable to a common $m$, choose $s$ from this common $m$. Partition with intervals of length $s$, absorbing a possible remainder into the last in each direction. All but $O(s/m)$ of the volume fraction uses exactly the same open cube. Consequently with $\beta_{k,s}=s^{-4}\log I_{[1,s]^4}$,
$$
            \sum_Q\log I_Q=M\beta_{k,s}+o(M)
$$
uniformly for these shapes. This avoids using a rate for convergence of the open-box free energy.

Together with (7), on compatible shapes the log partition is therefore
$$
     \log Z_B(\mathbf L)
       =c_{B,k,s}\prod_i L_i
                 +\log T_b-3\log A_b+o(m^4),                       \tag{8}
$$
where $c_{B,k,s}$ is independent of shape. The second term can grow much faster than $m^4$. We only need that it is common. Extend (8) to incompatible shapes by separate convexity of $\log Z$ in the periods. Indeed on subtracting both displayed terms the remainder is still separately convex. Between two successive grid values with step $d$ its upper bound follows by the chord, and its lower bound by continuing the previous chord from the left. If absolute values on those three grid points are at most $\epsilon m^4$, the interpolated absolute bound is at most $3\epsilon m^4$. Repeat in each axis, using a slightly larger family at the start. The factor $3^4$ is harmless. This argument uses actual integer-period values between the compatible ones and remains valid for $d=1$.

In particular the second moment in (1) of [the arc proof](WILSON_TERMINAL_ARCS.md#1-an-identity-without-any-blocking-assumptions) has logarithm $o(M)$ under (2). Indeed both the linear term and the constant term in (8) cancel. The same cancellation is valid if $\log(1+\log b)$ is arbitrarily large compared with $M$.

## 6. Measurements

For a tilted sum of bounded Lipschitz measurements on an interior rectangle of the grid, repeat §7 of the open-box proof using the internal Gaussians of §4 here. For the whole-array comparison of $Y$ repeat §8 there. The functions of Lipschitz constant one in the sum metric can be centered at their proxy means and then have modulus at most $M$. Thus for bounded tilt the tail estimate (6) still applies. On every internal box the scaled curvature and transport errors on the core are at most $P(m)/\sqrt b$ for the fixed pattern. The crossing loss is $O(M/s)$. For comparison to the infinite Gaussian, (14) there and the precision comparison here cost $o(|Q|)$ in squared distance per box. The uniform lower bound on the modified precision still gives the common Lipschitz concentration estimate. Consequently for either centered insertion $U$ of §3 of the arc proof,
$$
             \log\mathbb E_* e^{tU}\le o(M)+C t^2 M,
                          \qquad |t|\le1 .                          \tag{9}
$$
The center for a pattern sum is the number of centers times its infinite Gaussian mean. For the array test it is the expectation for the full product proxy restricted to the tested coordinates. The bound is uniform over the array tests. All estimates here are used after the one common normalization in (7).

Apply the four arc comparisons, now with $o(M)$ cost by (8), at $|t|\le1/16$. Jensen at both signs, division by $M$, and then $t\to0$ give $|\mathbb EU|=o(M)$. The number of grid centers can be a fixed positive fraction of $M$. Translation invariance for the same local experiment gives (1). Transport duality and averaging over a layer as in the arc proof give the asserted proxy. In particular the two sides of (1) do not need a rate of growth relative to each other. This completes the extension.

The argument in the small-side case also applies directly to the unblocked Wilson action for $b=B$, setting $K_0=1$ and taking no marks. The logical role of (3)–(6) is then transparent. They keep the cost of the zero modes while estimating local measurements. For general depth the missing independent check of the pushed-density estimate remains essential.

