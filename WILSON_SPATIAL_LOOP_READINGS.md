# Four spatial slices and 33 kinds of local trace

27 December 2026 (New York) · Finite Wilson reduction and conditional physical implication for review · [One neutral lag](WILSON_ONE_NEUTRAL_LAG.md) · [Frames from adjoint traces](WILSON_LOCAL_LOOP_FRAMES.md) · [Alternative using adjoints only](WILSON_ROUNDED_LOOPS.md)

## 1. An ordinary lattice test

On the original four-cube of side $s$ use just the complete spatial slices at $0,s/4,s/2,3s/4$. At each spatial site $x$ take the positively oriented spatial plaquettes $P_i^x$, $i=1,2,3$, in planes $12,13,23$. Write $a(Q)=\tfrac12\operatorname{Tr} Q$. On each slice record
$$
 \begin{array}{lll}
     a(P_i^x) &&(3),\\
     a(P_i^x P_j^x) & i<j &(3),\\
     a(P_i^x U_e P_j^y U_e^{-1})
         &e=(x,y)\text{ positive spatial},\quad 1\le i,j\le3 &(27).
 \end{array}                                                       \tag{1}
$$
Round each value down to the nearest multiple of $s^{-64}$ in $[-1,1]$, obtaining the array $J_t$. All 33 readings per site are fundamental Wilson traces of **contractible spatial walks of length at most ten**. Retracings and repeated links are allowed. No time link, ordered gauge choice, external twist or winding measurement appears in (1).

Let $\alpha_s$ be the supremum of $|\Pr(A\cap B)-\Pr(A)\Pr(B)|$ over two events on the arrays at $\{0,s/4\}$ and $\{s/2,3s/4\}$ respectively. For the covariance supremum $D_{s/4}$ of [the one neutral lag test](WILSON_ONE_NEUTRAL_LAG.md#1-a-weaker-input) on the **ordinary** law, we claim
$$
       \boxed{\quad D_{s/4}\le 4\alpha_s+
             C[(1+b)^{3/2}s^{-3}+b s^{-5}] .\quad}               \tag{2}
$$
The bound holds for all large $s$, $b\ge0$, $16\mid s$. Thus for $b=O(\log s)$ at each fixed physical size, a sufficient input under that criterion's extraction and field hypotheses is
$$
                \liminf_{\rm mesh}\alpha_s
                   =o(((\log P)\log\log P)^{-2})                   \tag{3}
$$
on the stated dense tail. A bound on fixed-order local correlations alone does not imply (3). Arbitrary joint decisions on each pair of arrays enter the supremum. Estimate (2) is finite, whereas (3) for Wilson is open.

## 2. A deterministic reconstruction on the quotient

For this section the graph can also be a closed time slab, with all internal time edges included. For a slab extend the third row of (1) to all its positive edges, and add the three temporal plaquette traces per site wherever defined. This uses at most 45 readings per site. All elementary plaquette traces on the graph are then known up to the rounding. Denote the rounding tolerance by $\delta$.

Use quaternion coordinates $Q=a_Q+\mathbf v_Q$. Instead of the sign-blind $\mathbf w$ in [the adjoint frame calculation](WILSON_LOCAL_LOOP_FRAMES.md#2-gram-matrices-and-the-orientation), here the columns of $V_x$ are the three **imaginary vectors** of its based spatial plaquettes. The identity
$$
           \mathbf v_P\cdot\mathbf v_Q=a_P a_Q-a(PQ)
$$
determines their Gram matrix $G_x$, with diagonal $1-a_P^2$, and their transported pairings $C_e=V_x^\top R_e V_y$ for $R_e=\operatorname{Ad}U_e$. Apply exactly (2) there to get the adjoints in a common vertex gauge. In particular the determinant sign correction is made on **every link**, resolving any negative orientation of either local frame.

Suppose $\min_x\sigma_{\min}(V_x)\ge \zeta$ and all elementary plaquettes in the graph have $|a_p|\ge\zeta$, where $0<\zeta<1$. Rounding perturbs the matrix entries by $O(\delta)$. By [the inverse-square-root estimate](WILSON_LOCAL_LOOP_FRAMES.md#4-stability-of-the-reconstructed-rotations), the reconstructed rotations differ in angle by at most $v=C\delta\zeta^{-4}$ from the true ones in that gauge. Require $\delta\le c_1\zeta^5$ so $4v+\delta<\zeta$ by decreasing $c_1$.

Choose measurable lifts of the estimated rotations to $SU(2)$. Some sign choices on these links are within $v$ in angular distance of the actual $SU(2)$ links after lifting the vertex rotations to gauge transformations. Their plaquette scalar errors are at most $4v$ by a telescoping product estimate. Therefore a set of link signs exists so that **all** reconstructed plaquette signs agree with the rounded ones. Take the first solution in a fixed order, or choose a default output in the event of failure. This is a linear system over $\mathbb F_2$ since the uncorrected signs are known. A zero lifted plaquette scalar may use the default output as it cannot occur on the good set.

Any two solutions differ by a closed one-cochain. On a spatial three-torus this is a vertex sign gauge plus three seam flips. The same holds on the slab, which retracts to the three-torus. Explicitly, remove the three seam periods, then integrate along paths from a base vertex. Square relations and zero periods give path independence. Thus the deterministic reconstruction differs by at most $v$ **per link** from a representative of the correct quotient. Neither the algorithm nor its proof requires choosing the sector of the sampled path.

## 3. Probabilities and rounding

For each vertex the failure probability for the frame is at most $C(1+b)^{3/2}\zeta$. Use [the exclusive-link proof](WILSON_LOCAL_LOOP_FRAMES.md#3-a-uniform-estimate-on-exceptional-frames), now with $|\mathbf v\cdot\mathbf n|\le\sqrt3\zeta$ directly, avoiding the square root loss. For each plaquette the probability of $|a_p|<\zeta$ has the same bound by one-link conditioning and the bounded Haar density of one scalar coordinate. These bounds also hold conditionally on the choice of an electric closing twist. Indeed such a twist changes some plaquette signs in the action and leaves the coefficient-vector norm bound $6b$ unchanged. They therefore hold after averaging those positive laws with their partition weights.

For $n$ observed links in disjoint slices or slabs, a union bound costs $C n(1+b)^{3/2}\zeta$. To simulate the joint quotient law, convolve each reconstructed link independently by a uniform $SU(2)$ increment within angular radius $a$ of identity on the left. Then pass to its quotient record. The product kernel is equivariant for vertex rotations and seam flips because each increment is conjugation invariant. In particular any two quotient representatives give exactly the same randomized quotient law. For $v\le a/2$ the TV error compared to applying this procedure to the true records is at most $C n v/a$ on the good set, by the angular ball comparison of [the rounding proof](WILSON_ROUNDED_LOOPS.md#2-no-continuity-assumption-on-the-measured-decision). For the latter comparison one can choose representatives separately for each record, because the noise is independent and the quotient taken separately.

Adding those noises to the true records changes their joint quotient law by at most $\exp(6b n a)-1$, by rotating the specified raw links in the full law and using the log density ratio before marginalization. This holds also with fixed twists or the normalized mixture of them. Conditional on the measured arrays the simulations are separate. The total approximation error in TV is at most
$$
       C n\big[(1+b)^{3/2}\zeta+\delta\zeta^{-4}/a\big]
                           +\exp(6b n a)-1.                       \tag{4}
$$
The estimate is for the joint law, with no regularity restriction on a subsequent decision.

On four slices take $n=12s^3,\ \zeta=s^{-12},\ a=s^{-8},\ \delta=s^{-64}$. Then $v=O(s^{-16})$ and the deterministic inequalities all hold for sufficiently large $s$. For $bn a\le1$ the last term is $O(bn a)$ and beyond this range use the trivial TV bound one. This proves the error estimate in (2), even with $s^{-9}$ in place of $s^{-3}$ in the first summand. To obtain the covariance bound take conditional means of the tests under the separate kernels. Their range is $[-1,1]$, so integration of threshold events gives $4\alpha_s$. Changing a joint law by TV $e$ costs at most $6e$ in that covariance. This proves (2).

The two measurement options have different features. Here the local **fundamental** plaquette signs determine the relative link signs modulo the allowed gauge and seam changes. With only adjoint loops the [slab exchange](WILSON_CENTER_RECOVERY.md) removes this extra discrete information at the cost of a bounded number of additional layers in logarithmic bare coupling scaling.
