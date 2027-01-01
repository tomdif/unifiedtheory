# Transferring decay by revealing coarse slices from both ends

25 December 2026 AST · Proof for review · [Constraint on repeated energy lifts](WILSON_LIFT_BUDGET.md) · [Marked finite test](WILSON_SYM27_FINITE_TEST.md) · [Route E, Mechanism Hunt 5](mass_gap_swarm_20261221/route_e_redteam/MECHANISM_HUNT5_FORENSIC_TWO_HALF_AND_7_MECHANISMS.md)

## 1. One averaged test per change of scale

Start with a stationary infinite-time Wilson cylinder, with **finite** periodic spatial sides. At each level record any translation-covariant finite-range observation of the original links and independent local random variables. A level may keep links alone or also decisions such as rough marks. In particular one may compose a finite number of noisy local blockings. Level $i$ has $d_i=2^i$ fine ticks per step, with $d_0=1$. A slice includes any temporal links assigned to that time. Use all links at level zero. For other integer strides the same proof works with the successive ratios in place of two.

Let $g_i$ be the best exponential decay rate **per level-$i$ step** for correlations of arbitrary fixed bounded slice-window readings of level $i$. This means the infimum over pairs of their lower exponential rates under integer translation of one member. Use centered correlations, allowing infinite rate for an identically zero tail. Then $g_0$ is the physical Wilson transfer gap in lattice units. At later levels this definition needs no transfer matrix on the recorded variables.

Write $X$ for level $i$ and $V$ for level $i+1$. For every fixed integer width $w\ge0$ take
$$
   A=(X_{[-w,0]},V_0),\quad
   B_n=(X_{[2(n+1),\,2(n+1)+w]},V_{n+1}),\quad C_n=V_{[1,n]} .
$$
Compute, in nats, the **conditional mutual information**
$$
  I_w(n)=\mathbb E_{C_n}
   D_{\rm KL}\!\left(
       {\cal L}(A,B_n\mid C_n)\ \middle\Vert\
       {\cal L}(A\mid C_n)\otimes{\cal L}(B_n\mid C_n)\right).
$$
The observations in the middle are sampled at their true probabilities. Put
$$
           a_i=\inf_w\liminf_{n\to\infty}-\frac1{2n}\log I_w(n)
$$
with the usual extended conventions. Then
$$
           \boxed{\quad 2g_i\ \ge\ \min\{a_i,g_{i+1}\}.\quad}       \tag{1}
$$
In particular at depth $j$ with $D=2^j$,
$$
       \boxed{\displaystyle D\gamma\ \ge\
           \min\left\{g_j,\ \min_{0\le i<j}2^{j-i-1}a_i\right\}.}    \tag{2}
$$
The conditional tests can be weakened to three estimates of ordinary expectations in §3. Neither the tests nor (2) require a single-site curvature inequality, a supremum over pinned configurations, a uniform prefactor in spatial volume or a threshold for a lifting tensor. The spatial volume and the bare coefficient are fixed while taking the rates. Their uniformity matters on the **right of (2)**. In particular inverse rates of order $\exp(c b_i)$ in this test would suffice under the running hypothesis (1) of [the lift constraint](WILSON_LIFT_BUDGET.md) whenever $c<\log 2/\kappa=3\pi^2/11$, assuming a uniform positive terminal $g_j$.

The test still requires genuine estimates of correlations, including one on the actual last law. It does not prove these estimates for the weak Wilson trajectory. Its advantage is that the successive rates combine by a minimum even if the constant at each step is very poor.

## 2. Why fixed-window rates control growing windows here

Use the original Wilson Markov transfer $Q$ on the stationary cut, obtained by dividing by the top eigenvalue and conjugating by the positive Perron function. It is compact, nonnegative and self-adjoint. Its centered positive eigenvalues are discrete with possible accumulation only at zero. For an explicit construction see [the slice detector](WILSON_SLICE_DETECTOR.md#2-transfer-identity). The stationary path has conditionally independent past and future at a full spatial cut. The independent auxiliary variables can be assigned to their positions on the fine time axis, with a fixed enlargement for all dependencies at a given level.

For level $i$, let bounded functions $f,h$ of windows ending at $0$ and starting at $0$, respectively, be centered. There is a fixed integer $r_i$ such that, for $d_i s>2r_i$,
$$
     \operatorname{Cov}(f,\tau_s h)
        =\langle v_f,Q^{d_i s-2r_i} u_h\rangle_\pi,\qquad
        \|v_f\|\le\|f\|,\quad\|u_h\|\le\|h\| .                        \tag{3}
$$
Here $\pi$ is the stationary law of the original cut. Condition the two readings on cuts at $r_i$ and $d_i s-r_i$ respectively and translate the second back. All auxiliary randomness lies on the corresponding sides. The vectors are centered. The same $r_i$ works for every width. No reflection equivariance of the map to the observations is needed.

If for an eigenvalue $\xi\in(0,1)$ some pair gives $\langle v_f,P_\xi u_h\rangle\ne0$, that pair has rate at most $-d_i\log\xi$. Indeed its largest eigenvalue with nonzero coefficient dominates. The sum of absolute coefficients is bounded by $\|v_f\|\|u_h\|$. Hence **every** term with $-d_i\log\xi<g_i$ vanishes for every pair, including in degeneracies. By (3), for any finite $0<q\le g_i$,
$$
  |\operatorname{Cov}(f,\tau_s h)|\le
     e^{2q r_i/d_i} e^{-qs}\|f\|\|h\|\qquad(s\ge0).                  \tag{4}
$$
For shorter separations use Cauchy–Schwarz. Approximation gives this for all square-integrable functions, uniformly over the widths. At level zero the first excited cut eigenfunction attains the rate, so $g_0=\gamma$. It is bounded by continuity and strict positivity of the Perron function on a compact space.

This step is important. A bound with arbitrary constants depending on the two widths in (4) would not justify the sum below. Formula (3) also shows that testing exponents on even translations alone suffices. Missing odd separations cannot conceal an extra low exponent.

## 3. Reveal the middle in opposite orders

Take centered $F,G$ of the two indicated $X$ windows, bounded in modulus by one. The right reading follows its translated window. Put $C_0$ trivial. Project $F$ onto the first $r$ slices of $C_n$ and $G$ onto the last $t$, and use increments
$$
 \begin{split}
  L_r&=\mathbb E[F\mid V_{1:r}]-\mathbb E[F\mid V_{1:r-1}],\\
  R_t&=\mathbb E[G\mid V_{n-t+1:n}]-\mathbb E[G\mid V_{n-t+2:n}].
 \end{split}
$$
For $1\le r,t\le n$ we have
$$
 \left|\mathbb E\operatorname{Cov}(F,G\mid C_n)\right|\le\sqrt{2 I_w(n)},\qquad
 \|L_r\|_2^2\le2 I_w(r-1),\quad
 \|R_t\|_2^2\le2 I_w(t-1).                                          \tag{5}
$$
The first follows from the bound on the difference of expectations of a function bounded by one by $\sqrt{2D_{\rm KL}}$, applied conditionally to $FG$, then Jensen. For completeness that entropy bound follows by projection onto a set of maximal total variation, since binary relative entropy in its first parameter has second derivative at least four, with the usual boundary limits. For the second compare the laws of the left window given the first $r$ and given the first $r-1$ observations. The mean divergence is the conditional information with $V_r$ given the prefix. Projecting the two ends of $I_w(r-1)$ to the left $X$ window and to $V_r$ can only decrease divergence, by conditional Jensen. The third uses the opposite ends of a shifted interval of length $t-1$. This is why **one extra coarse slice at each end** was included in the definition. No symmetry between the two orders is assumed.

The exact identity is
$$
       \mathbb E FG =
          \mathbb E\operatorname{Cov}(F,G\mid C_n)
                          +\sum_{r,t=1}^n\mathbb E L_r R_t .           \tag{6}
$$
Choose any positive $q<\min(a_i,g_{i+1})$, the case of a zero minimum being immediate. By (5) the three left quantities, using norms before squaring, are bounded by $K e^{-qn}, K e^{-qr}, K e^{-qt}$, respectively. For an infinite or large information at bounded length use the trivial norm bounds there. In the double sum, if $r+t\le n$, the windows for $L_r,R_t$ have separation at least $n-r-t$. Apply (4) at level $i+1$. Otherwise use Cauchy–Schwarz. In either case
$$
 |\mathbb E L_r R_t|\le
           K^2 e^{2q r_{i+1}/d_{i+1}}
              e^{-q(r+t+(n-r-t)_+)}\le K' e^{-qn}.                  \tag{7}
$$
Consequently $|\mathbb E FG|\le(K+n^2 K')e^{-qn}$. The time separation in $X$ units is $2(n+1)$. Section 2 yields $g_i\ge q/2$. Let $q$ tend to the minimum, proving (1), and iterate to get (2).

Only exponential bounds on the **three expressions on the left** in (5) were used, with the two norms before squaring. They may have constants depending on the two fixed readings. In particular the averaged conditional covariance can be signed. A weaker entropy input is also sufficient. The two incremental bounds use only
$$
 I(X_{[-w,0]};V_{n+1}\mid C_n),\quad
 I(V_0;X_{[2(n+1),2(n+1)+w]}\mid C_n),
$$
and the residual uses only the conditional information between the $X$ windows. These are marginals of a single joint measurement, with no interpolation in pin strength.

## 4. A version with actual posterior correlations

A sufficient condition at rate $q$ is
$$
                 \mathbb E[\rho(A,B_n\mid C_n)^2]\le K_w e^{-2qn}.   \tag{8}
$$
Here $\rho$ is maximal correlation in the indicated conditional distribution, a function of the middle record. This gives the first estimate of (5) with $K_w^{1/2}e^{-qn}$ in place of its right side. Given a prefix, the conditional variance of the new prediction is at most the squared conditional angle times the conditional variance of $F$. This follows from the conditional expectation operator on centered functions. The second factor is at most one. Average over the prefix for the increment estimate, and use the reverse order for the other one. This proves (1) with any rate satisfying (8), even on singular observation spaces.

For a product of local noisy pins, the two endpoint pin slices can be generated by fresh independent noise from neighboring fine variables. Enlarge the fine endpoint windows by the finite dependency radius and use conditional data processing. In a marked construction the necessary fine variables may include the marks and other latent variables. Alternatively work directly with (5) using only the link records. The proof of (6) does not require the link records to be Markov in scale.

One can replace all widths by a single pair of end regions of the **underlying** stationary process. Include the original cuts, time links and independent auxiliary randomness. Take a fixed fine radius $R$ larger than both observation radii at levels $i,i+1$ with room for the assignment of temporal links. The middle record depends only on the interval from $-R$ to $d_{i+1}(n+1)+R$. A left endpoint reading depends only on the past up to $R$, and a right one on the future from $d_{i+1}(n+1)-R$. Thus use the two latent slabs of radius $R$ about $0,d_{i+1}(n+1)$ in place of $A,B_n$. Given these slabs and the middle, the exterior histories can be sampled independently with each depending only on its adjacent outer cut. This holds since the original process is Markov at a full cut and all noise outside is independent. The conditional endpoint observations are separate channels from the two slabs. Conditional information and conditional maximal correlation can only decrease. At fixed $i$ the slabs are disjoint for large $n$. The resulting test can also be used to pass directly from level zero to level $i+1$ by changing the stride in (1).

## 5. What the test asks of a proposed mechanism

A rare conditional law may have maximal correlation one. Its contribution to (8) is at most its probability. A small probability **per site** alone has no such implication over an arbitrarily long interval. For example, to bound (8) by exceptions one needs a probability decaying in the length for failure of transmission control across that length. This explains the difference from averaging a fiber inverse against the squared gradient of an unknown eigenfunction.

At a fixed spatial volume there are many nonuniform ways to force exponential forgetting by strict positivity. For a physical rate the exponential constants in (2) must be controlled as the spatial sides grow and $B$ increases. The last rate concerns the **actual observed process**. Fitting one plaquette coefficient and substituting a Wilson transfer at that coefficient is unjustified, as [the reflection check](WILSON_BLOCK_REFLECTION.md) and [the pin separation theorem](WILSON_PIN_SEPARATION.md) illustrate.

A [finite operator criterion](WILSON_PIN_EXTERIOR.md) below tests (8) by antisymmetric products and gives an alternative expression in terms of a record and two latent endpoints. The mechanism has to act on the posterior propagation or the last law, with explicit estimates for each.

[Finite checks](scripts/wilson_pin_information.py) · [Data](data/wilson_pin_information.json) · [Weak-pin limit and scope of the Wave 100 replay](WILSON_WEAK_PINS.md)
