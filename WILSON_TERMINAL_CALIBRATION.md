# A logarithmic upper bound on two Wilson calibrations

25 December 2026 AST · Conditional proof for review · [Arc test](WILSON_ARC_CALIBRATION.md) · [Filter test](WILSON_FILTER_CALIBRATION.md) · [Ultraviolet density](WILSON_TERMINAL_DENSITY.md)

## 1. A one-sided comparison with a fixed running prescription

Keep $D=D(B)=2^j$ for the stopping length in [the signal proof](WILSON_TERMINAL_SIGNAL.md#1-scope) and use $L$ for the test clock denoted there in the calibrations by $D$. Keep the stopping prescription, the large threshold $b^\dagger$, the penalty and the finite order fixed. We assume the analytical estimates of [the terminal density argument](WILSON_TERMINAL_DENSITY.md) and [the extension to independent growth](WILSON_TERMINAL_HOLONOMIES.md). These include the marked-flow estimates left for verification. Only the latter extension needs the pushed-density estimate for the last steps.

Take $L\to\infty$ and $N/L\to\infty$, with $N$ the cube side, or the time period for the $N\times (2N)^3$ version of the arc test. The coefficients in the following conclusion are the **bare Wilson coefficients** on these actual tori. We have
$$
 \boxed{\displaystyle
 \frac{D(B)}{L}\longrightarrow\infty\quad\Longrightarrow\quad
       h_B(L)\longrightarrow1,\qquad Q_L(B)\longrightarrow\frac14 .} \tag{1}
$$
Use the cube for $Q_L$, with any tested list containing 1 as in [that calibration](WILSON_FILTER_CALIBRATION.md#2-the-calibration-and-the-class-of-measurements) and either vanishing positive regulator from that paper. In particular no small bound on either test can return at arbitrarily larger running lengths. A possible nonmonotone dependence on the coefficient causes no issue for (1).

Let $j_L=\lfloor\log_2 L\rfloor$. Define $B^\circ(L)$ by $x_{j_L}=b^\dagger$, where $x_i$ is the compensated parameter. For every fixed level $\vartheta<1$ in the arc test and $\eta<1/4$ in the filter test,
$$
 \begin{split}
  h_B(L)\le\vartheta\ \ \text{or}\ \ Q_L(B)\le\eta
     \quad\Longrightarrow\quad
   B&\le B^\circ(L)+C\\
    &\le\frac{11}{3\pi^2}\log L+O(1+\log\log L)                     \tag{2}
 \end{split}
$$
along the indicated size limits. In particular this replaces the polynomial upper bounds for the first crossings in those two papers, conditionally. It also applies to any later crossings of the same fixed level. Only the upper inequality has been obtained. The coefficients could still be much smaller than this reference.

## 2. Saturation from a positive spectral interval

Choose a fixed $0<\theta<1$ so small that $\theta(\log 2+1)<s_0(0)$ in (2) of [the density calculation](WILSON_TERMINAL_DENSITY.md#1-what-is-measured). Set $k=\lfloor\log_2(\theta L)\rfloor$, $d=2^k$. On any sequence with $D(B)/L\to\infty$, eventually $k<j$, $j-k\to\infty$ and $b_k\to\infty$ by compensated decrease. Also $N/d\to\infty$. The bounded-aspect extension (1) of [the holonomy calculation](WILSON_TERMINAL_HOLONOMIES.md) supplies the fixed-pattern convergence used in §3 of the density calculation. That section required the earlier size restriction only for this convergence. Thus the density conclusion holds here, including for nonmultiples of $d$. Pass to a subsequence with $d/L\to\alpha\in[\theta/2,\theta]$.

Take the same centered positive-time reading $B'$ as there. It has ordinary bound one, slab width $2wd=O(L)$ and neutral center character. In its **diagonal** reflected measures in units of $L$ ticks, every sufficiently small open interval around each $e\in(0,\log 2+1)$ has a positive lower mass for all sufficiently advanced cutoffs. Indeed choose a smaller fixed compact interval with positive length about $\alpha e$ in the $d$-units of the density result. Use a nonzero nonnegative test in that interval and the diagonal estimate following (6) there. Since $s$ in those units corresponds to $sL/d$ in test units, the compact interval maps strictly inside the prescribed open interval eventually. The same reasoning with even smaller windows ensures the support property in every weak limit on $x=e^{-E}$ with $E$ in test units. The probabilities for large negative energy differences vanish by the endpoint bound, and all fixed positive integer moments of $x$ pass to the limit. This argument uses only a bounded reading.

If $h_B(L)\le\vartheta<1$ along such a sequence, take $0<\vartheta<1$ by increasing it slightly if necessary. The submultiplicative estimate (2) of [the arc proof](WILSON_ARC_CALIBRATION.md) holds with $\vartheta^{\lfloor s/L\rfloor}$ for the decay at a gap of $s$ ticks. Consequently by that proof's §5 every weak limit for the reading $B'$ has no mass at energies below $-\log\vartheta$. This contradicts the positive interval property at $e<\min(-\log\vartheta,\log 2)$. As the correlation norm never exceeds one, this proves its assertion in (1).

For $Q_L$ the scalar multiplier in the filter is $x^l(1-x^l)\le1/4$ at index $l$, even for $x>1$. The denominator dominates the total mass. Thus $Q_L\le1/4$. If $Q_L\le\eta<1/4$ along a subsequence, use every fixed polynomial in the forward shift by $L$ on $B'$. Each fits in the allowed slab eventually. By (8) of [the filter proof](WILSON_FILTER_CALIBRATION.md#4-removing-spectral-intervals), with $l=1$ each limit is supported on $x(1-x)\le\eta$. This contradicts the support property at $e=\log2$ where $x=1/2$. Only a finite number of shifts for each fixed polynomial is necessary, so any vanishing positive regulator works here. This proves (1).

## 3. Comparing bare coefficients

The maps of one compensated step have the form
$$
       x_{i+1}=\Phi_i(x_i),\qquad \Phi_i(t)=t-\kappa+O(t^{-1}),
        \quad \Phi_i'(t)=1+O(t^{-2}),\qquad
       \kappa=\frac{11\log2}{3\pi^2}.                              \tag{3}
$$
This follows from [the finite inverse-power recursion](WILSON_SYM27_FINITE_ORDER.md#1-statement) with uniformly bounded coefficients, and [the compensating constants](WILSON_SYM27_RUNNING_ERROR.md#2-a-parameter-with-uniform-decrease), which are bounded and independent of the starting value. The step functions on this fixed large range are strictly increasing with decrease in $[\kappa/2,2\kappa]$. Begin at $b^\dagger$ at step $j_L$ and invert the consecutive steps in reverse order. This uniquely defines $B^\circ(L)$ on the large branch since $x_0-B$ is constant. Summing (3) with the linear backwards growth gives
$$
             B^\circ(L)=\kappa j_L+O(1+\log(1+j_L)).
$$
Also the derivative of the full forward composition to step $j_L$ at every $B\ge B^\circ(L)$ is bounded above and below by fixed positive constants. Indeed the log loss is at most $C\sum_{l\ge0}(b^\dagger+\kappa l/2)^{-2}$. Consequently if $B-B^\circ(L)\to+\infty$, then $x_{j_L}-b^\dagger\to+\infty$, so $j-j_L\to\infty$. This proves (2) by contradiction using (1). The constants can be taken uniform once both $L,N/L$ exceed fixed thresholds, since any failure gives a sequence as in (1).

The first-crossing upper bound alone also follows using **just** the marked inputs for compatible periods and the arc comparison, with no small-side extension. Otherwise take a failing sequence with first coefficient more than $B^\circ(L)+q$ for $q\to\infty$. Test at $B^\circ(L)+q'$ with $q'\to\infty$, $q'<q$ and $q'=o(N/L)$. At the selected $k$ of §2 the derivative estimate and the bounded difference from $j_L$ give $b_k=O(1+q')$. Hence the earlier size restriction $m\ge C_* b_k$ holds and the saturation argument applies there. It contradicts the definition of first crossing. This version also uses no monotonicity of the measured quantities.

## 4. Which side is missing

For the arc test on cubes a sufficient additional input is a sequence $L\to\infty$, $N/L\to\infty$ with
$$
           B_*(N,L)\ \ge\ B^\circ(L)-C_*                            \tag{4}
$$
for a fixed $C_*$, where $B_*$ denotes the first crossing at $1/2$. A bounded downward difference in the bare coefficient gives $D(B_*)/L$ bounded below. Indeed compare compositions up to the earlier of the two stopping indices. Both trajectories then stay in the large range. Their difference stays bounded by the same derivative-product argument along the smaller one, which has at least linear growth backwards from that earlier stop. Thus the difference of the stopping indices is bounded. By (2) the length ratio is also bounded above. Conversely, bounded difference of the indices for two such starting values bounds their starting difference by the lower derivative estimate up to the earlier stop.

At that crossing [the continuous measurements](WILSON_TERMINAL_NET.md) from the same cubes give nonzero finite-energy states. The arc estimate for any fixed polynomial of positive-time measurements of bounded physical support gives, for its centered reflected correlator in units $D(B_*)$,
$$
         |(F,e^{-tH}F)|\le 2\operatorname{Var}(F)
                           \exp[-(\log2)\,c_* t],
             \qquad c_*=\liminf D(B_*)/L>0.
$$
Use rounded shifts in ticks before taking the limit. Neither the bounded width of the support in physical units nor the second gap causes a restriction at fixed $t$ since the physical period diverges. For complex polynomials one may use the complexification of the conditional expectation contraction. The spectral theorem and density of the centered polynomials give a simple vacuum and a positive gap in this reflection space. More generally the identical conclusion holds at any bounded-offset coefficients with $\limsup h_B(L)<1$ after replacing the rate by a smaller positive one.

Input (4) has not been proved. Even the weaker assertion that the first crossings diverge cannot be inferred from saturation above the reference. And a gap on the indicated bounded measurements would leave identification of the full local theory, spacetime symmetries and the extension to general compact simple gauge groups to be shown.


## 5. Finite checks

The [Python tests](scripts/wilson_terminal_density.py) verify the tree and four free period coordinates on three tori, endpoint bounds and trace expansions with unequal widths, and the determinant and density coefficients, with [saved results](data/wilson_terminal_density.json). [Nineteen Lean implications](UnifiedTheory/Audit/WilsonTerminalDensity.lean) check algebraic steps in this note and the three linked proofs on continuous translates, the ultraviolet density and the holonomy normalization. See [the axiom checks](scripts/CheckWilsonTerminalDensity.lean). They cover neither the uniform analytical inputs nor the infinite-dimensional conclusions.

