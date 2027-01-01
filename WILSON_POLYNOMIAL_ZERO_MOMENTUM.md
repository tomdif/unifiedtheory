# A polynomial list of lengths with only zero-momentum energy tests

28 December 2026 · Conditional research theorem for review · [Reflected lower bound](WILSON_REFLECTION_STRIP_REPAIR.md) · [Seven-copy return](WILSON_SINGLE_KLEIN_CLOSING.md) · [Grid](WILSON_INVARIANT_TUBES.md) · [Scope](WILSON_POLYNOMIAL_REFLECTION_GUIDE.md)

## 1. Conditional criterion

Use a single isotropic $SU(2)$ Wilson extraction with common bare coefficients, compact ordinary pressures at all fixed positive ratios and the transfer, symmetry and momentum setup of [the rectangular comparison](WILSON_INVARIANT_TUBES.md#1-statement). Require in addition the uniform single-cube history hypotheses in [the simultaneous repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) at one physical side $r$, with the same fine coefficient and spacing $1/D_N$. This last input is on the actual cube with $n_*=rD_N$ ticks per side. It requires no choice of history on the long rectangles. We explain rounding below.

Let $d\ge0$ be fixed, let $Q$ be sufficiently large for the uniform input constants and $d$, and take $r$ a multiple of 16 with $64\le r\le Q^2$. Measure lengths in units of $r$ and energies in units of $1/r$. Put
$$
    \delta=Q^{-d},\quad a_*=64(d+1),\quad
    B=2^{\lceil a_*\log_2 Q\rceil},\quad T=2\lceil QB/(2\delta)\rceil .
$$
Take the ordinary log trace $Y$ in Perron units and assume
$$
                 P=1+Y(1/8;1,1,1)\le c_* Q^4/(1+\log Q)^5
$$
with $c_*$ sufficiently small. On $(1,1,s)$ let $G_0$ be the limiting lower gap on electric-neutral zero-momentum states including all point parities. Let $G_I$ keep only the simultaneous invariants under the three coordinate site reflections and exchange of the two short axes in that subspace. Measure from the ordinary vacuum, removing it once. The following energy estimates on the compatible rectangular meshes suffice:
$$
       \boxed{\begin{aligned}
           G_0(B)&\ge100\delta,\\
           G_I(s)&\ge Q\qquad(s\in\mathcal S\cup\{14T\}).
       \end{aligned}}                                                \tag{1}
$$
Use [the invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$ with a sufficiently small fixed $\beta$. This takes $O_d(1+\log Q)$ samples with the pressure crossing or $O_d(1+P/Q+\log Q)$ with the unconditional grid prescription. The largest aspect is $O(Q^{65(d+1)})$.

**Conclusion.** The neutral physical gap is bounded away from zero on all sufficiently large even spatial cubes of all sufficiently fine meshes in this extraction. The bound can depend on the successful width and thresholds. All the direct energy tests in (1) are at **zero spatial momentum**. No lower bound on a shifted or reflected trace, rank estimate on a conditioned arm, or estimate of a moving eigenvalue is imposed separately.

## 2. The exact cubic side need not have special divisors

The [strip proof](WILSON_REFLECTION_STRIP_REPAIR.md) gives on sides $(n_*,n_*,Bn_*,3Tn_*)$ a lower bound $e^{-A}$ on the ordinary reflected partition divided by the ordinary periodic one, $A=C_1 B^{1+1/(4a_*)}$. For (1) use compatible tick counts $n/n_*\to1$ as in [the divisor choice](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable). We transfer the ratio to $(n,n,Bn,3Tn)$ **at fixed $Q$**.

Write $F_N$ for the ordinary log partition with the ordinary infinite bulk log per site subtracted times the number of sites. Write $L_N$ for the same log with just the closing $R_y$ at the time seam and the same subtraction. We have $L_N\le F_N$ by unitarity. On any of the compact neighborhoods used below, $0\le F_N\le C_Q$ and $F_N$ is uniformly continuous with a common local Lipschitz bound in scaled lengths by [ordinary compactness](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions). The same upper bound alone holds for $L_N$.

At fixed spatial periods $\exp L_N$ is locally equicontinuous in scaled **time**. Indeed it has the power sum $\sum_j \sigma_j e^{t\eta_j}$ with $\sigma_j=\pm1$ by simultaneous diagonalization and with $\eta_j$ the bulk-subtracted ordinary exponents. The absolute derivative is bounded on a compact positive time interval by the sum of the ordinary exponential series at clocks a little earlier and later times a fixed constant, using $|\eta|\le h^{-1}(e^{h\eta}+e^{-h\eta})$. Bound intermediate real clocks by log convexity of the ordinary sum. Thus changing time first costs $o(1)$ in the log as well, since initially $\exp L_N\ge e^{-A}>0$ at fixed parameters.

The log $L_N$ is separately convex in each transverse side. Read the corresponding direction as time. Its fixed spatial graph carries the same reflected seam at each slice. One step uses the ordinary positive central convolution on each graph link, the vertex gauge average and identical tangential half weights on both sides. Orient edges on the quotient graph, reversing link variables where the seam reverses an edge. The convolution commutes with vertex gauge transformations by centrality. This gives a positive transfer on that fixed graph, exactly as on a torus. No orientation of the entire quotient manifold is required. In the longitudinal side $y$ use even lengths and the [positive two-end reading](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) with no bits. This too gives log convexity. The bulk term is separately linear.

Change the three spatial sides successively. If an old side $x$ is between the new side $y'$ and a comparison side $a$ at a fixed positive scaled distance on the other side, write $x=(1-\lambda)y'+\lambda a$. Then
$$
               L_N(y')\ge [L_N(x)-\lambda F_N(a)]/(1-\lambda).
$$
Choose an admissible $a$ in a slightly larger compact, so $\lambda=o(1)$. This loses only $o(1)$ at each step by the preceding lower and upper bounds. Equal sides require no step. Thus the lower limit of the ratio on the desired rounded shapes is at least $e^{-A}$. This argument uses the same coefficients at the two choices of lengths. It does not assume the calendar itself supplies the large powers of two or the factorial divisors of the momentum argument.

## 3. Using the ratio

At the rounded spatial shape the ordinary Perron-normalized trace is at least one. The neutral reflected trace $J(3T,B)$ is the average over eight bit choices, each a nonnegative Wilson integral. Keeping the identity gives
$$
         \liminf_{\rm mesh}J(3T,B)\ge \tfrac18 e^{-A}
                         \ge \exp(-10^{-12}\delta T)
$$
for sufficiently large $Q$, since $A/(QB)=O(Q^{-3/4})$. This estimate uses the actual marginal domination from the surgery. Bounds that lose an unbounded factor as the mesh is refined would not give the inequality.

Apply [the single-closing proof](WILSON_SINGLE_KLEIN_CLOSING.md#2-both-odd-powers-preserve-the-signs) with its width fraction $1/4$. Its more general conditions hold here. Indeed $QB\le\delta T\le2QB$, $P/(B\delta)=o(1)$, $\log(BT)=O_d(\log Q)$ and $h(B/2)\le P/(2B)$. The ordered comparison with left reference $B/2$ transfers the first line of (1) to gaps $\ge40\delta$ at the five required aspects. The strong test at $14T$ is exactly the doubled seven-copy aspect. The proof gives $B h(B)\le e^{-10^{-8}QB}$. As in [the grid return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect), use $\beta$ sufficiently small for this exponent. The same argument gives $p_3(1,1,1/2)\le e^{-cQ}$ and $G_0(1)\ge\delta/B$. The ratio $B/\delta$ is polynomial in $Q$ for every fixed $d$, so [dyadic momentum](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) gives the conclusion.

The energy estimates (1) are **open**. The argument has also not proved all common analytic hypotheses for the required refining family. A [continuum local conclusion](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) needs its own compatibility, identification, nontriviality and reconstruction inputs. A neutral finite-volume implication by itself does not establish the four-dimensional Yang–Mills problem.

