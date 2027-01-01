# A one-scale tube test with exponents below ten twenty-thirds

24 December 2026 AST · Conditional proof for review · [Moment comparison](WILSON_ROOT_MOMENTS.md) · [Preceding test](WILSON_THIRD_GAP.md) · [Thermal bound](WILSON_BULK_TRACE.md) · [Extraction](WILSON_SYM27_TERMINAL_TEST.md)

## 1. Statement

Keep the assumptions of the [quarter-power test](WILSON_QUARTER_GAP.md). This requires a common real rectangular spectral table with its integer multiplicities, planar and bulk identifications, (A76), the analytic determinant and the reference pressure bound. The first gap $\gamma$ includes all sectors, with a repeated highest level counted as gap zero. Physical length units are fixed. For any
$$
                        0\le\alpha<10/23
$$
there is a constant $K$ depending on $\alpha$ and the reference bound such that at **one sufficiently large** $r$ the following would suffice for a uniform positive physical transfer gap above a fixed spatial size,
$$
      \boxed{\displaystyle
      \gamma(r,r,sr)\ge K r^{-\alpha}\qquad
        (1/4\le s\le K r^{1+\alpha}(1+\log r)).}                    \tag{1}
$$
For example the exponent $3/7$ is admissible. Allowing a smaller gap at the original scale comes at the cost of a longer range of aspects. The conclusion also holds at every sufficiently fine original cutoff on the extraction. The sufficient constants and the spatial size from which the conclusion holds can be large. No assertion is made here at the endpoint $10/23$.

A version with the actual earlier trace may be more useful. Let $U$ be the excited trace relative to the highest weight and $Y=\log(1+U)$. Set
$$
  P=1+Y(r/8;r,r,r),\qquad B=C_B(1+P/Q)[1+\log(1+P/Q)],
                \qquad t=1+2P/Q.
$$
Take $2\le k<46/13$. For sufficiently large $Q\ge Q_*(k)$, and a sufficiently large numerical $C_B$, it suffices that
$$
       P\le Q^k,\qquad
            r\,\gamma(r,r,sr)\ge Q\quad(1/4\le s\le11B).           \tag{2}
$$
With the reference domain extending below $r/32$, this implies for a constant $c>0$,
$$
       U(rt;2rt,2rt,2rt)\le e^{-cQ},\qquad
       \gamma(X)\ge cQ/(4rt)\quad(\min_i X_i\ge2rt).                \tag{3}
$$

## 2. Proof

Use $r$ as the length unit, including multiplication of energies by $r$ and pressures by $r^4$. By §2.1 of the [quarter-power test](WILSON_QUARTER_GAP.md), the large-aspect calculation needs only the gap in (2) and the definition of $B$. With $h(s)=s[p_3(1,1,s)-p_2(1,1)]$ it gives
$$
             h(1/8)\le2P,\qquad
             0\le s h(s)\le e^{-Qs/4}\quad(B\le s\le3B).
$$
Choose $\nu>0$ so small that $(k-2)(13/20+\nu)<1$, possible because $46/13=2+20/13$. Choose $\epsilon$ accordingly in [the transition estimate](WILSON_ROOT_MOMENTS.md). If $h(1/4)>\epsilon Q$, continuity gives $s_0\in[1/4,B]$ with $h(s_0)=\epsilon Q$. Set
$$
      H(x)=h(s_0+x/Q)/Q,\quad
      A=Q/8,\quad T=QB,\qquad M=1+H(-A)/A\le1+16P/Q^2 .
$$
Indeed $s_0-1/8\ge1/8$. The new gap is at least one through $10T$ since $s_0+10B\le11B$, and the new tail on $[T,2T]$ is at most $e^{-T/4}$. Now $T\ge A$, so the transition estimate would give
$$
      Q/8\le C_\nu M^{13/20+\nu}
             \le C_\nu 17^{13/20+\nu}Q^{(k-2)(13/20+\nu)}.
$$
For $Q$ sufficiently large this is impossible, and $h(1/4)\le\epsilon Q$ follows.

The remaining steps use no bound on $k$ except that it is fixed. The [real tail](WILSON_VACUUM_TAIL.md) from $1/4$ gives $h(1/2)\le C Qe^{-c'Q}$. The two applications of (A76) in §3 of [the square proof](WILSON_SQUARE_GAP.md) give $p_3(1,1,1)\le(32/9) h(1/2)$. At time $t$ the unit cube has $U\le e^{P-Q(t-1/8)}\le e^{-Qt/2}$. Restoring the vacuum term and growing the three sides at fixed clock gives
$$
 Y(t;2t,2t,2t)\le e^{-Qt/2}+8t^4p_3(1,1,1).
$$
This uses convexity in each side and the limiting pressure bound on its slope. Since $t\le1+2Q^{k-1}$ the right side stays exponentially small in $Q$. Conversion to $U$ gives the first line of (3) after restoring length units.

At a clock $v$ with active sides $2v$, grow each such side to $4v$ or stop at its final target. The permutation comparison of §4 of the square proof bounds the cost in $Y$ by $4^3$. Doubling the clock squares the thermal weights, so the new $U$ is at most $2^{14}U^2$ when $U\le2^{-14}$. Iterate and then take the large-clock limit after every side has stopped. This gives (3) with the stated slack. At the original mesh take the nearest clock to $rt$ and starting sides twice **that** clock. At this one fixed geometry the convergence of the thermal trace gives $U\le e^{-cQ/2}$ eventually. Iteration on integer lengths on each such lattice then gives the common gap bound, decreasing $c$ if necessary. There is no simultaneous large-size and fine-mesh convergence assumption.

Finally $P\le1+(35/4)C_0 r^2$ by the thermal bound. Take $k=2/(1-\alpha)$, which is strictly below $46/13$, and choose $Q=K_0 r^{1-\alpha}$ with $K_0$ fixed and large enough. Then $P\le Q^k$ and $11B\le C' r^{1+\alpha}(1+\log r)$ eventually. Using $K\ge\max(K_0,C')$ in (1) supplies (2). This proves the implication.

## 3. Remaining input

A sequence of spatial rectangles whose shortest length tends to infinity and whose physical gaps tend to zero would admit no successful test on **any** common extraction of that sequence. Thus the contrary scenario requires a violating tube at every sufficiently large cross section of one table. Neither the test nor its contrapositive proves the lower bound (1). A fixed-bare-coefficient cluster expansion and a weak-field estimate at small physical volume do not give that bound. Constructing a nontrivial continuum theory with the required local fields and passing to its physical spectrum are further questions.
