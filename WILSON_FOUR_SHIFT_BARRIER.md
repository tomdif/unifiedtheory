# Three fixed shapes control the time scale of a fourth translation test

28 December 2026 · Conditional proof for review · [Cyclic shift criterion](WILSON_CYCLIC_SHIFT_CRITERION.md) · [Binary test](WILSON_THERMAL_SHIFT_OVERLAP.md) · [Bridge range](WILSON_SHIFT_DECISION_RANGE.md)

## 1. Three half shifts

Use the ordinary common-coefficient Wilson setup and extraction of [the cyclic shift criterion](WILSON_CYCLIC_SHIFT_CRITERION.md#1-a-single-three-dimensional-shift). Write $F$ for the limiting log partition after removal of the bulk. At $P=P_j=2^jP_0$ take three shapes, first argument time,
$$
             (P,4P,P,P),\quad(P,4P,2P,P),\quad(P,4P,2P,2P).
$$
Let $L_j$ be the largest of the three lower mesh limits of $-\log\chi$ for a half-period shift of length $2P$ along the $4P$ side. All three ratios are on the original unblocked transfers. For any fixed $0\le b<2$,
$$
 \boxed{\quad
     L_j=O(P_j^b)\ \Longrightarrow\
           F(P_j,P_j,P_j,P_j)=
             \begin{cases}O(1+j),&b=0,\\ O(P_j^b),&0<b<2 .
             \end{cases}\quad}                                    \tag{1}
$$
Only the subquadratic cases are of interest here. The proof uses no moment or energy cutoff.

Write $A_{4j+r}$ for $F$ with $4-r$ sides of length $P_j$ and $r$ of length $2P_j$ for $0\le r\le3$. Set $i=4j+r$. The volume doubles at each step, and $A_i/2^i\to0$ by removal of the full bulk. Lengthen one short side first to $2P_j$, then to $4P_j$. Call the final value $B_i$. Convexity in the length gives
$$
                     3 A_{i+1}\le 2A_i+B_i .
$$
At $r=3$, $B_i=A_{i+2}$. Otherwise at least one short side remains. Read along it at time $P_j$ and shift by half of the $4P_j$ side. [Exchanging the clock and dropping the closing](WILSON_SKEW_AREA.md#2-changing-the-clock-and-controlling-charged-levels) gives a rectangle with the two active sides $2P_j,2P_j$ and common four-volume. Thus $B_i\le A_{i+2}+L_j$.

With $d_i=A_{i+1}-A_i$ obtain
$$
       2d_i\le d_{i+1}+L_{\lfloor i/4\rfloor},
       \qquad
       d_i\le\sum_{n\ge0}2^{-n-1}L_{\lfloor(i+n)/4\rfloor}.          \tag{2}
$$
The boundary term vanishes by the stated volume limit. No assumption on the sign of $d_i$ is needed. The sum is $O(P_j^b)$ since $2^{b/4}<2$. Summing the upper bounds for the increments proves (1). For example, $L_j\le C$ on a tail gives $A_{4j+4}\le A_{4j}+4C$.

## 2. A fourth shape with growing separation

Assume the premise of (1). Fix $\kappa$ with $0<\kappa<1-b/2$. Use the additional generator and earlier-clock hypotheses of [the range estimate](WILSON_SHIFT_DECISION_RANGE.md) at fixed shapes on this extraction. Take
$$
    k_j=\lceil(\log_2 j)/2\rceil,\quad q=2^{k_j},\quad t=P_j/q^4,\quad
    v=(P_j/q,P_j/q^2,P_j/q^3).
$$
In the time-$t$ ring with spatial cube of side $P_j$, write $s$ for the time in ticks, with $16\mid s$. Use $g$ ticks tending in physical units to $P_j^\kappa$ and set $l=s/2-g$. Choose a path of spatial translations from the identity to $v$ by single lattice ticks. It suffices to establish the following additional **open** bound at all large $j$,
$$
           \boxed{\quad
                \liminf_{\rm mesh}\max_{T\ {\rm on\ path}}D_T(l)
                       \le 1/512 .\quad}                            \tag{3}
$$
Here $D_T$ is just the covariance of [one explicit sign](WILSON_THERMAL_SHIFT_OVERLAP.md#1-one-ordered-test-per-translation) and its reflection. The maximum may again be restricted to the interval in that argument.

Indeed $t/4=P_{j-4k_j-2}$ is dyadic on the same list for large $j$. By [the pressure estimate (5)](WILSON_SHIFT_DECISION_RANGE.md#3-which-time-scale-is-justified), with slack in the mesh limit, we may use $M=C q^{12}P_j^b(1+j)$ for the bound on $\log z(s/4)$, and some finite $B$ at fixed $j$ for $\log z(s/64)$. Thus
$$
   \frac{t}{2048\sqrt M}\ \ge\
        c\,\frac{P_j^{1-b/2}}{q^{10}\sqrt{1+j}}
                              \ >\ 2P_j^\kappa
$$
eventually. The bridge estimate and (3) imply $\ell_j\le\log(20/19)$ for the cyclic shift. The [summable criterion (1)](WILSON_CYCLIC_SHIFT_CRITERION.md#1-a-single-three-dimensional-shift) applies since $q^4\ge j^2$. This proves the conditional physical implication.

One way to get the first three estimates with $b=0$ is the same sign test at a small **fixed** positive physical gap $g_0$ on each of their paths to a half shift. Indeed at those bounded aspects one has $M=C_*P_j^2$ with slack by [the cube bound](WILSON_BULK_TRACE.md) and pressure monotonicity from the smaller cube. For $0<g_0<1/(4096\sqrt{C_*})$ the same proof applies. Control of this short-separation test could be difficult even for a massive model. The direct premise in (1) allows a much larger loss of the character. In particular the argument is a bootstrap from an assumed change-of-shape bound. It has not established that bound.
