# A covariance threshold of order inverse physical area on the cube

27 December 2026 (New York) · Conditional proof for review · [Entropy and ordered levels](WILSON_ENTROPY_OF_CUBES.md) · [Bridge gradient](WILSON_BRIDGE_GRADIENT.md) · [Balanced test](WILSON_LAG_BALANCE.md) · [Replay and Lean](WILSON_BRIDGE_GRADIENT_TESTS.md) · [One cube](WILSON_ONE_CUBE_SEED.md)

## 1. Statement

Use the common-coefficient rectangular, transfer and selected-field hypotheses of [the cubic entropy argument](WILSON_ENTROPY_OF_CUBES.md#1-a-four-cut-test), including the individual comparison GBR1186. On each ordinary Wilson cube of $s$ ticks, $16\mid s$, take the supremum $D_s$ of the covariance of $f(X_0,X_{s/4})$ with $f(X_{s/2},X_{3s/4})$. Use all real symmetric functions of two complete cuts, invariant under their independent gauge transformations and bounded by one. The tests can change with the mesh. Use $D(P)$ bounding the mesh lower limit of these suprema at fixed physical size $P$, on the given extraction.

Take an increasing unbounded list $P_j$ above the reference scale, $\Delta_j=\log(P_{j+1}/P_j)$. Sufficient conditions for a positive selected gap are
$$
       \boxed{\qquad
        \Delta_j=O(P_j^{-2}),\qquad D(P_j)=o(P_j^{-2}).
             \qquad}                                                 \tag{1}
$$
One can replace little-oh by a small enough constant times $P_j^{-2}$ depending on the reference and spacing bounds. Also $\Delta_j=o(P_j^{-2}\log P_j)$ is allowed when $D(P_j)=O(P_j^{-2-\epsilon})$ for some $\epsilon>0$.

The earlier covariance test used $o(P^{-4})$. The new exponent uses a square root in the variation of a pair law with lag, bounded spectral multipliers of opposite mean, and an absolute moment in the entropy comparison. The hypothesis in (1) about the actual nonlinear Wilson law is **open**.

## 2. An entropy estimate from the mean absolute deviation

Use the notation of [the earlier proof §§2–3](WILSON_ENTROPY_OF_CUBES.md#2-local-entropy-controls-the-cost-of-the-earlier-clock). Thus $X_i(P)=P E_i(P)$ are dimensionless energies in increasing order, $Y(P)=\log\sum_i e^{-X_i(P)}$, $p_i(P)=e^{-X_i(P)-Y(P)}$, and $H(P)=Y(P)+\mathbb E_p X(P)$. Put $A(P)=Y_P(P/4)$. For $P'=e^dP$ with $d\ge0$ sufficiently small, we have
$$
 \begin{aligned}
 A(P)&\le \min\{C_0 P^2,64\sup_{P/4\le x\le P}H(x)\},\qquad
                          H(P)\le\tfrac43 A(P),\\
 |X_i(P')-X_i(P)|&\le C d\,\{A(P)+X_i(P)\}.
 \end{aligned}                                                       \tag{2}
$$
In particular the last constant is independent of $i$.

Take $M\ge1+A(P)$, $P$ large. The [absolute estimates (4)–(5)](WILSON_LAG_BALANCE.md#3-an-absolute-moment-at-long-clocks) pass to the limiting probabilities $p=p(P)$, for some $m\in[0,1032M]$, with $D=D(P)$. Indeed $Y_P(P/64)$ is finite on the extraction by the rectangular bounds, with a finite mesh upper bound $B$ once the size is fixed. For a fractional clock, squeeze between the two adjacent integer times using monotonicity and convergence at fixed physical times. Use the subsequence approaching the lower covariance limit, then extract $m$ on a compact interval. Ordered energy convergence and the earlier trace give convergence on finite lists and allow passage in the positive estimates by truncation. Finite lists can be padded by zero probability. This is where the order of limits in the bridge argument is used.

With $p'=p(P')$, $X=X(P)$ and $U_i=X_i-X_i(P')$ we have
$$
  \begin{aligned}
 H(P')-H(P)
   &=\sum_i(p'_i-p_i)(X_i-m)-D_{\rm KL}(p'\Vert p)\\
   &\le \mathbb E_p\big[|X-m|\,|e^U/\mathbb E_p e^U-1|\big].
 \end{aligned}
$$
Jensen and (2) give $\mathbb E_p e^U\ge e^{-Cd M}$. Use $|e^U-1|\le Cd(M+X)e^{Cd(M+X)}$ and the earlier-clock tail bound to get $\mathbb E|e^U-1|\le C d M e^{Cd M}$. Therefore pointwise
$$
       |e^U/\mathbb E_p e^U-1|\le C d(M+X)e^{Cd(M+X)}.
$$
Apply the weighted absolute estimate, decreasing the fixed upper bound on $d$ if needed, to obtain
$$
 \boxed{\displaystyle
        H(e^dP)-H(P)
          \le C d M e^{C d M}
              \{\sqrt{M D(P)}+M D(P)+e^{-4M}\}.}                 \tag{3}
$$
No factor $\sqrt M$ is lost to a second moment of the rare tail.

## 3. Controlling the growth and closing at one size

Set
$$
     M_j=1+64\sup_{P_j/4\le x\le P_j} H(x)+8\log P_j .
$$
It satisfies $1+A(P_j)\le M_j\le C_1 P_j^2$ on a tail. In (3) the coefficient of $d M_j$ tends to zero uniformly for $0\le d\le\Delta_j$ by (1). Under the small-constant hypothesis it can be made smaller than $1/256$. In the larger-spacing case the exponential in (3) is $P_j^{o(1)}$ and the first two terms in braces decay as powers.

Use $B_j=1+\log P_j+\sup_{P_{j_0}/4\le x\le P_j}H(x)$ for sufficiently late $j_0$, so $M_j\le64B_j$. We have $H(e^dP_j)-H(P_j)\le d B_j/4$ throughout the step. Since $B_j\ge4$, the logarithm adds at most another $\Delta_jB_j/4$. Thus $B_{j+1}\le(1+\Delta_j/2)B_j$, giving $M_j=O(P_j^{1/2})$.

Return to (3) with this bound. Now $e^{C\Delta_j M_j}$ is bounded and $D(P_j)=O(P_j^{-2})$. In particular the right side is $O(d P_j^{-1/4})$, summable over the steps by comparison with $\int^\infty x^{-5/4}\,dx$. This proves $\sup_{P\ge P_{j_0}} H(P)<\infty$.

Finally $p_0(P_j)=e^{-Y(P_j)}$ is bounded below. The [one-lag vacuum bound](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum) at a fixed $M$ above the now bounded earlier trace gives $Y(P_j)\to0$. Equivalently one can keep the vacuum term in (3) of the balanced test at a fixed scale and use the two leading sign tests to separate it from the rest. Choose a fixed $L\ge1000$ above the late $A(P_j)$ by at least one and a **fixed** $P_j$ with $Y(P_j)<.0049/(2L^3)$. The hypotheses of [the single-cube criterion](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry) hold eventually in the mesh at this size. Its conclusion under the stated field assumptions gives a selected gap at least $1/(60P_j)$. As in that argument, comparisons must use the same coupling as each actual reference box. With uniform estimates and a common tail the stopping size can be taken uniformly.

## 4. Consequences for dynamics

In [the two fine-grid estimates (5)](WILSON_HEAT_PROPAGATION.md#2-application-to-the-original-wilson-four-cube) and [the intermediate-grid estimate (3)](WILSON_CUBE_DYNAMICS.md#3-from-relaxation-to-the-one-lag-covariance) it now suffices to bound the final products of slow projections by $o(P^{-2})$ in the stated limits. The squared projection, when applicable, asks for $o(P^{-1})$ in norm. This permits more low-frequency weight than the earlier condition. It leaves an actual estimate on the field dynamics to prove. The comparison involves no independence or conditional mixing of a sampled subset of plaquettes.

The two multipliers used for each size in the balanced test are spatially invariant. Thus one can impose simultaneous spatial symmetries in the tests for the **entropy growth** bound. To make the last vacuum step one must also control the leading sign tests without that extra constraint or otherwise rule out near-degeneracy. An estimate on a single fixed choice of local observables alone would not justify the conclusion.
