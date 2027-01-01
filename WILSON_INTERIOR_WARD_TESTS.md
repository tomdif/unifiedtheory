# Interior Ward and transverse tests with fixed exterior links

27 December 2026 (New York) · Proof for review · [Relative square](WILSON_RELATIVE_SPIN_SQUARE.md) · [Conditional estimate](WILSON_CONDITIONAL_BOCHNER_RATE.md)

## 1. Conditional hypotheses and estimate

Use the [free link setting](WILSON_RELATIVE_WILSON_EDGES.md), with $f$ equivariant and horizontal at $I$, smooth in the free links and measurable in the exterior links. Let $N=\nabla^{\rm conf}_F f$ be the covariant derivative matrix on the free configuration product including only free rows and columns. Use the normalization and hypotheses
$$
 \begin{gathered}
    \mathbb E\|f\|^2=1,\qquad
       \|\ \|f\|^2\ \|_{L^p}\le C b^D,\qquad p>1,\quad C,D<\infty,\\
   \mathcal B_F=\mathbb E[\|N\|_{\rm HS}^2+2\|f\|^2+bH_U(f)]\le 100 .
 \end{gathered}
$$
Averaging [the relative lower bound (1)](WILSON_RELATIVE_SPIN_SQUARE.md#1-relative-expansion) gives
$$
          \mathbb E[\|N\|_{\rm HS}^2+\|G\|^2+
                          {\bf1}_{\mathscr G}\mathcal E]\le C' .       \tag{1}
$$
Indeed outside $\mathscr G$ use $|bH_U(f)|+\|G\|^2\le C B^2\|f\|^2$, the relative moment and Hölder with the arbitrarily high failure exponent. In particular $\mathbb E[{\bf1}_{\mathscr G^c}\|f\|^2]=O(B^{-\infty})$, where this notation means a bound $C_a B^{-a}$ for every fixed $a>0$.

Use $t_k=w s_k=T_{k,n}$ and $a_n$ of [the transverse cell calculation (1)–(2)](WILSON_BOCHNER_CELL_SQUARE.md#1-a-local-choice-tending-to-the-desired-multiplier), and $Y_n=\delta t(X\times f)$ with the full finite stencils on the products as in [the finite derivative estimate §1](WILSON_FINITE_DERIVATIVE_COSTS.md#1-estimate). Then
$$
       \boxed{\displaystyle
       \mathbb E\|N\|_{\rm HS}^2\ge 12G_4-\tfrac12-a_n+
            2\mathbb E[{\bf1}_{\mathscr G}\langle q,Y_n\rangle]-C'/n .}  \tag{2}
$$

## 2. The two matrix tests

For vertex parameters $\theta$ zero off $I$, let $(B_f\theta)_i=(\theta+T_i\theta)\times f_i$. The two identities
$$
                  N D_I=B_f,\qquad N^*D_I=B_f
$$
hold by [the Ward differentiation](WILSON_VERTICAL_BOCHNER_COST.md#1-exact-ward-identities). Every input variation $D_I\theta$ is free, and differentiating horizontality only in the free factors gives the second identity. Take the vertical matrix $M_n=W'+(W')^*-QW'$ with $\mathcal A=L_n(D_I^*D_I)$, $Q=D_I\mathcal A D_I^*$ and $W'=B_f\mathcal A D_I^*$. Use [the exact trace reduction (2)](WILSON_VERTICAL_BOCHNER_COST.md#2-a-bounded-range-dual-test) on these spaces before any approximations. In the transverse test [of (2) here](WILSON_LOCAL_DERIVATIVE_TESTS.md#1-a-centered-finite-filter) take only input base sites $y$ in
$$
       I'=\{y\in I:\operatorname{dist}_\infty(y,I^c)>C_* n\}.
$$
Choose $C_*$ large enough for all stencils $t,\delta s$ and their increasing-coordinate reference paths and one-step neighbors to stay in $I$ for such $y$. Use every $j,i,k,r$ in that full stencil for each such $y$. Denote the resulting matrix by $\mathcal T$.

The norm and trace calculation gives
$$
    2\mathbb E\langle N,M_n\rangle_{\rm HS}
           -\mathbb E\|M_n+\mathcal T\|_{\rm HS}^2
                   =12G_4-\tfrac12-a_n+O(n^{-1}).                    \tag{3}
$$
Here are the details of the comparison to [the full calculation §2](WILSON_FINITE_DERIVATIVE_COSTS.md#2-vertical-and-transverse-matrix-norms). The operator $1-D_I^*D_I/16$ on $I$ has the same path weights and parallel transports as the full average, with paths killed on exit because $\theta$ has zero exterior. Thus the same coefficient sums, at most $C n^6$ over path pairs in all quadratic terms after trace reduction, are valid with absolute values, and all ranges are at most $C n$. Outside the good event the resulting expected cost is $O(B^{-\infty})$ by the bound on $\|f\|^2$. On it, terms based within $C' n$ of a face, including those of the full frozen comparison, cost $C n^7 h\mathcal E$ by the [trace bound (2)](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products), with $C'$ chosen larger than the ranges and $C_*$. Away from the strip every term with nonzero field entries agrees with the full local computation. Transports and field shifts there cost at most $C n^7 h A\mathcal E$ to remove by telescoping. Thus (1) and the same full Fourier values, including the $O(n^{-1})$ integrated multiplier tails, give (3).

## 3. Transverse pairing

The [original integration by parts (3)](WILSON_LOCAL_DERIVATIVE_TESTS.md#2-exact-integration-by-parts-with-a-small-remainder) works with the restriction $y\in I'$ throughout. The subtracted value cancels for each input $y$ by centering. All derivative variables are free, the score is the full one-link score there and the integration is on each compact conditional fiber before event restriction. The term where the derivative hits $f_k(y)$ costs $C n^4 h$ in expectation by (1), since the increment travels at most $C n$ retained edges and the absolute stencil sum is $C n^3$. The other expressions after integration by parts are bounded by $C n^4 B^2\|f\|^2$ so their off-event cost is $O(B^{-\infty})$.

Use the regular frame to expand these expressions. The [finite path expansions in §3](WILSON_FINITE_DERIVATIVE_COSTS.md#3-derivative-pairing-with-growing-stencils) cost at most $C n^5 h A^3$ in expectation, using the interior increment bound along the chosen paths. The product of path sum and score has coefficient sum at most $C n^4$. The Gaussian replacement against the two fields with the indicator of $I'$ costs at most $C n^4(s^{-1/1000}+A^2\sqrt h\,s+A^2 n h)$ in expectation by [the product rule (3)](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products), extending and restoring that restriction. The path derivative subtraction then cancels this term at each $y$ by [the longitudinal identity](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#3-cancellation-of-the-path-and-connection-terms). The connection term again vanishes by oddness of the diagonal symbols.

For the ordinary difference in the remaining term use $t_k=\delta^*\delta s_k$ on the full lattice. With $Z'_{jk}=(d_1^*d_1 X)_j\times f_k$ it gives exactly
$$
       \left\langle q,\ \delta s({\bf1}_{I'}Z')\right\rangle .
$$
The sum over $k$ is included in the notation. In fact the indicator belongs on the **input** to the filter, so moving one difference to the output field never differentiates that indicator. The output difference lies entirely at retained edges. Remove the indicator in this last expression at cost at most $C n^3 A\sqrt{nh}\mathcal E$ by the trace bound. Freeze $f_k$ at the output, use $s_k(wI-gg^*)=t_k$, and restore the product inside $Y_n$. These two changes cost $C n^4 A\sqrt h\,\mathcal E$ in the pairing by the unrestricted shift bound. The sum of all expected errors is $O(n^{-1})$ with the specified parameters. Hence
$$
      \mathbb E\langle N,\mathcal T\rangle_{\rm HS}
         =\mathbb E[{\bf1}_{\mathscr G}\langle q,Y_n\rangle]+O(n^{-1}).
$$
Combining with (3) and nonnegativity of $\|N-M_n-\mathcal T\|_{\rm HS}^2$ proves (2). All formulae concern the actual conditional dynamics averaged over the exterior. No differentiation through the regular gauge selection occurs.

