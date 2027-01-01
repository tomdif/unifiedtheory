# A thin transverse tube defeats the product weights on bare Wilson boxes

28 December 2026 · [Physical test](WILSON_REFERENCE_LINK_GAP.md) · [Earlier corner example](WILSON_PATCH_EXIT.md#8-a-wilson-counterexample-when-the-patch-is-small-compared-with-the-coupling) · [Total cost](WILSON_BARE_LINK_BUDGET.md)

Use the growing conditional Wilson boxes of [the rate result](WILSON_LINK_RATE_SCALING.md#1-what-can-be-compared-through-refinement), $B=\sqrt\beta\le m\le B^{1+1/2000}$, periods greater than $400m$ and $L=m+1$. For a vertex in the interior put
$$
 v(x)=1/L+\prod_{i=1}^4 f(x_i/L),\qquad
 f(t)=2t(1-t)[1+4t(1-t)] .
$$
Put zero outside and use the average $w_e$ of the two endpoint values. For every fixed $b_*>0$ there are interior-invariant real $|h|\le1$ depending on the free links and their plaquette collar such that
$$
       \liminf\left[V(h)-\frac{L^2}{b_*}\sum_i w_i E_i(h)\right]>0 .
$$
Thus **no** positive inverse-square coefficient works with this particular product profile on the indicated bare sequence. This is separate from the earlier regime $\beta/L^3\to\infty$. It does not disprove a statement at fixed physical length.

For proof use the witness in [the total cost calculation](WILSON_BARE_LINK_BUDGET.md#5-a-witness-against-every-smaller-total-cost) but on only the first axis, with a fixed nonzero finite transverse sine polynomial $b$. A fixed amplitude other than one merely changes the derivative error constant. The conditional normal variance of $Y_B$ is now asymptotic to $\langle b,G b\rangle$, where $G=(-\Delta_{3,\mathrm{Dir}})^{-1}$. On the other three axes the leading component of the gradient is zero. On the first it is bounded link by link by $(B/L^3)(|b(x_\perp/L)|+o(1))$ before the $\tanh$ contraction. The same staple calculation, cutoff argument and Riemann summation give for $h=\tanh(Y_B/K)$
$$
 \begin{aligned}
   \lim_{K\to\infty}\lim_{B\to\infty} K^2 V(h)&=\langle b,G b\rangle,\\
   \limsup_{B\to\infty} K^2 L^2\sum_i w_i E_i(h)
      &\le\frac16\left(\int_0^1 f\right)
                    \int b(y)^2\prod_{j=1}^3 f(y_j)\,dy .
 \end{aligned}
$$
The $1/L$ floor and the links crossing the two axial ends give vanishing contributions at each fixed $b,K$. The upper bound does not depend on $K$.

Choose a smooth nonzero $\psi$ compactly supported in $(1,2)^3$ and try $b_\rho(y)=\psi(y/\rho)$ at small fixed $\rho>0$. By Cauchy–Schwarz in the Dirichlet eigenbasis,
$$
   \langle b_\rho,G b_\rho\rangle
      \ge \frac{\|b_\rho\|_2^4}{\|\nabla b_\rho\|_2^2}
      =\rho^5\frac{\|\psi\|_2^4}{\|\nabla\psi\|_2^2}.
$$
The weighted integral is $O_\psi(\rho^6)$ since each transverse factor is bounded by $8\rho$ on the support. Choose $\rho$ so that this gives a strict violation, then approximate $b_\rho$ in $L^2$ by a finite sine polynomial preserving that strict margin. Both quadratic forms are continuous there. Fix $K$ large enough before refinement. Conditioning the extra exterior data on the collar and selecting a seed as in [the sharp rate proof](WILSON_LINK_RATE_SCALING.md#4-the-sharp-variance-inequality) preserves the single deficit to arbitrary accuracy.

The mechanism is the simultaneous vanishing of three transverse factors. A transverse torsion weight instead satisfies the inverse-weight estimate of [the budget proof](WILSON_BARE_LINK_BUDGET.md#3-the-inverse-weight-on-finite-modes). This explains why controlling the sum of the coefficients and permitting their redistribution gives a different question.
