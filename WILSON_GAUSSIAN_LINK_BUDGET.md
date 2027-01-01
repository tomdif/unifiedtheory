# Exact cost of single-site variance control in a pinned Gaussian cube

28 December 2026 · [Wilson budget criterion](WILSON_LINK_INFLUENCE_BUDGET.md) · [Bare Wilson calculation](WILSON_BARE_LINK_BUDGET.md)

## 1. Every observable at finite size

On $D=\{1,\ldots,L-1\}^4$ give a real scalar field, conditional on its pins, arbitrary mean and precision
$$
          Q=-\Delta_D+(t/L)^2,\qquad d=8+(t/L)^2,\quad t\ge0 .
$$
Use the positive nearest-neighbor Dirichlet Laplacian in tick units. With $G=Q^{-1}$, $v=G\mathbf1$, and $E_i(h)$ the expected variance on resampling site $i$ alone, the optimal sum of nonnegative coefficients in
$$
             V(h)\le\sum_i b_i E_i(h)
$$
for all square-integrable readings is $d\sum_i v_i$. One optimal choice is $b_i=d v_i$. These statements hold at every fixed pin value. The cost changes neither on averaging over pins nor on allowing just bounded readings with no additive error, by scaling and density.

To prove this, the linear reading $\ell^\top(X-\mathbb E X)$ has variance $\ell^\top G\ell$ and $E_i=\ell_i^2/d$. The entries of $G$ are nonnegative by the discrete maximum principle. Hence
$$
       \sum_i v_i \ell_i^2-\ell^\top G\ell
                     =\frac12\sum_{ij}G_{ij}(\ell_i-\ell_j)^2\ge0 .
$$
Equality on the all-ones vector proves optimality of the sum. On the centered Gaussian linear space let $P_i$ be orthogonal projection onto the span of all coordinates except $i$. Then $\sum_i b_i(1-P_i)\succeq 1$. On the $n$th homogeneous chaos, conditioning is $P_i^{\otimes n}$ on symmetric tensors. This follows by conditioning the exponential generating function $\exp(X(f)-\|f\|^2/2)$ of the Hermite polynomials. For $n\ge1$, $1-P_i^{\otimes n}\succeq(1-P_i)\otimes 1^{\otimes(n-1)}$ before compression. Summing and compressing proves the claimed inequality, including nonlinear readings.

## 2. Limit and bounded witness

Use the site version of the link budget, with one site per cell instead of four links. It asks for
$$
       \bar V\le 8 I_s L^6 \max_i\bar E_i+o(1).
$$
Here $I_s=\int_{(0,1)^4}(-\Delta_D+s^2)^{-1}1$ in continuum units. This criterion holds **if and only if $t\ge s$**. Indeed $L^{-6}\sum_i v_i\to I_t$. In the product sine basis the summands are squared overlaps of the normalized constant $L^{-2}\mathbf1$ divided by $4L^2\sum_j\sin^2(\pi k_j/(2L))+t^2$. For fixed $k$ these converge to the Dirichlet series summands. Beyond $|k|>K$ the total is at most $1/(4K^2)$ by Parseval and the sine chord bound. Thus §1 proves sufficiency, also at equality by a relative $o(1)$ change of budget since $V\le1$.

For necessity let $Y=\mathbf1^\top(X-\mathbb E X)/\sqrt{\sum_i v_i}$ using conditional means. The bounded test $\tanh(Y/K)$ at large fixed $K$ has $K^2 V$ arbitrarily close to one, since $Y$ is standard normal. Its single-site costs multiplied by $K^2$ are at most $1/(d\sum_i v_i)$ by conditional independent copies and the Lipschitz constant. For $s>t$ the limiting right side after multiplication by $K^2$ is at most $I_s/I_t<1$. Fix $K$ before letting $L$ grow. Thus even the uniform vanishing allowance fails.

For a physical patch of side $a$ take $t=\mu a$ with scalar mass $\mu$. Existence of any positive budget parameter then distinguishes every positive mass from zero. This is a calibration on a pinned Gaussian field. Wilson gauge invariance and the three transverse Dirichlet directions change the corresponding small-box calculation.
